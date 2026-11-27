//! Verdicts for one function (todo.md, Phases 8 and 9).
//!
//! [`verify_body`] generates the VCs, decides each one with a [`Solver`], and
//! maps the outcome onto the result model:
//!
//! - [`Verdict::Proven`]: every path was explored and every VC holds.
//! - [`Verdict::VerifiedBounded`]: every explored VC holds, but some loop
//!   reached the bound, so the result covers only that many iterations. This
//!   is also the Tier 3 fallback. Tier 2 (k-induction) is not implemented yet,
//!   so the bounded result is all that loops can get.
//! - [`Verdict::Counterexample`]: some VC has a model. The witness is a set
//!   of parameter values that makes it fail.
//! - [`Verdict::Unsupported`]: the function is outside what can be verified.
//! - [`Verdict::Unknown`]: the backend gave no answer.

use crate::cfg::{Body, Ty};
use crate::solver::{Assignment, Outcome, Query, Solver, UnknownReason, vc_query};
use crate::symbolic::{Options, generate_vcs, infer_types};

/// The result of verifying one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every path was explored and every VC holds.
    Proven,
    /// Every explored VC holds, but a loop reached the bound.
    VerifiedBounded {
        /// The bound, which is the most visits to one block on one path.
        bound: u32,
    },
    /// A VC fails for the witness.
    Counterexample {
        /// What fails.
        vc: String,
        /// The parameter values, as `(name, value)` pairs. A parameter that
        /// the failing query does not constrain is left out.
        witness: Vec<(String, String)>,
    },
    /// The function is outside what can be verified.
    Unsupported(String),
    /// The backend gave no answer for some VC.
    Unknown(UnknownReason),
}

/// Verifies `body` under `opts`, deciding each VC with `solver`.
///
/// A counterexample found on any VC is reported at once. Otherwise an
/// `Unknown` answer on any VC makes the whole result `Unknown`.
pub fn verify_body<S>(body: &Body, solver: &mut S, opts: &Options) -> Verdict
where
    S: Solver<Query = Query, Model = Assignment>,
{
    let set = match generate_vcs(body, opts) {
        Ok(set) => set,
        Err(err) => return Verdict::Unsupported(err.0),
    };
    let types = match infer_types(body) {
        Ok(types) => types,
        Err(err) => return Verdict::Unsupported(err.0),
    };
    let mut unknown = None;
    for vc in &set.vcs {
        let query = match vc_query(&types, vc) {
            Ok(query) => query,
            Err(err) => return Verdict::Unsupported(err.0),
        };
        match solver.check(&query, None) {
            Outcome::Unsat => {}
            Outcome::Sat(model) => {
                return Verdict::Counterexample {
                    vc: vc.kind.to_string(),
                    witness: witness(body, &model),
                };
            }
            Outcome::Unknown(reason) => {
                unknown.get_or_insert(reason);
            }
        }
    }
    if let Some(reason) = unknown {
        Verdict::Unknown(reason)
    } else if set.truncated {
        Verdict::VerifiedBounded { bound: opts.bound }
    } else {
        Verdict::Proven
    }
}

/// The parameter values of a model, rendered for a person.
fn witness(body: &Body, model: &Assignment) -> Vec<(String, String)> {
    body.params
        .iter()
        .filter_map(|param| {
            let raw = *model.0.get(&u32::try_from(param.0).ok()?)?;
            let decl = body.local(*param);
            let text = match decl.ty {
                Some(Ty::Bool) => (raw & 1 == 1).to_string(),
                Some(Ty::Int(int)) => render_int(raw, int.bits(), int.is_signed()),
                None => raw.to_string(),
            };
            Some((decl.name.clone(), text))
        })
        .collect()
}

/// Reads a `width`-bit pattern as a number, signed if `signed`.
fn render_int(raw: u128, width: u32, signed: bool) -> String {
    let value = if signed && width > 0 && (raw >> (width - 1)) & 1 == 1 {
        let modulus = 1i128 << width;
        i128::try_from(raw).unwrap_or(0) - modulus
    } else {
        i128::try_from(raw).unwrap_or(0)
    };
    value.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::Enumerate;

    fn verify(src: &str, opts: &Options) -> Verdict {
        let item: syn::ItemFn = syn::parse_str(src).expect("test source parses");
        let body = crate::lower::lower_fn(&item).expect("test source lowers");
        verify_body(&body, &mut Enumerate { max_bits: 16 }, opts)
    }

    #[test]
    fn overflow_is_a_counterexample_with_a_witness() {
        match verify("fn a(x: u8) -> u8 { x + 1 }", &Options::default()) {
            Verdict::Counterexample { vc, witness } => {
                assert!(vc.contains("overflow"), "{vc}");
                assert_eq!(witness, vec![("x".to_owned(), "255".to_owned())]);
            }
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn a_safe_function_is_proven() {
        assert_eq!(
            verify("fn h(x: u8) -> u8 { x / 2 }", &Options::default()),
            Verdict::Proven
        );
    }

    #[test]
    fn requires_removes_the_failing_inputs() {
        assert_eq!(
            verify(
                "#[requires(x < 100)] fn a(x: u8) -> u8 { x + 1 }",
                &Options::default()
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn ensures_that_holds_is_proven_and_one_that_fails_is_reported() {
        assert_eq!(
            verify(
                "#[requires(x < 100)] #[ensures(result > x)] fn a(x: u8) -> u8 { x + 1 }",
                &Options::default()
            ),
            Verdict::Proven
        );
        match verify(
            "#[ensures(result > x)] fn id(x: u8) -> u8 { x }",
            &Options::default(),
        ) {
            Verdict::Counterexample { vc, witness } => {
                assert!(vc.contains("ensures"), "{vc}");
                assert_eq!(witness, vec![("x".to_owned(), "0".to_owned())]);
            }
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn a_loop_that_hits_the_bound_is_bounded_not_proven() {
        let opts = Options {
            bound: 5,
            max_paths: 10_000,
        };
        assert_eq!(
            verify(
                "fn sum(n: u8) -> u8 { let mut s: u8 = 0; let mut i: u8 = 0; while i < n { s += 1; i += 1; } s }",
                &opts
            ),
            Verdict::VerifiedBounded { bound: 5 }
        );
    }

    #[test]
    fn a_function_outside_the_subset_is_unsupported() {
        assert!(matches!(
            verify("fn f(x: u128) -> u128 { x }", &Options::default()),
            Verdict::Unsupported(_)
        ));
    }

    #[test]
    fn a_backend_budget_gives_unknown() {
        let item: syn::ItemFn =
            syn::parse_str("fn a(x: u64) -> u64 { x + 1 }").expect("test source parses");
        let body = crate::lower::lower_fn(&item).expect("test source lowers");
        assert_eq!(
            verify_body(&body, &mut Enumerate { max_bits: 16 }, &Options::default()),
            Verdict::Unknown(UnknownReason::ResourceLimit)
        );
    }

    #[test]
    fn negative_witnesses_render_as_signed() {
        assert_eq!(render_int(0xFF, 8, true), "-1");
        assert_eq!(render_int(0xFF, 8, false), "255");
    }
}
