//! Verdicts for one function (todo.md, Phases 8 and 9).
//!
//! [`verify_body`] generates the VCs, decides each one with a [`Solver`], and
//! maps the outcome onto the result model:
//!
//! - [`Verdict::Proven`]: every path was explored and every VC holds.
//! - [`Verdict::VerifiedBounded`]: every explored VC holds, but some loop
//!   reached the bound, so the result covers only that many iterations. This
//!   is also the Tier 3 fallback.
//!
//! [`verify_unbounded`] adds Tier 2 on top of the bounded run. It upgrades a
//! bounded result to [`Verdict::Proven`] when the inductive step holds.
//! - [`Verdict::Counterexample`]: some VC has a model. The witness is a set
//!   of parameter values that makes it fail.
//! - [`Verdict::Unsupported`]: the function is outside what can be verified.
//! - [`Verdict::Unknown`]: the backend gave no answer.

use std::time::Duration;

use crate::cfg::{Body, Ty};
use crate::solver::{Assignment, Outcome, Query, Solver, UnknownReason, vc_query};
use crate::symbolic::{Options, generate_step_vcs, generate_vcs, infer_types};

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

/// Tier 2: verifies `body` at the depth in `opts`, then tries to make a
/// bounded result unbounded by k-induction.
///
/// The bounded run is the base case. It is the same as [`verify_body`], so
/// any counterexample or unknown is returned as it is. When the run is
/// bounded, the inductive step ([`generate_step_vcs`]) is decided with
/// `timeout` on each query. If every VC holds, the result is
/// [`Verdict::Proven`]. Otherwise the bounded result stays. A failing step is
/// not a counterexample, since the step starts in an arbitrary state.
pub fn verify_unbounded<S>(
    body: &Body,
    solver: &mut S,
    opts: &Options,
    timeout: Option<Duration>,
) -> Verdict
where
    S: Solver<Query = Query, Model = Assignment>,
{
    let verdict = verify_body(body, solver, opts);
    if !matches!(verdict, Verdict::VerifiedBounded { .. }) {
        return verdict;
    }
    if induction_step_holds(body, solver, opts, timeout) {
        Verdict::Proven
    } else {
        verdict
    }
}

/// Whether every VC of the inductive step is decided unsatisfiable.
fn induction_step_holds<S>(
    body: &Body,
    solver: &mut S,
    opts: &Options,
    timeout: Option<Duration>,
) -> bool
where
    S: Solver<Query = Query, Model = Assignment>,
{
    let Ok(set) = generate_step_vcs(body, opts) else {
        return false;
    };
    if set.truncated {
        return false;
    }
    let Ok(types) = infer_types(body) else {
        return false;
    };
    set.vcs.iter().all(|vc| match vc_query(&types, vc) {
        Ok(query) => matches!(solver.check(&query, timeout), Outcome::Unsat),
        Err(_) => false,
    })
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
    use std::time::Duration;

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
    fn old_refers_to_the_value_at_entry() {
        assert_eq!(
            verify(
                "#[requires(x < 100)] #[ensures(result == old(x) + 1)] fn inc(mut x: u8) -> u8 { x += 1; x }",
                &Options::default()
            ),
            Verdict::Proven
        );
        match verify(
            "#[requires(x < 100)] #[ensures(result == old(x))] fn inc(mut x: u8) -> u8 { x += 1; x }",
            &Options::default(),
        ) {
            Verdict::Counterexample { vc, .. } => assert!(vc.contains("ensures"), "{vc}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    fn verify_tier2(src: &str, bound: u32) -> Verdict {
        let item: syn::ItemFn = syn::parse_str(src).expect("test source parses");
        let body = crate::lower::lower_fn(&item).expect("test source lowers");
        let opts = Options {
            bound,
            max_paths: 10_000,
        };
        verify_unbounded(
            &body,
            &mut Enumerate { max_bits: 16 },
            &opts,
            Some(Duration::from_secs(2)),
        )
    }

    const EVENS: &str = "#[ensures(result % 2 == 0)] fn evens() -> u8 { \
        let mut x: u8 = 0; while x < 100 { invariant!(x % 2 == 0); x += 2; } x }";

    #[test]
    fn an_inductive_invariant_makes_a_bounded_loop_proven() {
        assert_eq!(verify_tier2(EVENS, 5), Verdict::Proven);
    }

    #[test]
    fn without_the_invariant_the_loop_stays_bounded() {
        let src = EVENS.replace("invariant!(x % 2 == 0);", "");
        assert_eq!(verify_tier2(&src, 5), Verdict::VerifiedBounded { bound: 5 });
    }

    #[test]
    fn a_false_invariant_is_a_counterexample_within_the_bound() {
        let src = "fn bad() -> u8 { let mut x: u8 = 0; while x < 100 { invariant!(x < 50); x += 2; } x }";
        match verify_tier2(src, 60) {
            Verdict::Counterexample { vc, .. } => assert!(vc.contains("invariant"), "{vc}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn a_false_invariant_beyond_the_bound_is_not_proven() {
        let src = "fn bad() -> u8 { let mut x: u8 = 0; while x < 100 { invariant!(x < 50); x += 2; } x }";
        assert_eq!(verify_tier2(src, 5), Verdict::VerifiedBounded { bound: 5 });
    }

    #[test]
    fn nested_loops_do_not_get_the_inductive_step() {
        let src = "#[ensures(result % 2 == 0)] fn n() -> u8 { let mut x: u8 = 0; \
            while x < 100 { invariant!(x % 2 == 0); let mut j: u8 = 0; \
            while j < 1 { j += 1; } x += 2; } x }";
        assert_eq!(verify_tier2(src, 5), Verdict::VerifiedBounded { bound: 5 });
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
