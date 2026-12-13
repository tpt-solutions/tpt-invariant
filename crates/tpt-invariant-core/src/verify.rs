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
        /// The source line of the failing statement, or zero when unknown.
        line: u32,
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
    let mut types = match infer_types(body) {
        Ok(types) => types,
        Err(err) => return Verdict::Unsupported(err.0),
    };
    types.extend(set.fresh_types.iter().map(|ty| Some(*ty)));
    let mut unknown = None;
    for vc in &set.vcs {
        let query = match vc_query(&types, vc) {
            Ok(query) => query,
            Err(err) => return Verdict::Unsupported(err.0),
        };
        match solver.check(&query, opts.query_timeout) {
            Outcome::Unsat => {}
            Outcome::Sat(model) => {
                return Verdict::Counterexample {
                    vc: vc.kind.to_string(),
                    witness: witness(body, &model),
                    line: vc.line,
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
    let Ok(mut types) = infer_types(body) else {
        return false;
    };
    types.extend(set.fresh_types.iter().map(|ty| Some(*ty)));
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
            Verdict::Counterexample { vc, witness, .. } => {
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
            Verdict::Counterexample { vc, witness, .. } => {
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
            query_timeout: None,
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

    /// Verifies `caller`, which may call `callee` through its contract.
    fn verify_call(lib_src: &str, user_src: &str) -> Verdict {
        let callee_item: syn::ItemFn = syn::parse_str(lib_src).expect("test source parses");
        let caller_item: syn::ItemFn = syn::parse_str(user_src).expect("test source parses");
        let contracts = crate::lower::Contracts::from_items(&[&callee_item]);
        let body =
            crate::lower::lower_fn_with(&caller_item, &contracts).expect("test source lowers");
        verify_body(&body, &mut Enumerate { max_bits: 16 }, &Options::default())
    }

    const INC: &str = "#[requires(x < 100)] #[ensures(result > x)] fn inc(x: u8) -> u8 { x + 1 }";

    #[test]
    fn a_call_is_verified_through_the_callee_contract() {
        assert_eq!(
            verify_call(
                INC,
                "#[requires(a < 50)] #[ensures(result > a)] fn outer(a: u8) -> u8 { inc(a) }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn a_call_that_violates_the_callee_requires_is_a_counterexample() {
        match verify_call(INC, "fn outer(a: u8) -> u8 { inc(a) }") {
            Verdict::Counterexample { vc, witness, .. } => {
                assert!(vc.contains("precondition of `inc`"), "{vc}");
                assert_eq!(witness, vec![("a".to_owned(), "100".to_owned())]);
            }
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn the_callee_ensures_is_all_the_caller_may_assume() {
        match verify_call(
            INC,
            "#[requires(a < 50)] #[ensures(result == a + 1)] fn outer(a: u8) -> u8 { inc(a) }",
        ) {
            Verdict::Counterexample { vc, .. } => assert!(vc.contains("ensures"), "{vc}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn each_call_gets_its_own_result() {
        // Two calls return unrelated values, so `p == q` is not guaranteed.
        // The argument is a literal, so the query has only the two results (16
        // bits, within the enumeration budget).
        match verify_call(
            INC,
            "fn outer() -> u8 { let p = inc(3); let q = inc(3); assert!(p == q); p }",
        ) {
            Verdict::Counterexample { vc, .. } => assert!(vc.contains("assertion"), "{vc}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn a_caller_local_does_not_capture_a_callee_parameter() {
        // The callee's `x` is the argument, not the caller's `x = 200`.
        assert_eq!(
            verify_call(
                INC,
                "#[requires(a < 50)] #[ensures(result > a)] fn outer(a: u8) -> u8 { let x: u8 = 200; let _ = x; inc(a) }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn a_call_without_a_contract_stays_unsupported() {
        assert!(matches!(
            verify_call(INC, "fn outer(a: u8) -> u8 { g(a) }"),
            Verdict::Unsupported(_)
        ));
    }

    fn verify_tier2(src: &str, bound: u32) -> Verdict {
        let item: syn::ItemFn = syn::parse_str(src).expect("test source parses");
        let body = crate::lower::lower_fn(&item).expect("test source lowers");
        let opts = Options {
            bound,
            max_paths: 10_000,
            query_timeout: None,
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
        let src =
            "fn bad() -> u8 { let mut x: u8 = 0; while x < 100 { invariant!(x < 50); x += 2; } x }";
        match verify_tier2(src, 60) {
            Verdict::Counterexample { vc, .. } => assert!(vc.contains("invariant"), "{vc}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn a_false_invariant_beyond_the_bound_is_not_proven() {
        let src =
            "fn bad() -> u8 { let mut x: u8 = 0; while x < 100 { invariant!(x < 50); x += 2; } x }";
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

    /// Verifies `caller` against the associated functions and free functions of
    /// `lib_src`, which are called by their `Type::name` path.
    fn verify_with_impl(lib_src: &str, caller_src: &str) -> Verdict {
        let file: syn::File = syn::parse_str(lib_src).expect("test source parses");
        let fns = crate::lower::verifiable_fns(&file.items);
        let contracts = crate::lower::Contracts::from_verifiable(&fns);
        let caller: syn::ItemFn = syn::parse_str(caller_src).expect("test source parses");
        let body = crate::lower::lower_fn_with(&caller, &contracts).expect("test source lowers");
        verify_body(&body, &mut Enumerate { max_bits: 16 }, &Options::default())
    }

    const COUNTER: &str = "
        struct Counter;
        impl Counter {
            #[requires(x < 100)]
            #[ensures(result > x)]
            fn bump(x: u8) -> u8 { x + 1 }
        }";

    #[test]
    fn an_associated_function_is_verified_and_called_by_its_path() {
        let caller = "#[requires(a < 100)] fn outer(a: u8) -> u8 { Counter::bump(a) }";
        let src = format!(
            "{COUNTER}
{caller}"
        );
        assert_eq!(verify_with_impl(&src, caller), Verdict::Proven);
    }

    #[test]
    fn a_call_through_an_associated_contract_can_fail_its_precondition() {
        let caller = "fn outer(a: u8) -> u8 { Counter::bump(a) }";
        let src = format!(
            "{COUNTER}
{caller}"
        );
        // With no precondition on the caller, `a` may be 100 or more.
        let verdict = verify_with_impl(&src, caller);
        assert!(
            matches!(verdict, Verdict::Counterexample { .. }),
            "{verdict:?}"
        );
    }

    /// Verifies the associated function `name` of `src` as the verifier does
    /// for a crate, with `Self` resolved to its own type.
    fn verify_named(src: &str, name: &str) -> Verdict {
        let file: syn::File = syn::parse_str(src).expect("test source parses");
        let fns = crate::lower::verifiable_fns(&file.items);
        let contracts = crate::lower::Contracts::from_verifiable(&fns);
        let func = fns
            .iter()
            .find(|f| f.name == name)
            .expect("the function is contracted");
        let body = crate::lower::lower_verifiable(func, &contracts).expect("test source lowers");
        verify_body(&body, &mut Enumerate { max_bits: 16 }, &Options::default())
    }

    #[test]
    fn self_calls_resolve_to_the_own_type() {
        let proven = "
            struct Counter;
            impl Counter {
                #[requires(x < 100)]
                #[ensures(result > x)]
                fn bump(x: u8) -> u8 { x + 1 }
                #[requires(y < 100)]
                #[ensures(result > y)]
                fn twice_bump(y: u8) -> u8 { Self::bump(y) }
            }";
        assert_eq!(verify_named(proven, "Counter::twice_bump"), Verdict::Proven);

        let unguarded = "
            struct Counter;
            impl Counter {
                #[requires(x < 100)]
                #[ensures(result > x)]
                fn bump(x: u8) -> u8 { x + 1 }
                #[requires(true)]
                fn call(y: u8) -> u8 { Self::bump(y) }
            }";
        let verdict = verify_named(unguarded, "Counter::call");
        assert!(
            matches!(verdict, Verdict::Counterexample { .. }),
            "{verdict:?}"
        );
    }

    #[test]
    fn methods_taking_self_stay_unsupported() {
        let file: syn::File =
            syn::parse_str("struct C; impl C { #[requires(true)] fn m(self) {} }")
                .expect("test source parses");
        let fns = crate::lower::verifiable_fns(&file.items);
        assert_eq!(fns.len(), 1);
        assert_eq!(fns[0].name, "C::m");
        assert!(
            crate::lower::lower_fn_with(&fns[0].item, &crate::lower::Contracts::default()).is_err()
        );
    }

    #[test]
    fn negative_witnesses_render_as_signed() {
        assert_eq!(render_int(0xFF, 8, true), "-1");
        assert_eq!(render_int(0xFF, 8, false), "255");
    }
}
