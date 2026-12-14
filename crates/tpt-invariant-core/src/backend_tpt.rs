//! The `tpt-solver` backend (todo.md, Phase 7). Compiled only with the
//! `tpt-solver` feature, which needs the sibling `tpt-solver` checkout.
//!
//! [`TptSolver`] lowers a [`Query`] to the bit-vector language of
//! `tpt-solver-core` and decides it there. Two things go beyond a plain
//! translation:
//!
//! - `Ite` and sign or zero extension are not in the engine's language. Each
//!   becomes a fresh variable with a defining constraint. Those constraints are
//!   top-level conjuncts, so the lowered query is equisatisfiable with the
//!   original.
//! - Every answer is checked by `tpt-solver-check`, the independent kernel,
//!   before it is used. A SAT model must satisfy the lowered formulas, and an
//!   UNSAT proof must validate. A rejected answer becomes `Unknown`.

use std::time::Duration;

use tpt_solver_check::bv::{check_bv_formula_model, check_bv_unsat};
use tpt_solver_check::outcome::Outcome as Kernel;
use tpt_solver_core::bv::{
    BvAssertion, BvFormula, BvOutcome, BvTerm, solve_bv_formulas_cancellable,
};
use tpt_solver_core::cancel::Cancel;

use crate::solver::{Assignment, BvExpr, BvOp, Formula, Outcome, Query, Solver, UnknownReason};

/// The engine's conflict budget for one query.
pub const DEFAULT_FUEL: u64 = 50_000_000;

/// The `tpt-solver` backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TptSolver {
    /// The engine's conflict budget. A query that exceeds it is `Unknown`.
    pub fuel: u64,
}

impl Default for TptSolver {
    fn default() -> Self {
        Self { fuel: DEFAULT_FUEL }
    }
}

impl Solver for TptSolver {
    type Query = Query;
    type Model = Assignment;

    /// The conflict budget bounds the work. With a timeout, the engine runs on a
    /// worker thread. Once the timeout passes, the bit-blasting search is told to
    /// stop, so it does not keep using CPU. The linear proof attempt has no
    /// cancellation hook, so it runs to its fuel.
    fn check(&mut self, query: &Query, timeout: Option<Duration>) -> Outcome<Assignment> {
        // The linear encoding can prove UNSAT, and it is tried first. Its other
        // answers are not used: a SAT answer may be fractional, and a timeout
        // or an unsupported query goes on to bit-blasting.
        let fuel = self.fuel;
        let linear = query.clone();
        if let Limited::Done(true) =
            run_limited(timeout, move || crate::lia::prove_unsat(&linear, fuel))
        {
            return Outcome::Unsat;
        }

        let original: Vec<u32> = query.vars().keys().copied().collect();
        let first_fresh = original.iter().max().map_or(0, |m| m + 1);
        let mut lowering = Lowering {
            side: Vec::new(),
            next: first_fresh,
        };
        let root = match lowering.formula(&query.formula) {
            Ok(root) => root,
            Err(why) => return Outcome::Unknown(UnknownReason::Unsupported(why)),
        };
        let mut formulas = lowering.side;
        formulas.push(root);
        let var_count = lowering.next;

        let fuel = self.fuel;
        let job_formulas = formulas.clone();
        let cancel = Cancel::shared();
        let job_cancel = cancel.clone();
        let answer = match run_limited(timeout, move || {
            solve_bv_formulas_cancellable(var_count, &job_formulas, fuel, &job_cancel)
        }) {
            Limited::Done(answer) => answer,
            Limited::TimedOut => {
                cancel.request();
                return Outcome::Unknown(UnknownReason::Timeout);
            }
            Limited::Failed => {
                return Outcome::Unknown(UnknownReason::Unsupported(
                    "the solver stopped without an answer".into(),
                ));
            }
        };
        match answer {
            Some(BvOutcome::Sat(model)) => {
                if check_bv_formula_model(&formulas, &model, var_count) != Kernel::Accept {
                    return Outcome::Unknown(UnknownReason::Unsupported(
                        "the kernel did not accept the model".into(),
                    ));
                }
                let values = original
                    .iter()
                    .filter_map(|&id| {
                        let value = *model.values.get(usize::try_from(id).ok()?)?;
                        Some((id, value))
                    })
                    .collect();
                Outcome::Sat(Assignment(values))
            }
            Some(BvOutcome::Unsat(cert)) => {
                if check_bv_unsat(&cert) == Kernel::Accept {
                    Outcome::Unsat
                } else {
                    Outcome::Unknown(UnknownReason::Unsupported(
                        "the kernel did not accept the proof".into(),
                    ))
                }
            }
            None => Outcome::Unknown(UnknownReason::ResourceLimit),
        }
    }
}

/// What a limited run produced.
enum Limited<T> {
    /// The job finished with this value.
    Done(T),
    /// The limit passed before the job finished.
    TimedOut,
    /// The job panicked before it produced a value.
    Failed,
}

/// Runs `job` within `limit`, when one is given.
///
/// `tpt-solver-core` has no way to stop a running solve, so with a limit the
/// job runs on a worker thread and its answer is abandoned after the limit.
/// The worker keeps using CPU until its conflict budget runs out, and the
/// answer is then dropped. The cost is bounded by that budget, not unbounded.
/// Without a limit the job runs on the calling thread.
fn run_limited<T: Send + 'static>(
    limit: Option<Duration>,
    job: impl FnOnce() -> T + Send + 'static,
) -> Limited<T> {
    use std::sync::mpsc::{RecvTimeoutError, channel};

    let Some(limit) = limit else {
        return Limited::Done(job());
    };
    let (sender, receiver) = channel();
    std::thread::spawn(move || {
        // The receiver may already be gone after a timeout. Then the answer is
        // simply dropped.
        let _ = sender.send(job());
    });
    match receiver.recv_timeout(limit) {
        Ok(value) => Limited::Done(value),
        Err(RecvTimeoutError::Timeout) => Limited::TimedOut,
        Err(RecvTimeoutError::Disconnected) => Limited::Failed,
    }
}

/// Lowers the neutral language, collecting the side constraints of fresh
/// variables.
struct Lowering {
    side: Vec<BvFormula>,
    next: u32,
}

fn fail<T>(what: &str) -> Result<T, String> {
    Err(format!("the engine has no {what}"))
}

/// The quotient or remainder of `a / b` (or of `a % b` when `remainder`), as a
/// term that the engine's own division circuit computes.
///
/// Unsigned operands use the unsigned circuit directly. Signed operands are
/// divided by magnitude, and the signs are restored afterwards: the quotient is
/// negative when the operand signs differ, and the remainder takes the sign of
/// the dividend, as Rust's `%` does. Where the division is undefined (a zero
/// divisor, or `MIN / -1` for signed operands), the VC for that condition fails,
/// so the value is not relied upon there.
fn signed_division(a: &BvExpr, b: &BvExpr, remainder: bool) -> BvExpr {
    let w = a.width();
    let sign = |e: &BvExpr| BvExpr::Extract {
        arg: Box::new(e.clone()),
        hi: w - 1,
        lo: w - 1,
    };
    let negative = |e: &BvExpr| Formula::Eq(sign(e), BvExpr::Const { width: 1, value: 1 });
    let magnitude = |e: &BvExpr| BvExpr::Ite {
        cond: Box::new(negative(e)),
        then: Box::new(BvExpr::Neg(Box::new(e.clone()))),
        els: Box::new(e.clone()),
    };
    let unsigned_div = |rem: bool| BvExpr::Div {
        num: Box::new(magnitude(a)),
        den: Box::new(magnitude(b)),
        signed: false,
        remainder: rem,
    };
    if remainder {
        let r = unsigned_div(true);
        BvExpr::Ite {
            cond: Box::new(negative(a)),
            then: Box::new(BvExpr::Neg(Box::new(r.clone()))),
            els: Box::new(r),
        }
    } else {
        let q = unsigned_div(false);
        let differ = Formula::Eq(
            BvExpr::Bin {
                op: BvOp::Xor,
                lhs: Box::new(sign(a)),
                rhs: Box::new(sign(b)),
            },
            BvExpr::Const { width: 1, value: 1 },
        );
        BvExpr::Ite {
            cond: Box::new(differ),
            then: Box::new(BvExpr::Neg(Box::new(q.clone()))),
            els: Box::new(q),
        }
    }
}

fn all_ones(width: u8) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

impl Lowering {
    fn fresh(&mut self, width: u8) -> Result<BvTerm, String> {
        let id = self.next;
        self.next += 1;
        BvTerm::var(id, width).map_or_else(|| fail("variable of this width"), Ok)
    }

    fn expr(&mut self, e: &BvExpr) -> Result<BvTerm, String> {
        match e {
            BvExpr::Var { id, width } => {
                BvTerm::var(*id, *width).map_or_else(|| fail("variable of this width"), Ok)
            }
            BvExpr::Const { width, value } => {
                BvTerm::constant(*width, *value).map_or_else(|| fail("constant of this width"), Ok)
            }
            BvExpr::Not(arg) => {
                let a = self.expr(arg)?;
                BvTerm::not(a).map_or_else(|| fail("bitwise not here"), Ok)
            }
            BvExpr::Neg(arg) => {
                let a = self.expr(arg)?;
                BvTerm::neg(a).map_or_else(|| fail("negation here"), Ok)
            }
            BvExpr::Bin { op, lhs, rhs } => {
                let l = self.expr(lhs)?;
                let r = self.expr(rhs)?;
                let built = match op {
                    BvOp::And => BvTerm::and(l, r),
                    BvOp::Or => BvTerm::or(l, r),
                    BvOp::Xor => BvTerm::xor(l, r),
                    BvOp::Add => BvTerm::add(l, r),
                    BvOp::Sub => BvTerm::sub(l, r),
                    BvOp::Mul => BvTerm::mul(l, r),
                };
                built.map_or_else(|| fail("this binary operation"), Ok)
            }
            BvExpr::Shl { arg, amount } => {
                let a = self.expr(arg)?;
                BvTerm::shl(a, *amount).map_or_else(|| fail("this shift"), Ok)
            }
            BvExpr::Lshr { arg, amount } => {
                let a = self.expr(arg)?;
                BvTerm::lshr(a, *amount).map_or_else(|| fail("this shift"), Ok)
            }
            BvExpr::Extract { arg, hi, lo } => {
                let a = self.expr(arg)?;
                BvTerm::extract(a, *hi, *lo).map_or_else(|| fail("this extraction"), Ok)
            }
            BvExpr::Extend { arg, width, signed } => self.extend(arg, *width, *signed),
            BvExpr::Div {
                num,
                den,
                signed,
                remainder,
            } => {
                if *signed {
                    let expr = signed_division(num, den, *remainder);
                    self.expr(&expr)
                } else {
                    let a = self.expr(num)?;
                    let b = self.expr(den)?;
                    let term = if *remainder {
                        BvTerm::urem(a, b)
                    } else {
                        BvTerm::udiv(a, b)
                    };
                    term.map_or_else(|| fail("division of this width"), Ok)
                }
            }
            BvExpr::Ite { cond, then, els } => {
                let width = e.width();
                let c = self.formula(cond)?;
                let t = self.expr(then)?;
                let f = self.expr(els)?;
                let value = self.fresh(width)?;
                let eq_then = BvAssertion::eq(value.clone(), t)
                    .map_or_else(|| fail("this equality"), |a| Ok(BvFormula::Atom(a)))?;
                let eq_else = BvAssertion::eq(value.clone(), f)
                    .map_or_else(|| fail("this equality"), |a| Ok(BvFormula::Atom(a)))?;
                self.side.push(BvFormula::Or(vec![
                    BvFormula::And(vec![c.clone(), eq_then]),
                    BvFormula::And(vec![BvFormula::Not(Box::new(c)), eq_else]),
                ]));
                Ok(value)
            }
        }
    }

    /// A fresh `width`-bit value that holds `arg` zero- or sign-extended.
    fn extend(&mut self, arg: &BvExpr, width: u8, signed: bool) -> Result<BvTerm, String> {
        let from = arg.width();
        let a = self.expr(arg)?;
        let value = self.fresh(width)?;
        let low = BvTerm::extract(value.clone(), from - 1, 0)
            .map_or_else(|| fail("this extraction"), Ok)?;
        let low_eq = BvAssertion::eq(low, a.clone())
            .map_or_else(|| fail("this equality"), |x| Ok(BvFormula::Atom(x)))?;
        self.side.push(low_eq);
        if width > from {
            let high_width = width - from;
            let high = BvTerm::extract(value.clone(), width - 1, from)
                .map_or_else(|| fail("this extraction"), Ok)?;
            let zeros = BvTerm::constant(high_width, 0)
                .map_or_else(|| fail("constant of this width"), Ok)?;
            let high_zero = BvAssertion::eq(high.clone(), zeros)
                .map_or_else(|| fail("this equality"), |x| Ok(BvFormula::Atom(x)))?;
            let fill = if signed {
                let sign = BvTerm::extract(a, from - 1, from - 1)
                    .map_or_else(|| fail("this extraction"), Ok)?;
                let one = BvTerm::constant(1, 1).map_or_else(|| fail("constant"), Ok)?;
                let zero = BvTerm::constant(1, 0).map_or_else(|| fail("constant"), Ok)?;
                let ones = BvTerm::constant(high_width, all_ones(high_width))
                    .map_or_else(|| fail("constant of this width"), Ok)?;
                let sign_one = BvAssertion::eq(sign.clone(), one)
                    .map_or_else(|| fail("this equality"), |x| Ok(BvFormula::Atom(x)))?;
                let sign_zero = BvAssertion::eq(sign, zero)
                    .map_or_else(|| fail("this equality"), |x| Ok(BvFormula::Atom(x)))?;
                let high_ones = BvAssertion::eq(high, ones)
                    .map_or_else(|| fail("this equality"), |x| Ok(BvFormula::Atom(x)))?;
                BvFormula::Or(vec![
                    BvFormula::And(vec![sign_one, high_ones]),
                    BvFormula::And(vec![sign_zero, high_zero]),
                ])
            } else {
                high_zero
            };
            self.side.push(fill);
        }
        Ok(value)
    }

    /// The single-letter names are the left and right operands of `Eq` and `Ult`.
    #[allow(clippy::many_single_char_names)]
    fn formula(&mut self, f: &Formula) -> Result<BvFormula, String> {
        Ok(match f {
            Formula::Const(b) => BvFormula::Const(*b),
            Formula::Eq(l, r) => {
                let a = self.expr(l)?;
                let b = self.expr(r)?;
                BvFormula::Atom(BvAssertion::eq(a, b).map_or_else(|| fail("this equality"), Ok)?)
            }
            Formula::Ult(l, r) => {
                let a = self.expr(l)?;
                let b = self.expr(r)?;
                BvFormula::Atom(BvAssertion::ult(a, b).map_or_else(|| fail("this comparison"), Ok)?)
            }
            Formula::Not(inner) => BvFormula::Not(Box::new(self.formula(inner)?)),
            Formula::And(parts) => BvFormula::And(
                parts
                    .iter()
                    .map(|part| self.formula(part))
                    .collect::<Result<_, _>>()?,
            ),
            Formula::Or(parts) => BvFormula::Or(
                parts
                    .iter()
                    .map(|part| self.formula(part))
                    .collect::<Result<_, _>>()?,
            ),
        })
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::solver::{Enumerate, eval_formula, vc_query};
    use crate::symbolic::{Options, generate_vcs, infer_types};
    use crate::verify::{Verdict, verify_body};

    fn lower(src: &str) -> crate::cfg::Body {
        let item: syn::ItemFn = syn::parse_str(src).unwrap();
        crate::lower::lower_fn(&item).unwrap()
    }

    fn verdict(src: &str) -> Verdict {
        verify_body(&lower(src), &mut TptSolver::default(), &Options::default())
    }

    /// On functions small enough to enumerate, the engine and the enumerator
    /// agree on every VC, and every engine model satisfies the query.
    fn assert_agrees_with_enumeration(src: &str) {
        let body = lower(src);
        let types = infer_types(&body).unwrap();
        let set = generate_vcs(&body, &Options::default()).unwrap();
        for vc in &set.vcs {
            let query = vc_query(&types, vc).unwrap();
            let expected = Enumerate { max_bits: 16 }.check(&query, None);
            let got = TptSolver::default().check(&query, None);
            match (&expected, &got) {
                (Outcome::Sat(_), Outcome::Sat(model)) => {
                    let env = model.0.clone();
                    assert!(eval_formula(&query.formula, &env), "{src}: bad model");
                }
                (Outcome::Unsat, Outcome::Unsat) => {}
                _ => panic!("{src}: engine {got:?}, enumeration {expected:?}"),
            }
        }
    }

    #[test]
    fn agrees_with_enumeration_on_small_functions() {
        assert_agrees_with_enumeration("fn a(x: u8) -> u8 { x + 1 }");
        assert_agrees_with_enumeration("fn g(x: i8) -> i8 { if x > 0 { x } else { -x } }");
        assert_agrees_with_enumeration("fn q(a: i8, b: i8) -> i8 { a / b }");
        assert_agrees_with_enumeration("fn m(x: i8, y: i8) -> i8 { x.min(y).max(-5).abs() }");
        assert_agrees_with_enumeration("fn c(x: i8) -> u16 { x as u16 }");
        assert_agrees_with_enumeration("fn c(x: u16) -> i8 { x as i8 }");
    }

    #[test]
    fn decides_64_bit_overflow_that_enumeration_cannot() {
        assert_eq!(
            verdict("fn a(x: u64) -> u64 { x + 1 }"),
            Verdict::Counterexample {
                vc: "arithmetic overflow in `+` on u64".into(),
                witness: vec![("x".into(), "18446744073709551615".into())],
                line: 1,
            }
        );
    }

    #[test]
    fn decides_signed_64_bit_cases() {
        match verdict("fn s(x: i64) -> i64 { x + 1 }") {
            Verdict::Counterexample { witness, .. } => {
                assert_eq!(witness, vec![("x".into(), "9223372036854775807".into())]);
            }
            other => panic!("expected overflow, got {other:?}"),
        }
        match verdict("fn m(x: i64) -> i64 { x.abs() }") {
            Verdict::Counterexample { vc, witness, .. } => {
                assert!(vc.contains("abs"), "{vc}");
                assert_eq!(witness, vec![("x".into(), "-9223372036854775808".into())]);
            }
            other => panic!("expected abs overflow, got {other:?}"),
        }
    }

    #[test]
    fn proves_a_64_bit_function_under_its_requires() {
        assert_eq!(
            verdict("#[requires(x < 100)] fn a(x: u64) -> u64 { x + 1 }"),
            Verdict::Proven
        );
    }

    #[test]
    fn widening_casts_are_decided() {
        assert_eq!(verdict("fn c(x: i8) -> i64 { x as i64 }"), Verdict::Proven);
    }

    #[test]
    fn decides_64_bit_multiplication_overflow() {
        match verdict("fn m(x: u64, y: u64) -> u64 { x * y }") {
            Verdict::Counterexample { vc, witness, .. } => {
                assert!(vc.contains("`*`"), "{vc}");
                assert_eq!(witness.len(), 2);
            }
            other => panic!("expected overflow, got {other:?}"),
        }
    }

    #[test]
    fn proves_a_64_bit_product_when_its_operands_are_small() {
        assert_eq!(
            verdict(
                "#[requires(x < 16)] #[requires(y < 16)] fn m(x: u64, y: u64) -> u64 { x * y }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn division_by_zero_is_a_counterexample_with_zero_divisor() {
        match verdict("fn q(a: u8, b: u8) -> u8 { a / b }") {
            Verdict::Counterexample { vc, witness, .. } => {
                assert!(vc.contains("division by zero"), "{vc}");
                assert!(
                    witness.contains(&("b".to_owned(), "0".to_owned())),
                    "{witness:?}"
                );
            }
            other => panic!("expected division by zero, got {other:?}"),
        }
    }

    #[test]
    fn proves_unsigned_quotient_and_remainder_properties() {
        assert_eq!(
            verdict(
                "#[requires(b != 0)] #[ensures(result <= a)] fn q(a: u8, b: u8) -> u8 { a / b }"
            ),
            Verdict::Proven
        );
        assert_eq!(
            verdict(
                "#[requires(b != 0)] #[ensures(result < b)] fn r(a: u8, b: u8) -> u8 { a % b }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn a_wrong_quotient_bound_is_a_counterexample() {
        assert!(matches!(
            verdict(
                "#[requires(b != 0)] #[ensures(result < b)] fn q(a: u8, b: u8) -> u8 { a / b }"
            ),
            Verdict::Counterexample { .. }
        ));
    }

    #[test]
    fn proves_signed_division_facts() {
        assert_eq!(
            verdict(
                "#[requires(b > 0)] #[ensures(result < b)] #[ensures(result > -b)] fn r(a: i8, b: i8) -> i8 { a % b }"
            ),
            Verdict::Proven
        );
        assert_eq!(
            verdict(
                "#[requires(a >= 0)] #[requires(b > 0)] #[ensures(result >= 0)] fn q(a: i8, b: i8) -> i8 { a / b }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn signed_quotient_sign_follows_the_operands() {
        // The quotient is negative exactly when the operand signs differ, or
        // it is zero. This holds for every operand pair with the divisor
        // defined, and it does not depend on the magnitude circuit.
        assert_eq!(
            verdict(
                "#[requires(b != 0)] #[requires(a != -128 || b != -1)] \
                 #[ensures(result == 0 || (result < 0) == ((a < 0) != (b < 0)))] \
                 fn q(a: i8, b: i8) -> i8 { a / b }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn signed_remainder_takes_the_dividend_sign() {
        assert_eq!(
            verdict(
                "#[requires(b != 0)] #[requires(a != -128 || b != -1)] \
                 #[ensures(result == 0 || (result < 0) == (a < 0))] \
                 fn r(a: i8, b: i8) -> i8 { a % b }"
            ),
            Verdict::Proven
        );
    }

    #[test]
    fn a_wrong_signed_sign_rule_is_refuted() {
        // The rule for the remainder is false for a negative divisor in
        // general, so the engine must find a counterexample.
        assert!(matches!(
            verdict(
                "#[requires(b != 0)] #[requires(a != -128 || b != -1)] \
                 #[ensures(result == 0 || (result < 0) == (b < 0))] \
                 fn r(a: i8, b: i8) -> i8 { a % b }"
            ),
            Verdict::Counterexample { .. }
        ));
    }

    #[test]
    fn proves_arithmetic_shift_right_bounds() {
        assert_eq!(
            verdict("#[requires(a >= 0)] #[ensures(result <= a)] fn s(a: i8) -> i8 { a >> 1 }"),
            Verdict::Proven
        );
    }
}
