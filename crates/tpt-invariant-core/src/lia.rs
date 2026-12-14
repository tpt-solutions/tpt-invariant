//! A linear encoding of the query language, used to prove UNSAT answers
//! through the rational lazy DPLL(T) engine of `tpt-solver-core`
//! (todo.md, Phase 7).
//!
//! A term of width `w` denotes an integer in `0..2^w`. Wrap-around is modelled
//! with a carry: `a + b = r + 2^w·k` with `k` in `{0, 1}`, so the encoding stays
//! linear. Only the linear fragment is covered: variables, constants, `+`, `-`,
//! negation, `!`, multiplication by a constant, constant shifts, extraction,
//! unsigned extension, and the comparisons `==` and `<`. Anything else is not
//! encoded, and the query goes to bit-blasting.
//!
//! The encoding is solved over the rationals. UNSAT over the rationals implies
//! UNSAT over the integers, so an UNSAT answer proves the query. A SAT answer
//! may have fractional values, so it is never a counterexample. [`prove_unsat`]
//! therefore answers only `true` or `false`, and the caller bit-blasts every
//! other query.
//!
//! The UNSAT answer is checked by `tpt-solver-check`: each theory lemma must
//! check, and an LRAT refutation of the propositional problem must validate.

use tpt_solver_check::dpllt::{check_gomory_lemma, check_theory_lemma};
use tpt_solver_check::lrat::{LratProof, LratStep, check_proof};
use tpt_solver_check::outcome::Outcome as Kernel;
use tpt_solver_core::dpllt::{DptOutcome, DptProblem, LemmaCert, TheoryAtom, solve};
use tpt_solver_core::engine::SolveResult;
use tpt_solver_core::ir::{Lit, VarId};
use tpt_solver_core::lra::LinConstraint;
use tpt_solver_core::rational::Rational;
use tpt_solver_core::sat::solve_cnf;

use std::collections::BTreeMap;

use crate::solver::{BvExpr, BvOp, Formula, Query};

/// The widest term the encoding handles. Keeps every coefficient and bound
/// inside the engine's `i128` rationals.
const MAX_WIDTH: u8 = 64;

/// An atom under construction: its SAT variable, its sparse coefficients over
/// theory variables, and its right-hand side.
struct PendingAtom {
    var: i32,
    coeffs: Vec<(usize, i128)>,
    rhs: i128,
}

/// The clauses and atoms of one query.
#[derive(Default)]
struct Encoding {
    sat_vars: u32,
    theory_vars: usize,
    atoms: Vec<PendingAtom>,
    clauses: Vec<Vec<i32>>,
    /// The theory variable of each query variable, with its width. Shared by
    /// every occurrence of the variable.
    named: BTreeMap<u32, (usize, u8)>,
    /// Theory variables fixed to a constant. They are folded into the
    /// right-hand sides, so the engine never sees them.
    fixed: BTreeMap<usize, i128>,
}

impl Encoding {
    fn new_sat(&mut self) -> i32 {
        self.sat_vars += 1;
        i32::try_from(self.sat_vars).unwrap_or(i32::MAX)
    }

    fn new_theory(&mut self) -> usize {
        let var = self.theory_vars;
        self.theory_vars += 1;
        var
    }

    /// The positive literal of the atom `Σ coeffs·x <= rhs`.
    fn atom(&mut self, coeffs: Vec<(usize, i128)>, rhs: i128) -> i32 {
        let var = self.new_sat();
        self.atoms.push(PendingAtom { var, coeffs, rhs });
        var
    }

    /// A fresh theory variable known to lie in `0..=max`.
    fn bounded(&mut self, max: i128) -> usize {
        let x = self.new_theory();
        let le = self.atom(vec![(x, 1)], max);
        let ge = self.atom(vec![(x, -1)], 0);
        self.clauses.push(vec![le]);
        self.clauses.push(vec![ge]);
        x
    }

    /// A fresh theory variable known to be `0` or `1`. The rational engine
    /// would otherwise take the value 1/2. The disjunction `x <= 0 or x >= 1`
    /// excludes the open interval `(0, 1)`, which leaves exactly the two
    /// integers.
    fn bit(&mut self) -> usize {
        let x = self.bounded(1);
        let low = self.atom(vec![(x, 1)], 0);
        let high = self.atom(vec![(x, -1)], -1);
        self.clauses.push(vec![low, high]);
        x
    }

    /// A theory variable fixed to `value`. It has no atoms of its own, so the
    /// problem gets the value through the right-hand sides.
    fn constant(&mut self, value: i128) -> usize {
        let x = self.new_theory();
        self.fixed.insert(x, value);
        x
    }

    /// Asserts `Σ coeffs·x == rhs`.
    fn assert_eq(&mut self, coeffs: Vec<(usize, i128)>, rhs: i128) {
        let negated = coeffs.iter().map(|&(x, c)| (x, -c)).collect();
        let le = self.atom(coeffs, rhs);
        let ge = self.atom(negated, -rhs);
        self.clauses.push(vec![le]);
        self.clauses.push(vec![ge]);
    }

    /// `r = c·a mod 2^w`, with `r` in `0..2^w`. `c` is a non-negative constant
    /// below `2^w`. The carry `k` is `floor(c·a / 2^w)`, which lies in `0..c`.
    fn scaled(&mut self, c: i128, a: usize, modulus: i128) -> usize {
        if c == 0 {
            return self.constant(0);
        }
        let r = self.bounded(modulus - 1);
        let k = self.bounded(c - 1);
        self.assert_eq(vec![(a, c), (r, -1), (k, -modulus)], 0);
        r
    }

    /// `a >> s` for an operand of width `aw`, with `s < aw`.
    fn shift_right(&mut self, a: usize, s: u32, aw: u8) -> usize {
        let divisor = 1i128 << s;
        let max = ((1i128 << aw) - 1) >> s;
        // A quotient of 0 or 1 is a carry, which needs the same integrality
        // as the carries of `binary` (see `bit`).
        let q = if max == 1 {
            self.bit()
        } else {
            self.bounded(max)
        };
        let rem = self.bounded(divisor - 1);
        // a = divisor·q + rem
        self.assert_eq(vec![(a, 1), (q, -divisor), (rem, -1)], 0);
        q
    }

    /// The theory variable of a term of width `w`, or `None` when the term is
    /// outside the linear fragment.
    fn term(&mut self, expr: &BvExpr) -> Option<usize> {
        let w = expr.width();
        if w == 0 || w > MAX_WIDTH {
            return None;
        }
        let modulus = 1i128 << w;
        let max = modulus - 1;
        match expr {
            BvExpr::Var { id, width } => {
                if let Some(&(x, known)) = self.named.get(id) {
                    return (known == *width).then_some(x);
                }
                let x = self.bounded(max);
                self.named.insert(*id, (x, *width));
                Some(x)
            }
            BvExpr::Const { value, .. } => Some(self.constant(i128::try_from(*value).ok()?)),
            BvExpr::Not(arg) => {
                let a = self.term(arg)?;
                let r = self.bounded(max);
                // r + a = max
                self.assert_eq(vec![(r, 1), (a, 1)], max);
                Some(r)
            }
            BvExpr::Neg(arg) => {
                let a = self.term(arg)?;
                let r = self.bounded(max);
                let k = self.bit();
                // r + a = 2^w·k, which is 0 for a = 0 and 2^w - a otherwise.
                self.assert_eq(vec![(r, 1), (a, 1), (k, -modulus)], 0);
                Some(r)
            }
            BvExpr::Bin { op, lhs, rhs } => self.binary(*op, lhs, rhs, w),
            BvExpr::Shl { arg, amount } => {
                if *amount >= w {
                    return Some(self.constant(0));
                }
                let a = self.term(arg)?;
                Some(self.scaled(1i128 << amount, a, modulus))
            }
            BvExpr::Lshr { arg, amount } => {
                let aw = arg.width();
                if *amount >= aw {
                    return Some(self.constant(0));
                }
                let a = self.term(arg)?;
                Some(self.shift_right(a, u32::from(*amount), aw))
            }
            BvExpr::Extract { arg, lo, .. } => {
                let aw = arg.width();
                let a = self.term(arg)?;
                let shifted = self.shift_right(a, u32::from(*lo), aw);
                // shifted = 2^w·t + r, with r the extracted bits.
                let r = self.bounded(max);
                let t = self.new_theory();
                let nonneg = self.atom(vec![(t, -1)], 0);
                self.clauses.push(vec![nonneg]);
                self.assert_eq(vec![(shifted, 1), (t, -modulus), (r, -1)], 0);
                Some(r)
            }
            // An unsigned extension keeps the value. A signed one needs a sign
            // case split, which the encoding does not cover.
            BvExpr::Extend { arg, signed, .. } => {
                if *signed {
                    None
                } else {
                    self.term(arg)
                }
            }
            BvExpr::Div { .. } | BvExpr::Ite { .. } => None,
        }
    }

    fn binary(&mut self, op: BvOp, lhs: &BvExpr, rhs: &BvExpr, w: u8) -> Option<usize> {
        let modulus = 1i128 << w;
        match op {
            BvOp::Add => {
                let a = self.term(lhs)?;
                let b = self.term(rhs)?;
                let r = self.bounded(modulus - 1);
                let k = self.bit();
                // a + b = r + 2^w·k
                self.assert_eq(vec![(a, 1), (b, 1), (r, -1), (k, -modulus)], 0);
                Some(r)
            }
            BvOp::Sub => {
                let a = self.term(lhs)?;
                let b = self.term(rhs)?;
                let r = self.bounded(modulus - 1);
                let k = self.bit();
                // a - b = r - 2^w·k
                self.assert_eq(vec![(a, 1), (b, -1), (r, -1), (k, modulus)], 0);
                Some(r)
            }
            BvOp::Mul => match (const_value(lhs), const_value(rhs)) {
                (Some(c), _) => {
                    let b = self.term(rhs)?;
                    Some(self.scaled(c, b, modulus))
                }
                (None, Some(c)) => {
                    let a = self.term(lhs)?;
                    Some(self.scaled(c, a, modulus))
                }
                (None, None) => None,
            },
            BvOp::And | BvOp::Or | BvOp::Xor => None,
        }
    }

    /// The SAT literal that holds exactly when `formula` does.
    fn formula(&mut self, formula: &Formula) -> Option<i32> {
        match formula {
            Formula::Const(value) => {
                let lit = self.new_sat();
                self.clauses.push(vec![if *value { lit } else { -lit }]);
                Some(lit)
            }
            Formula::Eq(a, b) => {
                let ta = self.term(a)?;
                let tb = self.term(b)?;
                let le = self.atom(vec![(ta, 1), (tb, -1)], 0);
                let ge = self.atom(vec![(tb, 1), (ta, -1)], 0);
                let eq = self.new_sat();
                // eq <-> (le and ge)
                self.clauses.push(vec![-eq, le]);
                self.clauses.push(vec![-eq, ge]);
                self.clauses.push(vec![eq, -le, -ge]);
                Some(eq)
            }
            Formula::Ult(a, b) => {
                let ta = self.term(a)?;
                let tb = self.term(b)?;
                // ta < tb, that is ta - tb <= -1 over the integers
                Some(self.atom(vec![(ta, 1), (tb, -1)], -1))
            }
            Formula::Not(inner) => Some(-self.formula(inner)?),
            Formula::And(parts) => {
                let lits = parts
                    .iter()
                    .map(|p| self.formula(p))
                    .collect::<Option<Vec<_>>>()?;
                let gate = self.new_sat();
                // gate <-> and(lits)
                for &lit in &lits {
                    self.clauses.push(vec![-gate, lit]);
                }
                let mut long = vec![gate];
                long.extend(lits.iter().map(|&lit| -lit));
                self.clauses.push(long);
                Some(gate)
            }
            Formula::Or(parts) => {
                let lits = parts
                    .iter()
                    .map(|p| self.formula(p))
                    .collect::<Option<Vec<_>>>()?;
                let gate = self.new_sat();
                // gate <-> or(lits)
                let mut long = vec![-gate];
                long.extend(lits.iter().copied());
                self.clauses.push(long);
                for &lit in &lits {
                    self.clauses.push(vec![gate, -lit]);
                }
                Some(gate)
            }
        }
    }

    /// The problem for the engine, with `root` asserted. Fixed variables are
    /// folded into the right-hand sides, and the free variables are renumbered
    /// densely. `None` when a coefficient does not fit the engine's rationals.
    fn into_problem(mut self, root: i32) -> Option<DptProblem> {
        self.clauses.push(vec![root]);
        let mut index: Vec<Option<usize>> = vec![None; self.theory_vars];
        let mut free = 0usize;
        for (x, slot) in index.iter_mut().enumerate() {
            if !self.fixed.contains_key(&x) {
                *slot = Some(free);
                free += 1;
            }
        }
        let n = free;
        let mut atoms = Vec::with_capacity(self.atoms.len());
        for pending in self.atoms {
            let mut coeffs = vec![Rational::zero(); n];
            let mut rhs = pending.rhs;
            for (x, c) in pending.coeffs {
                if let Some(value) = self.fixed.get(&x) {
                    rhs = rhs.checked_sub(c.checked_mul(*value)?)?;
                } else {
                    let j = index[x]?;
                    coeffs[j] = coeffs[j].add(Rational::new(c, 1)?)?;
                }
            }
            atoms.push(TheoryAtom {
                var: pending.var,
                constraint: LinConstraint::le(coeffs, Rational::new(rhs, 1)?),
            });
        }
        Some(DptProblem {
            var_count: self.sat_vars,
            clauses: self.clauses,
            atoms,
            n_theory_vars: n,
            // Rational mode. See the module documentation.
            int_mode: false,
        })
    }
}

fn const_value(expr: &BvExpr) -> Option<i128> {
    match expr {
        BvExpr::Const { value, .. } => i128::try_from(*value).ok(),
        // An unsigned extension of a constant is the same constant.
        BvExpr::Extend {
            arg, signed: false, ..
        } => const_value(arg),
        _ => None,
    }
}

/// The literals of a clause over the proof checker's variables. `None` when a
/// literal is outside the variable range, so the clause is never altered.
fn lits(clause: &[i32]) -> Option<Vec<Lit<()>>> {
    clause
        .iter()
        .map(|&l| VarId::new(l.unsigned_abs()).map(|v| Lit::new(v, l > 0)))
        .collect()
}

/// Whether the linear encoding of `query` is unsatisfiable, with the
/// certificate checked by the kernel. `true` proves the query. `false` means
/// the query is outside the fragment, or the engine did not prove it UNSAT
/// (including on a SAT answer, which may be fractional). The caller must then
/// decide the query some other way. `fuel` bounds the engine.
#[must_use]
pub fn prove_unsat(query: &Query, fuel: u64) -> bool {
    let mut encoding = Encoding::default();
    let Some(root) = encoding.formula(&query.formula) else {
        return false;
    };
    let Some(problem) = encoding.into_problem(root) else {
        return false;
    };
    let DptOutcome::Unsat {
        lemmas,
        var_count,
        atoms,
        extra_clauses,
    } = solve(&problem, fuel)
    else {
        return false;
    };
    for lemma in &lemmas {
        let verdict = match &lemma.cert {
            LemmaCert::Farkas(cert) => check_theory_lemma(&atoms, false, &lemma.clause, cert),
            LemmaCert::Gomory(cert) => check_gomory_lemma(&atoms, false, &lemma.clause, cert),
        };
        if !matches!(verdict, Kernel::Accept) {
            return false;
        }
    }
    let mut clauses = problem.clauses;
    clauses.extend(extra_clauses);
    clauses.extend(lemmas.iter().map(|lemma| lemma.clause.clone()));
    let answer = solve_cnf(var_count, &clauses, fuel);
    if answer.result != SolveResult::Unsat {
        return false;
    }
    let Some(cnf) = clauses.iter().map(|c| lits(c)).collect::<Option<Vec<_>>>() else {
        return false;
    };
    let Some(steps) = answer
        .proof
        .iter()
        .map(|c| {
            lits(c).map(|clause| LratStep {
                clause,
                hints: Vec::new(),
            })
        })
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let proof = LratProof::new(steps);
    matches!(check_proof(&cnf, &proof, var_count), Kernel::Accept)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::{Enumerate, Solver, vc_query};
    use crate::symbolic::{Options, generate_vcs, infer_types};

    const FUEL: u64 = 10_000_000;

    fn lower(src: &str) -> crate::cfg::Body {
        let item: syn::ItemFn = syn::parse_str(src).unwrap();
        crate::lower::lower_fn(&item).unwrap()
    }

    /// Where LIA proves a VC, the exhaustive search must find it unsatisfiable.
    fn agrees_with_enumeration(src: &str) {
        let body = lower(src);
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        for vc in &set.vcs {
            let query = vc_query(&types, vc).expect("translates");
            if prove_unsat(&query, FUEL) {
                let brute = Enumerate { max_bits: 16 }.check(&query, None);
                assert_eq!(brute, crate::solver::Outcome::Unsat, "{src}");
            }
        }
    }

    #[test]
    fn small_linear_proofs_agree_with_enumeration() {
        agrees_with_enumeration("fn a(x: u8) -> u8 { x + 1 }");
        agrees_with_enumeration("fn b(x: u8, y: u8) -> u8 { x - y }");
        agrees_with_enumeration("fn e(x: u8) -> u8 { x * 3 }");
        agrees_with_enumeration("fn s(x: u8) -> u8 { let y = x >> 2; assert!(y <= 63); y }");
        agrees_with_enumeration("fn t(x: u8) -> u8 { let y = x << 1; assert!(y < 200); y }");
        agrees_with_enumeration("fn k(x: u8) -> u8 { let y = !x; assert!(y == 255 - x); y }");
        agrees_with_enumeration("fn c(x: u8, y: u8) -> u8 { if x < y { x } else { y } }");
        agrees_with_enumeration(
            "fn p(x: u8) -> u8 { let y = x; assert!(y + 0 == x); x.wrapping_add(7) }",
        );
    }

    #[test]
    fn a_false_claim_is_not_proven() {
        // The VC fails at x = 255, so LIA must not claim it is unsatisfiable.
        let body = lower("fn w(x: u8) -> u8 { let y = x + 1; assert!(y > x); y }");
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        assert!(
            set.vcs
                .iter()
                .any(|vc| !prove_unsat(&vc_query(&types, vc).expect("translates"), FUEL))
        );
    }

    #[test]
    fn a_single_carry_overflow_is_proven() {
        // The one overflow check of `n + n` under `n < 100`. Chained overflow
        // checks, such as `(n + n) + 10`, are not proven here yet: the shift
        // that detects them needs integrality the rational encoding lacks.
        let body = lower("#[requires(n < 100)] fn f(n: u8) -> u8 { n + n }");
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        assert!(!set.vcs.is_empty());
        for vc in &set.vcs {
            let q = vc_query(&types, vc).expect("translates");
            assert!(prove_unsat(&q, FUEL), "VC {:?}", vc.kind);
        }
    }

    #[test]
    fn chained_overflow_checks_are_proven() {
        // Two overflow checks: the second depends on the carry of the first.
        let body = lower("#[requires(n < 100)] fn f(n: u8) -> u8 { let k = n + n; k + 10 }");
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        assert!(!set.vcs.is_empty());
        for vc in &set.vcs {
            let q = vc_query(&types, vc).expect("translates");
            assert!(prove_unsat(&q, FUEL), "VC {:?}", vc.kind);
        }
    }

    #[test]
    fn nonlinear_queries_are_not_proven() {
        // Variable multiplication is outside the linear fragment.
        let body = lower("fn m(x: u8, y: u8) -> u8 { x * y }");
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        for vc in &set.vcs {
            assert!(!prove_unsat(
                &vc_query(&types, vc).expect("translates"),
                FUEL
            ));
        }
    }
}
