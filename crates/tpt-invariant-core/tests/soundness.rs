//! Differential soundness test (todo.md, Phase 10).
//!
//! Random straight-line `u8` and `i8` programs are checked two ways. The
//! verifier gives a verdict. An independent concrete evaluator runs the same
//! expression tree on every input of the type's domain (65,536 pairs for
//! `u8`, and the same count for `i8`). The two must agree:
//!
//! - if some input panics (overflow, division by zero, or a failed `assert!`),
//!   the verdict must be a counterexample, and its witness must reproduce a
//!   panic when evaluated concretely;
//! - if no input panics, the verdict must be `Proven`.
//!
//! Two program families are generated. In the risky family, any operator can
//! overflow, so counterexamples are common. In the safe family, the operators
//! cannot panic and the assertion always holds, so proofs are common. Both
//! outcomes must occur for each type, or the test checks little. The generator
//! is a fixed xorshift stream, so a failure can be reproduced.

#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    clippy::many_single_char_names
)] // Random draws are narrowed on purpose.

use tpt_invariant_core::cfg::Body;
use tpt_invariant_core::lower::lower_fn;
use tpt_invariant_core::solver::Enumerate;
use tpt_invariant_core::symbolic::Options;
use tpt_invariant_core::verify::{Verdict, verify_body};

/// The integer type of a generated program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    U8,
    I8,
}

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::U8 => "u8",
            Ty::I8 => "i8",
        }
    }

    /// The smallest and largest value of the type.
    fn bounds(self) -> (i64, i64) {
        match self {
            Ty::U8 => (0, 255),
            Ty::I8 => (-128, 127),
        }
    }

    /// Literals are drawn from this range. `i8::MIN` is left out, because a
    /// negated literal of 128 is not a valid `i8` literal.
    fn literal_bounds(self) -> (i64, i64) {
        match self {
            Ty::U8 => (0, 255),
            Ty::I8 => (-127, 127),
        }
    }

    fn contains(self, v: i64) -> bool {
        let (lo, hi) = self.bounds();
        (lo..=hi).contains(&v)
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
}

impl Op {
    fn symbol(self) -> &'static str {
        match self {
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::Rem => "%",
            Op::And => "&",
            Op::Or => "|",
            Op::Xor => "^",
        }
    }
}

#[derive(Clone, Debug)]
enum Expr {
    Lit(i64),
    X,
    Y,
    Bin(Op, Box<Expr>, Box<Expr>),
}

impl Expr {
    fn render(&self) -> String {
        match self {
            // Negative literals are parenthesised so `a - (-3)` reads cleanly.
            Expr::Lit(v) if *v < 0 => format!("({v})"),
            Expr::Lit(v) => v.to_string(),
            Expr::X => "x".to_owned(),
            Expr::Y => "y".to_owned(),
            Expr::Bin(op, l, r) => format!("({} {} {})", l.render(), op.symbol(), r.render()),
        }
    }

    fn has_var(&self) -> bool {
        match self {
            Expr::Lit(_) => false,
            Expr::X | Expr::Y => true,
            Expr::Bin(_, l, r) => l.has_var() || r.has_var(),
        }
    }

    /// The concrete value, or `Err(())` when the evaluation panics in Rust:
    /// an overflow, a division or remainder by zero, or `MIN / -1` and
    /// `MIN % -1`. This is the oracle, written independently of the verifier.
    ///
    /// Arithmetic is done exactly in `i64` and then range-checked, which is
    /// safe because every operand is within `i8` or `u8`.
    fn eval(&self, ty: Ty, x: i64, y: i64) -> Result<i64, ()> {
        match self {
            Expr::Lit(v) => Ok(*v),
            Expr::X => Ok(x),
            Expr::Y => Ok(y),
            Expr::Bin(op, l, r) => {
                let a = l.eval(ty, x, y)?;
                let b = r.eval(ty, x, y)?;
                let exact = match op {
                    Op::Add => a + b,
                    Op::Sub => a - b,
                    Op::Mul => a * b,
                    Op::Div | Op::Rem => {
                        let (lo, _) = ty.bounds();
                        if b == 0 || (b == -1 && a == lo && ty == Ty::I8) {
                            return Err(());
                        }
                        if matches!(op, Op::Div) { a / b } else { a % b }
                    }
                    Op::And => return Ok(a & b),
                    Op::Or => return Ok(a | b),
                    Op::Xor => return Ok(a ^ b),
                };
                if ty.contains(exact) {
                    Ok(exact)
                } else {
                    Err(())
                }
            }
        }
    }
}

/// A fixed xorshift64 stream.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// A literal in the type's literal range, as an `i64`.
    fn literal(&mut self, ty: Ty) -> i64 {
        let (lo, hi) = ty.literal_bounds();
        lo + self.below((hi - lo + 1) as u64) as i64
    }

    /// A small literal, between -4 and 3 for `i8` and 0 and 7 for `u8`.
    fn small_literal(&mut self, ty: Ty) -> i64 {
        let base = if ty == Ty::I8 { -4 } else { 0 };
        base + self.below(8) as i64
    }

    /// An operator. In the safe family only operators that cannot panic are
    /// drawn, and a divisor is a non-zero literal (see `expr`).
    fn op(&mut self, safe: bool) -> Op {
        if safe {
            [Op::And, Op::Or, Op::Xor, Op::Div, Op::Rem][self.below(5) as usize]
        } else {
            [
                Op::Add,
                Op::Sub,
                Op::Mul,
                Op::Div,
                Op::Rem,
                Op::And,
                Op::Or,
                Op::Xor,
            ][self.below(8) as usize]
        }
    }

    fn expr(&mut self, ty: Ty, depth: u32, safe: bool) -> Expr {
        if depth == 0 || self.below(3) == 0 {
            return match self.below(4) {
                0 => Expr::Lit(self.literal(ty)),
                1 => Expr::Lit(self.small_literal(ty)),
                2 => Expr::X,
                _ => Expr::Y,
            };
        }
        let op = self.op(safe);
        let lhs = self.expr(ty, depth - 1, safe);
        let rhs = if safe && matches!(op, Op::Div | Op::Rem) {
            // A non-zero literal divisor. In the signed family it is not -1,
            // so `MIN / -1` cannot arise from the divisor.
            let mut v = self.literal(ty);
            while v == 0 || (ty == Ty::I8 && v == -1) {
                v = self.literal(ty);
            }
            Expr::Lit(v)
        } else {
            self.expr(ty, depth - 1, safe)
        };
        Expr::Bin(op, Box::new(lhs), Box::new(rhs))
    }
}

/// Makes sure the expression mentions a parameter, so the literal-only case
/// (which the lowering cannot type) never arises.
fn with_var(expr: Expr) -> Expr {
    if expr.has_var() {
        expr
    } else {
        Expr::Bin(Op::Xor, Box::new(Expr::X), Box::new(expr))
    }
}

/// A generated program: `let a: T = e1; assert!(..); a`.
struct Program {
    ty: Ty,
    src: String,
    e1: Expr,
    e2: Expr,
    safe: bool,
}

/// The assertion is `e2 != 7` in the risky family. In the safe family it is
/// `(e2 | 1) != 0`, which always holds.
fn program(rng: &mut Rng, ty: Ty) -> Program {
    let safe = rng.below(2) == 0;
    let e1 = with_var(rng.expr(ty, 3, safe));
    let e2 = with_var(rng.expr(ty, 3, safe));
    let t = ty.name();
    let assertion = if safe {
        format!("({} | 1) != 0", e2.render())
    } else {
        format!("{} != 7", e2.render())
    };
    let src = format!(
        "fn f(x: {t}, y: {t}) -> {t} {{ let a: {t} = {}; assert!({assertion}); a }}",
        e1.render()
    );
    Program {
        ty,
        src,
        e1,
        e2,
        safe,
    }
}

/// Whether running the program on `(x, y)` panics.
fn fails(p: &Program, x: i64, y: i64) -> bool {
    match p.e1.eval(p.ty, x, y) {
        Err(()) => true,
        Ok(_) => match p.e2.eval(p.ty, x, y) {
            Err(()) => true,
            Ok(v) => {
                if p.safe {
                    // The safe family asserts `(v | 1) != 0`, which can never fail.
                    false
                } else {
                    v == 7
                }
            }
        },
    }
}

/// Whether the witness reproduces a panic. A parameter the witness leaves out
/// may take any value, so every completion is tried.
fn witness_reproduces(p: &Program, witness: &[(String, String)]) -> bool {
    let (lo, hi) = p.ty.bounds();
    let fixed = |name: &str| -> Option<i64> {
        witness
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.parse::<i64>().expect("integer witness values"))
    };
    let xs: Vec<i64> = fixed("x").map_or_else(|| (lo..=hi).collect(), |v| vec![v]);
    let ys: Vec<i64> = fixed("y").map_or_else(|| (lo..=hi).collect(), |v| vec![v]);
    xs.iter().any(|&x| ys.iter().any(|&y| fails(p, x, y)))
}

fn lower(src: &str) -> Body {
    let item: syn::ItemFn = syn::parse_str(src).expect("generated source parses");
    lower_fn(&item).expect("generated source lowers")
}

/// How many programs to check per type. Each one runs the oracle on 65,536
/// inputs.
const PROGRAMS: usize = 300;

/// Checks `PROGRAMS` random programs of type `ty` and returns how many were
/// counterexamples and how many were proofs.
fn check_type(ty: Ty, seed: u64) -> (usize, usize) {
    let mut rng = Rng(seed);
    let (lo, hi) = ty.bounds();
    let mut counterexamples = 0;
    let mut proven = 0;
    for _ in 0..PROGRAMS {
        let p = program(&mut rng, ty);
        let body = lower(&p.src);
        let verdict = verify_body(&body, &mut Enumerate { max_bits: 16 }, &Options::default());
        let oracle_fails = (lo..=hi).any(|x| (lo..=hi).any(|y| fails(&p, x, y)));
        match &verdict {
            Verdict::Counterexample { witness, .. } => {
                assert!(
                    oracle_fails,
                    "false alarm (the program never panics): {}\nverdict: {verdict:?}",
                    p.src
                );
                assert!(
                    witness_reproduces(&p, witness),
                    "witness does not reproduce a panic: {}\nverdict: {verdict:?}",
                    p.src
                );
                counterexamples += 1;
            }
            Verdict::Proven => {
                assert!(
                    !oracle_fails,
                    "UNSOUND: proven, but some input panics: {}",
                    p.src
                );
                proven += 1;
            }
            other => panic!(
                "the 16-bit domain should always be decided, got {other:?} for: {}",
                p.src
            ),
        }
    }
    (counterexamples, proven)
}

#[test]
fn unsigned_verdicts_agree_with_exhaustive_concrete_evaluation() {
    let (counterexamples, proven) = check_type(Ty::U8, 0x9E37_79B9_7F4A_7C15);
    eprintln!("soundness u8: {counterexamples} counterexamples, {proven} proofs");
    assert!(counterexamples > 0, "no u8 counterexample was generated");
    assert!(proven > 0, "no u8 proof was generated");
}

#[test]
fn signed_verdicts_agree_with_exhaustive_concrete_evaluation() {
    let (counterexamples, proven) = check_type(Ty::I8, 0xD1B5_4A32_D192_ED03);
    eprintln!("soundness i8: {counterexamples} counterexamples, {proven} proofs");
    assert!(counterexamples > 0, "no i8 counterexample was generated");
    assert!(proven > 0, "no i8 proof was generated");
}
