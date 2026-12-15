//! Checks verdicts against concrete execution (todo.md, Phase 10).
//!
//! A small interpreter runs a lowered CFG on concrete values, with Rust's
//! debug semantics: overflow, division by zero and a failed assertion are
//! failures. Two checks follow:
//!
//! - every counterexample witness, completed to any values the witness leaves
//!   open, must make the interpreter fail;
//! - a function that is proven must not fail on any input, over the whole
//!   domain of its parameters.
//!
//! The interpreter covers integers and `bool`. Functions that use casts,
//! calls, shifts or havoc are skipped. Those constructs have no concrete
//! meaning here.

use tpt_invariant_core::cfg::{
    BinOp, BlockId, Body, Constant, IntTy, LocalId, Operand, Rvalue, Statement, Terminator, Ty,
    UnOp,
};
use tpt_invariant_core::lower::{Contracts, contracted_fns, lower_fn, lower_fn_with};
use tpt_invariant_core::solver::Enumerate;
use tpt_invariant_core::symbolic::{Options, Unsupported};
use tpt_invariant_core::verify::{Verdict, verify_body, verify_unbounded};

/// A concrete value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cv {
    Int(i128),
    Bool(bool),
}

/// How one run ended.
#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    /// The function returned, with no assertion failing.
    Returned,
    /// A check failed, with a description.
    Failed(String),
    /// The run took a path that a `requires` clause excludes.
    Excluded,
}

/// The inclusive range of values of an integer type.
fn range(ty: IntTy) -> (i128, i128) {
    let bits = ty.bits();
    if ty.is_signed() {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    }
}

fn fits(ty: IntTy, value: i128) -> bool {
    let (lo, hi) = range(ty);
    lo <= value && value <= hi
}

/// Wraps `value` into the range of `ty`, as `wrapping_*` does.
fn wrap(ty: IntTy, value: i128) -> i128 {
    let bits = ty.bits();
    let modulus = 1i128 << bits;
    let mut v = value.rem_euclid(modulus);
    if ty.is_signed() && v >= modulus / 2 {
        v -= modulus;
    }
    v
}

struct Machine<'a> {
    body: &'a Body,
    types: Vec<Option<Ty>>,
    env: Vec<Option<Cv>>,
}

/// Why a run could not be decided. The function is then skipped.
type Stuck = Unsupported;

impl Machine<'_> {
    fn operand(&self, op: Operand) -> Result<Cv, Stuck> {
        match op {
            Operand::Const(Constant::Int { value, .. }) => Ok(Cv::Int(
                i128::try_from(value).map_err(|_| Unsupported("a large literal".into()))?,
            )),
            Operand::Const(Constant::Bool(b)) => Ok(Cv::Bool(b)),
            Operand::Local(id) => {
                self.env[id.0].ok_or_else(|| Unsupported("a read of an unassigned local".into()))
            }
        }
    }

    fn dst_int(&self, dst: LocalId) -> Result<IntTy, Stuck> {
        match self.types[dst.0] {
            Some(Ty::Int(ty)) => Ok(ty),
            _ => Err(Unsupported("a non-integer result".into())),
        }
    }

    #[allow(clippy::too_many_lines)] // One arm per builtin; splitting them would scatter the table.
    fn rvalue(&self, dst: LocalId, rvalue: &Rvalue) -> Result<Result<Cv, String>, Stuck> {
        let ok = |v: Cv| Ok(Ok(v));
        let fail = |why: &str| Ok(Err(why.to_owned()));
        match rvalue {
            Rvalue::Use(op) => ok(self.operand(*op)?),
            Rvalue::Binary { op, lhs, rhs } => {
                let (l, r) = (self.operand(*lhs)?, self.operand(*rhs)?);
                match (l, r) {
                    (Cv::Bool(a), Cv::Bool(b)) => match op {
                        BinOp::Eq => ok(Cv::Bool(a == b)),
                        BinOp::Ne => ok(Cv::Bool(a != b)),
                        BinOp::BitAnd => ok(Cv::Bool(a & b)),
                        BinOp::BitOr => ok(Cv::Bool(a | b)),
                        BinOp::BitXor => ok(Cv::Bool(a ^ b)),
                        _ => Err(Unsupported("this operator on bool".into())),
                    },
                    (Cv::Int(a), Cv::Int(b)) => {
                        if op.is_comparison() {
                            return ok(Cv::Bool(match op {
                                BinOp::Eq => a == b,
                                BinOp::Ne => a != b,
                                BinOp::Lt => a < b,
                                BinOp::Le => a <= b,
                                BinOp::Gt => a > b,
                                _ => a >= b,
                            }));
                        }
                        let ty = self.dst_int(dst)?;
                        let value = match op {
                            BinOp::Add => a + b,
                            BinOp::Sub => a - b,
                            BinOp::Mul => a * b,
                            BinOp::Div | BinOp::Rem => {
                                if b == 0 {
                                    return fail("division by zero");
                                }
                                if ty.is_signed() && a == range(ty).0 && b == -1 {
                                    return fail("overflow in MIN / -1");
                                }
                                if *op == BinOp::Div { a / b } else { a % b }
                            }
                            BinOp::BitAnd => a & b,
                            BinOp::BitOr => a | b,
                            BinOp::BitXor => a ^ b,
                            _ => return Err(Unsupported("shifts".into())),
                        };
                        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && !fits(ty, value) {
                            return fail("arithmetic overflow");
                        }
                        ok(Cv::Int(value))
                    }
                    _ => Err(Unsupported("mixed operand types".into())),
                }
            }
            Rvalue::Unary { op, arg } => match (op, self.operand(*arg)?) {
                (UnOp::Not, Cv::Bool(b)) => ok(Cv::Bool(!b)),
                (UnOp::Neg, Cv::Int(a)) => {
                    let ty = self.dst_int(dst)?;
                    let value = -a;
                    if !fits(ty, value) {
                        return fail("arithmetic overflow in negation");
                    }
                    ok(Cv::Int(value))
                }
                (UnOp::Not, Cv::Int(a)) => {
                    let ty = self.dst_int(dst)?;
                    ok(Cv::Int(wrap(ty, !a)))
                }
                _ => Err(Unsupported("this unary operation".into())),
            },
            Rvalue::Method { name, recv, args } => {
                let Cv::Int(a) = self.operand(*recv)? else {
                    return Err(Unsupported("a method on bool".into()));
                };
                let ty = self.dst_int(dst)?;
                match (name.as_str(), args.as_slice()) {
                    ("abs", []) => {
                        let value = a.abs();
                        if !fits(ty, value) {
                            return fail("overflow in abs");
                        }
                        ok(Cv::Int(value))
                    }
                    ("min" | "max", [b]) => {
                        let Cv::Int(b) = self.operand(*b)? else {
                            return Err(Unsupported("min/max on bool".into()));
                        };
                        ok(Cv::Int(if name == "min" { a.min(b) } else { a.max(b) }))
                    }
                    ("wrapping_add" | "wrapping_sub" | "wrapping_mul", [b]) => {
                        let Cv::Int(b) = self.operand(*b)? else {
                            return Err(Unsupported("wrapping on bool".into()));
                        };
                        let value = match name.as_str() {
                            "wrapping_add" => a + b,
                            "wrapping_sub" => a - b,
                            _ => a * b,
                        };
                        ok(Cv::Int(wrap(ty, value)))
                    }
                    _ => Err(Unsupported(format!("the method `{name}`"))),
                }
            }
            Rvalue::Ite { cond, then, els } => {
                let Cv::Bool(c) = self.operand(*cond)? else {
                    return Err(Unsupported("a non-bool condition".into()));
                };
                Ok(Ok(self.operand(if c { *then } else { *els })?))
            }
            Rvalue::Cast { .. } | Rvalue::Call { .. } | Rvalue::Havoc => {
                Err(Unsupported("a construct without a concrete meaning".into()))
            }
        }
    }

    /// Runs the body from its entry, for at most `budget` blocks.
    fn run(&mut self, budget: u32) -> Result<Outcome, Stuck> {
        let body = self.body;
        let mut bb = BlockId(0);
        for _ in 0..budget {
            let block = &body.blocks[bb.0];
            for stmt in &block.stmts {
                match stmt {
                    Statement::Assign { dst, rvalue } => match self.rvalue(*dst, rvalue)? {
                        Ok(value) => self.env[dst.0] = Some(value),
                        Err(why) => return Ok(Outcome::Failed(why)),
                    },
                    Statement::Assert { cond, text } => match self.operand(*cond)? {
                        Cv::Bool(true) => {}
                        Cv::Bool(false) => {
                            return Ok(Outcome::Failed(format!("assertion `{text}` failed")));
                        }
                        Cv::Int(_) => return Err(Unsupported("an integer assertion".into())),
                    },
                }
            }
            bb = match &block.term {
                Terminator::Goto(target) => *target,
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => match self.operand(*cond)? {
                    Cv::Bool(true) => *then_bb,
                    Cv::Bool(false) => *else_bb,
                    Cv::Int(_) => return Err(Unsupported("an integer branch".into())),
                },
                Terminator::Return(_) => return Ok(Outcome::Returned),
                Terminator::Panic => return Ok(Outcome::Failed("panic".into())),
                Terminator::Infeasible => return Ok(Outcome::Excluded),
                Terminator::Unreachable => return Ok(Outcome::Failed("unreachable code".into())),
            };
        }
        Err(Unsupported("the step budget ran out".into()))
    }
}

/// Runs `body` on `args`, which are bound to the parameters in order.
fn run(body: &Body, args: &[Cv]) -> Result<Outcome, Stuck> {
    let types = tpt_invariant_core::symbolic::infer_types(body)?;
    let mut env = vec![None; body.locals.len()];
    for (param, arg) in body.params.iter().zip(args) {
        env[param.0] = Some(*arg);
    }
    let mut machine = Machine { body, types, env };
    machine.run(20_000)
}

/// Every input of `body`, when all of its parameters are `bool` or 8-bit
/// integers and there are at most two of them. `None` otherwise.
fn all_inputs(body: &Body) -> Option<Vec<Vec<Cv>>> {
    if body.params.len() > 2 {
        return None;
    }
    let types = tpt_invariant_core::symbolic::infer_types(body).ok()?;
    let mut domains = Vec::new();
    for param in &body.params {
        let domain = match types[param.0]? {
            Ty::Bool => vec![Cv::Bool(false), Cv::Bool(true)],
            Ty::Int(ty) if ty.bits() <= 8 => {
                let (lo, hi) = range(ty);
                (lo..=hi).map(Cv::Int).collect()
            }
            Ty::Int(_) => return None,
        };
        domains.push(domain);
    }
    let mut inputs: Vec<Vec<Cv>> = vec![Vec::new()];
    for domain in domains {
        let mut next = Vec::with_capacity(inputs.len() * domain.len());
        for prefix in &inputs {
            for value in &domain {
                let mut row = prefix.clone();
                row.push(*value);
                next.push(row);
            }
        }
        inputs = next;
    }
    Some(inputs)
}

/// The parameter values a witness fixes, by name.
fn fixed_values(body: &Body, witness: &[(String, String)]) -> Vec<Option<Cv>> {
    body.params
        .iter()
        .map(|param| {
            let name = &body.local(*param).name;
            let (_, text) = witness.iter().find(|(n, _)| n == name)?;
            match body.local(*param).ty {
                Some(Ty::Bool) => Some(Cv::Bool(text == "true")),
                _ => Some(Cv::Int(text.parse().expect("integer witness"))),
            }
        })
        .collect()
}

/// Parses every function of `source` that carries a contract, lowers it with
/// `contracts`, and returns each with its verdict.
fn verdicts(source: &str, contracts: &Contracts) -> Vec<(syn::ItemFn, Body, Verdict)> {
    let file: syn::File = syn::parse_str(source).expect("example source parses");
    let items: Vec<&syn::ItemFn> = contracted_fns(&file.items);
    items
        .into_iter()
        .map(|item| {
            let body = lower_fn_with(item, contracts).expect("example source lowers");
            let verdict = verify_body(&body, &mut Enumerate { max_bits: 16 }, &Options::default());
            (item.clone(), body, verdict)
        })
        .collect()
}

const KNOWN_BUGS: &str = include_str!("../../tpt-invariant/examples/known_bugs.rs");
const CONTRACTS: &str = include_str!("../../tpt-invariant/examples/contracts.rs");

#[test]
fn every_counterexample_fails_when_it_is_run() {
    let mut reproduced = 0;
    for (item, body, verdict) in verdicts(KNOWN_BUGS, &Contracts::default()) {
        let Verdict::Counterexample { witness, .. } = verdict else {
            continue;
        };
        let fixed = fixed_values(&body, &witness);
        let inputs = all_inputs(&body).unwrap_or_else(|| vec![Vec::new()]);
        let witnessed = inputs.iter().any(|args| {
            let consistent = args
                .iter()
                .zip(&fixed)
                .all(|(candidate, expected)| expected.is_none_or(|value| value == *candidate));
            consistent && matches!(run(&body, args), Ok(Outcome::Failed(_)))
        });
        assert!(
            witnessed,
            "the counterexample for `{}` does not fail when run: {witness:?}",
            item.sig.ident
        );
        reproduced += 1;
    }
    assert!(
        reproduced >= 4,
        "the known-bug corpus should give four counterexamples"
    );
}

#[test]
fn a_proven_function_never_fails_on_any_input() {
    let mut checked = Vec::new();
    let mut skipped = Vec::new();
    // Contracts for the example's own calls. A function whose callee contract
    // is used has a havoc result, which cannot be run, so it is skipped below.
    let file: syn::File = syn::parse_str(CONTRACTS).expect("example source parses");
    let contracts = Contracts::from_items(&contracted_fns(&file.items));
    // Verified as `--prove` does: a quick bounded pass, then the inductive step.
    let opts = Options {
        bound: 10,
        max_paths: 256,
        query_timeout: None,
    };
    for item in contracted_fns(&file.items) {
        let body = lower_fn_with(item, &contracts).expect("example source lowers");
        let verdict = verify_unbounded(
            &body,
            &mut Enumerate { max_bits: 16 },
            &opts,
            Some(std::time::Duration::from_secs(2)),
        );
        if !matches!(verdict, Verdict::Proven) {
            continue;
        }
        let Some(inputs) = all_inputs(&body) else {
            skipped.push(item.sig.ident.to_string());
            continue;
        };
        let mut stuck = false;
        for args in &inputs {
            match run(&body, args) {
                Ok(Outcome::Failed(why)) => panic!(
                    "UNSOUND: `{}` is proven, but {args:?} fails: {why}",
                    item.sig.ident
                ),
                Ok(_) => {}
                Err(_) => {
                    stuck = true;
                    break;
                }
            }
        }
        if stuck {
            skipped.push(item.sig.ident.to_string());
        } else {
            checked.push(item.sig.ident.to_string());
        }
    }
    eprintln!("concrete: checked {checked:?}, skipped {skipped:?}");
    assert!(
        checked.len() >= 4,
        "the proven examples should run exhaustively, checked: {checked:?}"
    );
}

#[test]
fn an_unused_helper_lowers_without_contracts() {
    // `lower_fn` is the public entry for code with no calls; keep it covered.
    let item: syn::ItemFn = syn::parse_str("fn id(x: u8) -> u8 { x }").expect("parses");
    let body = lower_fn(&item).expect("lowers");
    assert!(matches!(run(&body, &[Cv::Int(7)]), Ok(Outcome::Returned)));
}
