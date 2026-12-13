//! Solver abstraction and query translation (todo.md, Phase 7).
//!
//! The pieces are:
//!
//! - [`Solver`], the seam between verification and a backend.
//! - [`Query`] and [`BvExpr`] / [`Formula`], a neutral bit-vector language.
//!   [`vc_query`] translates a [`Vc`] into `path ∧ ¬goal`.
//! - [`Enumerate`], a backend that decides queries by enumeration. It is exact,
//!   and it returns `Unknown` above a bit budget.
//!
//! The intended backend is `tpt-solver`. Its `QF_BV` engine has no multiply,
//! divide, arithmetic shift, mux, sign extension or Boolean structure yet
//! (todo.md, Phases 2–3 of tpt-solver), so it cannot decide these queries
//! today. The translation is written against the neutral language so that the
//! backend can be added without changing it.

use std::collections::BTreeMap;
use std::time::Duration;

use crate::cfg::{BinOp, IntTy, Ty, UnOp};
use crate::symbolic::{Term, Unsupported, Val, Vc};

/// Why a query gave no answer. It is never reported as `Sat` or `Unsat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnknownReason {
    /// The wall-clock limit passed.
    Timeout,
    /// The backend ran out of its resource budget.
    ResourceLimit,
    /// The query uses something the backend cannot encode.
    Unsupported(String),
}

/// The answer to a satisfiability query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome<M> {
    /// Satisfiable, with a model.
    Sat(M),
    /// Unsatisfiable.
    Unsat,
    /// No answer. Callers must treat this as neither proof nor counterexample.
    Unknown(UnknownReason),
}

/// A satisfiability backend.
pub trait Solver {
    /// The query type.
    type Query;
    /// The model returned for `Sat`.
    type Model;

    /// Checks `query`, giving up after `timeout` when one is set.
    fn check(&mut self, query: &Self::Query, timeout: Option<Duration>) -> Outcome<Self::Model>;
}

/// A binary bit-vector operation. Operands and result share one width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvOp {
    /// Bitwise and.
    And,
    /// Bitwise or.
    Or,
    /// Bitwise exclusive or.
    Xor,
    /// Addition modulo `2^width`.
    Add,
    /// Subtraction modulo `2^width`.
    Sub,
    /// Multiplication modulo `2^width`.
    Mul,
}

/// A bit-vector term of fixed width.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BvExpr {
    /// A variable. Its id is the local's index in the body.
    Var {
        /// The variable id.
        id: u32,
        /// Width in bits.
        width: u8,
    },
    /// A constant, masked to its width.
    Const {
        /// Width in bits.
        width: u8,
        /// The value.
        value: u128,
    },
    /// Bitwise negation.
    Not(Box<BvExpr>),
    /// Two's-complement negation.
    Neg(Box<BvExpr>),
    /// A binary operation.
    Bin {
        /// The operation.
        op: BvOp,
        /// Left operand.
        lhs: Box<BvExpr>,
        /// Right operand.
        rhs: Box<BvExpr>,
    },
    /// Logical left shift by a constant. Shifting by at least the width gives 0.
    Shl {
        /// The shifted value.
        arg: Box<BvExpr>,
        /// The amount.
        amount: u8,
    },
    /// Logical right shift by a constant.
    Lshr {
        /// The shifted value.
        arg: Box<BvExpr>,
        /// The amount.
        amount: u8,
    },
    /// The bits `lo..=hi` of `arg`, moved to the bottom.
    Extract {
        /// The operand.
        arg: Box<BvExpr>,
        /// The highest bit.
        hi: u8,
        /// The lowest bit.
        lo: u8,
    },
    /// Zero or sign extension to `width`.
    Extend {
        /// The operand.
        arg: Box<BvExpr>,
        /// The target width.
        width: u8,
        /// Whether the operand is sign-extended.
        signed: bool,
    },
    /// Quotient or remainder, truncating toward zero as Rust does. A zero
    /// divisor is outside the operation, and its VC is what fails. Evaluation
    /// returns zero there.
    Div {
        /// The dividend.
        num: Box<BvExpr>,
        /// The divisor.
        den: Box<BvExpr>,
        /// Whether the operands are signed.
        signed: bool,
        /// Whether the result is the remainder.
        remainder: bool,
    },
    /// `if cond then then else els`.
    Ite {
        /// The condition.
        cond: Box<Formula>,
        /// The value when the condition holds.
        then: Box<BvExpr>,
        /// The value otherwise.
        els: Box<BvExpr>,
    },
}

impl BvExpr {
    /// The width of the term.
    #[must_use]
    pub fn width(&self) -> u8 {
        match self {
            Self::Var { width, .. } | Self::Const { width, .. } | Self::Extend { width, .. } => {
                *width
            }
            Self::Not(arg) | Self::Neg(arg) | Self::Shl { arg, .. } | Self::Lshr { arg, .. } => {
                arg.width()
            }
            Self::Bin { lhs, .. } => lhs.width(),
            Self::Div { num, .. } => num.width(),
            Self::Extract { hi, lo, .. } => hi - lo + 1,
            Self::Ite { then, .. } => then.width(),
        }
    }
}

/// A Boolean formula over bit-vector terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Formula {
    /// A constant.
    Const(bool),
    /// Equality of two terms of one width.
    Eq(BvExpr, BvExpr),
    /// Unsigned less-than.
    Ult(BvExpr, BvExpr),
    /// Negation.
    Not(Box<Formula>),
    /// Conjunction.
    And(Vec<Formula>),
    /// Disjunction.
    Or(Vec<Formula>),
}

/// A satisfiability query: a formula over the variables it mentions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    /// The formula to satisfy.
    pub formula: Formula,
}

impl Query {
    /// The variables of the query, with their widths.
    #[must_use]
    pub fn vars(&self) -> BTreeMap<u32, u8> {
        let mut vars = BTreeMap::new();
        collect_formula_vars(&self.formula, &mut vars);
        vars
    }
}

/// A value for each variable of a query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assignment(pub BTreeMap<u32, u128>);

fn collect_expr_vars(expr: &BvExpr, vars: &mut BTreeMap<u32, u8>) {
    match expr {
        BvExpr::Var { id, width } => {
            vars.insert(*id, *width);
        }
        BvExpr::Const { .. } => {}
        BvExpr::Not(arg)
        | BvExpr::Neg(arg)
        | BvExpr::Shl { arg, .. }
        | BvExpr::Lshr { arg, .. }
        | BvExpr::Extract { arg, .. }
        | BvExpr::Extend { arg, .. } => collect_expr_vars(arg, vars),
        BvExpr::Bin { lhs, rhs, .. } => {
            collect_expr_vars(lhs, vars);
            collect_expr_vars(rhs, vars);
        }
        BvExpr::Div { num, den, .. } => {
            collect_expr_vars(num, vars);
            collect_expr_vars(den, vars);
        }
        BvExpr::Ite { cond, then, els } => {
            collect_formula_vars(cond, vars);
            collect_expr_vars(then, vars);
            collect_expr_vars(els, vars);
        }
    }
}

fn collect_formula_vars(formula: &Formula, vars: &mut BTreeMap<u32, u8>) {
    match formula {
        Formula::Const(_) => {}
        Formula::Eq(a, b) | Formula::Ult(a, b) => {
            collect_expr_vars(a, vars);
            collect_expr_vars(b, vars);
        }
        Formula::Not(arg) => collect_formula_vars(arg, vars),
        Formula::And(parts) | Formula::Or(parts) => {
            for part in parts {
                collect_formula_vars(part, vars);
            }
        }
    }
}

/// The bits `0..width` set.
#[must_use]
pub fn mask(width: u8) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

/// Evaluates a term under `env`. Variables missing from `env` read as 0.
#[must_use]
#[allow(clippy::many_single_char_names)]
pub fn eval_expr(expr: &BvExpr, env: &BTreeMap<u32, u128>) -> u128 {
    let width = expr.width();
    let m = mask(width);
    match expr {
        BvExpr::Var { id, .. } => env.get(id).copied().unwrap_or(0) & m,
        BvExpr::Const { value, .. } => value & m,
        BvExpr::Not(arg) => !eval_expr(arg, env) & m,
        BvExpr::Neg(arg) => eval_expr(arg, env).wrapping_neg() & m,
        BvExpr::Bin { op, lhs, rhs } => {
            let a = eval_expr(lhs, env);
            let b = eval_expr(rhs, env);
            match op {
                BvOp::And => a & b,
                BvOp::Or => a | b,
                BvOp::Xor => a ^ b,
                BvOp::Add => a.wrapping_add(b) & m,
                BvOp::Sub => a.wrapping_sub(b) & m,
                BvOp::Mul => a.wrapping_mul(b) & m,
            }
        }
        BvExpr::Shl { arg, amount } => {
            if *amount >= width {
                0
            } else {
                (eval_expr(arg, env) << amount) & m
            }
        }
        BvExpr::Lshr { arg, amount } => {
            if *amount >= width {
                0
            } else {
                eval_expr(arg, env) >> amount
            }
        }
        BvExpr::Extract { arg, hi, lo } => (eval_expr(arg, env) >> lo) & mask(hi - lo + 1),
        BvExpr::Extend {
            arg,
            width: to,
            signed,
        } => {
            let from = arg.width();
            let value = eval_expr(arg, env);
            let sign_set = from > 0 && (value >> (from - 1)) & 1 == 1;
            let fill = if *signed && sign_set {
                mask(*to) & !mask(from)
            } else {
                0
            };
            (value | fill) & mask(*to)
        }
        BvExpr::Div {
            num,
            den,
            signed,
            remainder,
        } => {
            let dividend = eval_expr(num, env);
            let divisor = eval_expr(den, env);
            if divisor == 0 {
                0
            } else if *signed {
                let x = to_signed(dividend, width);
                let y = to_signed(divisor, width);
                let v = if *remainder {
                    x.wrapping_rem(y)
                } else {
                    x.wrapping_div(y)
                };
                from_signed(v) & m
            } else if *remainder {
                dividend % divisor
            } else {
                dividend / divisor
            }
        }
        BvExpr::Ite { cond, then, els } => {
            if eval_formula(cond, env) {
                eval_expr(then, env)
            } else {
                eval_expr(els, env)
            }
        }
    }
}

/// Reads a `width`-bit pattern as a signed value.
fn to_signed(a: u128, width: u8) -> i128 {
    let v = i128::try_from(a).unwrap_or(0);
    if (a >> (width - 1)) & 1 == 1 {
        v - (1i128 << width)
    } else {
        v
    }
}

/// The two's-complement bit pattern of a signed value.
fn from_signed(v: i128) -> u128 {
    u128::from_le_bytes(v.to_le_bytes())
}

/// Evaluates a formula under `env`.
#[must_use]
pub fn eval_formula(formula: &Formula, env: &BTreeMap<u32, u128>) -> bool {
    match formula {
        Formula::Const(b) => *b,
        Formula::Eq(a, b) => eval_expr(a, env) == eval_expr(b, env),
        Formula::Ult(a, b) => eval_expr(a, env) < eval_expr(b, env),
        Formula::Not(arg) => !eval_formula(arg, env),
        Formula::And(parts) => parts.iter().all(|part| eval_formula(part, env)),
        Formula::Or(parts) => parts.iter().any(|part| eval_formula(part, env)),
    }
}

/// Translates symbolic terms into bit-vector formulas. `types` gives the type
/// of each local, as [`crate::symbolic::infer_types`] does.
pub struct Translator<'a> {
    types: &'a [Option<Ty>],
}

fn msb(width: u8) -> u128 {
    1u128 << (width - 1)
}

fn sign_bit(expr: BvExpr) -> BvExpr {
    let width = expr.width();
    BvExpr::Extract {
        arg: Box::new(expr),
        hi: width - 1,
        lo: width - 1,
    }
}

fn unsupported<T>(what: impl std::fmt::Display) -> Result<T, Unsupported> {
    Err(Unsupported(format!(
        "the solver translation does not support {what} yet"
    )))
}

impl<'a> Translator<'a> {
    /// A translator for a body with the given local types.
    #[must_use]
    pub fn new(types: &'a [Option<Ty>]) -> Self {
        Self { types }
    }

    /// The type of a term, when it is determined by the term itself or by
    /// its locals. Literals have no type of their own.
    fn sort_of(&self, term: &Term) -> Option<Ty> {
        match term {
            Term::Lit(Val::Bool(_)) | Term::And(..) | Term::Overflow(..) => Some(Ty::Bool),
            Term::Lit(Val::Int(_)) => None,
            Term::Var(id) => self.types[id.0],
            Term::Bin(op, l, r) => {
                if op.is_comparison() {
                    Some(Ty::Bool)
                } else if matches!(op, BinOp::Shl | BinOp::Shr) {
                    self.sort_of(l)
                } else {
                    self.sort_of(l).or_else(|| self.sort_of(r))
                }
            }
            Term::Un(_, arg) => self.sort_of(arg),
            Term::Ite(_, a, b) => self.sort_of(a).or_else(|| self.sort_of(b)),
            Term::Wrap(ty, _) => Some(Ty::Int(*ty)),
        }
    }

    /// Translates an integer term. `want` is the width a literal takes when
    /// the term has no type of its own. Returns the expression and its type.
    fn int(&self, term: &Term, want: Option<IntTy>) -> Result<(BvExpr, IntTy), Unsupported> {
        if let Term::Wrap(to, inner) = term {
            let (expr, from) = self.int(inner, Some(*to))?;
            return Ok((resize(expr, from, *to), *to));
        }
        let ty = match self.sort_of(term) {
            Some(Ty::Int(ty)) => ty,
            Some(Ty::Bool) => return unsupported("a boolean term used as an integer"),
            None => want.ok_or_else(|| {
                Unsupported("the width of a literal with no typed context".into())
            })?,
        };
        let width = bits_u8(ty);
        let expr = match term {
            Term::Lit(Val::Int(value)) => {
                let modulus = 1i128 << width;
                let reduced = u128::try_from(value.rem_euclid(modulus))
                    .map_err(|_| Unsupported("a literal that does not reduce".into()))?;
                BvExpr::Const {
                    width,
                    value: reduced,
                }
            }
            Term::Var(id) => BvExpr::Var {
                id: u32::try_from(id.0).map_err(|_| Unsupported("too many locals".into()))?,
                width,
            },
            Term::Bin(op, l, r) => self.int_bin(*op, ty, l, r)?,
            Term::Un(UnOp::Neg, arg) => BvExpr::Neg(Box::new(self.int(arg, Some(ty))?.0)),
            Term::Un(UnOp::Not, arg) => BvExpr::Not(Box::new(self.int(arg, Some(ty))?.0)),
            Term::Ite(cond, a, b) => BvExpr::Ite {
                cond: Box::new(self.formula(cond)?),
                then: Box::new(self.int(a, Some(ty))?.0),
                els: Box::new(self.int(b, Some(ty))?.0),
            },
            Term::Lit(Val::Bool(_)) | Term::And(..) | Term::Overflow(..) => {
                return unsupported("a boolean term used as an integer");
            }
            Term::Wrap(..) => unreachable!("wraps are handled above"),
        };
        Ok((expr, ty))
    }

    fn int_bin(&self, op: BinOp, ty: IntTy, l: &Term, r: &Term) -> Result<BvExpr, Unsupported> {
        let width = bits_u8(ty);
        let bv = |bin: BvOp, this: &Self| -> Result<BvExpr, Unsupported> {
            Ok(BvExpr::Bin {
                op: bin,
                lhs: Box::new(this.int(l, Some(ty))?.0),
                rhs: Box::new(this.int(r, Some(ty))?.0),
            })
        };
        match op {
            BinOp::Add => bv(BvOp::Add, self),
            BinOp::Sub => bv(BvOp::Sub, self),
            BinOp::BitAnd => bv(BvOp::And, self),
            BinOp::BitOr => bv(BvOp::Or, self),
            BinOp::BitXor => bv(BvOp::Xor, self),
            BinOp::Shl | BinOp::Shr => {
                let Term::Lit(Val::Int(amount)) = r else {
                    return unsupported("a shift by a non-constant amount");
                };
                let value = self.int(l, Some(ty))?.0;
                let amount = u8::try_from(*amount).unwrap_or(u8::MAX).min(width);
                if op == BinOp::Shl {
                    return Ok(BvExpr::Shl {
                        arg: Box::new(value),
                        amount,
                    });
                }
                if ty.is_signed() {
                    // Arithmetic shift right: a negative value shifts its complement
                    // logically and complements the result, which fills with ones.
                    let sign = BvExpr::Extract {
                        arg: Box::new(value.clone()),
                        hi: width - 1,
                        lo: width - 1,
                    };
                    let negative = Formula::Eq(sign, BvExpr::Const { width: 1, value: 1 });
                    let complement = BvExpr::Not(Box::new(value.clone()));
                    return Ok(BvExpr::Ite {
                        cond: Box::new(negative),
                        then: Box::new(BvExpr::Not(Box::new(BvExpr::Lshr {
                            arg: Box::new(complement),
                            amount,
                        }))),
                        els: Box::new(BvExpr::Lshr {
                            arg: Box::new(value),
                            amount,
                        }),
                    });
                }
                Ok(BvExpr::Lshr {
                    arg: Box::new(value),
                    amount,
                })
            }
            BinOp::Mul => {
                let a = self.int(l, Some(ty))?.0;
                let b = self.int(r, Some(ty))?.0;
                Ok(BvExpr::Bin {
                    op: BvOp::Mul,
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                })
            }
            BinOp::Div | BinOp::Rem => {
                let a = self.int(l, Some(ty))?.0;
                let b = self.int(r, Some(ty))?.0;
                Ok(BvExpr::Div {
                    num: Box::new(a),
                    den: Box::new(b),
                    signed: ty.is_signed(),
                    remainder: op == BinOp::Rem,
                })
            }
            _ => unsupported(format!("the operator `{}` on integers", op.symbol())),
        }
    }

    /// Translates a Boolean term.
    fn formula(&self, term: &Term) -> Result<Formula, Unsupported> {
        Ok(match term {
            Term::Lit(Val::Bool(b)) => Formula::Const(*b),
            Term::Lit(Val::Int(_)) => return unsupported("an integer used as a condition"),
            Term::Var(id) => {
                if self.types[id.0] != Some(Ty::Bool) {
                    return unsupported("an integer used as a condition");
                }
                let id = u32::try_from(id.0).map_err(|_| Unsupported("too many locals".into()))?;
                Formula::Eq(
                    BvExpr::Var { id, width: 1 },
                    BvExpr::Const { width: 1, value: 1 },
                )
            }
            Term::Un(UnOp::Not, arg) => Formula::Not(Box::new(self.formula(arg)?)),
            Term::And(a, b) => Formula::And(vec![self.formula(a)?, self.formula(b)?]),
            Term::Ite(cond, a, b) => {
                let c = self.formula(cond)?;
                Formula::Or(vec![
                    Formula::And(vec![c.clone(), self.formula(a)?]),
                    Formula::And(vec![Formula::Not(Box::new(c)), self.formula(b)?]),
                ])
            }
            Term::Overflow(op, ty, l, r) => self.overflow(*op, *ty, l, r)?,
            Term::Bin(op, l, r) if op.is_comparison() => self.compare(*op, l, r)?,
            Term::Bin(op, l, r) if self.sort_of(l) == Some(Ty::Bool) => {
                let a = self.formula(l)?;
                let b = self.formula(r)?;
                match op {
                    BinOp::BitAnd => Formula::And(vec![a, b]),
                    BinOp::BitOr => Formula::Or(vec![a, b]),
                    BinOp::BitXor => Formula::Not(Box::new(iff(a, b))),
                    _ => return unsupported("this operator on booleans"),
                }
            }
            _ => return unsupported("an integer term used as a condition"),
        })
    }

    fn compare(&self, op: BinOp, l: &Term, r: &Term) -> Result<Formula, Unsupported> {
        match self.sort_of(l).or_else(|| self.sort_of(r)) {
            Some(Ty::Bool) => {
                let eq = iff(self.formula(l)?, self.formula(r)?);
                match op {
                    BinOp::Eq => Ok(eq),
                    BinOp::Ne => Ok(Formula::Not(Box::new(eq))),
                    _ => unsupported("an ordering on booleans"),
                }
            }
            Some(Ty::Int(ty)) => {
                let (a, _) = self.int(l, Some(ty))?;
                let (b, _) = self.int(r, Some(ty))?;
                let flip = |e: BvExpr| {
                    if ty.is_signed() {
                        BvExpr::Bin {
                            op: BvOp::Xor,
                            lhs: Box::new(e),
                            rhs: Box::new(BvExpr::Const {
                                width: bits_u8(ty),
                                value: msb(bits_u8(ty)),
                            }),
                        }
                    } else {
                        e
                    }
                };
                Ok(match op {
                    BinOp::Eq => Formula::Eq(a, b),
                    BinOp::Ne => Formula::Not(Box::new(Formula::Eq(a, b))),
                    BinOp::Lt => Formula::Ult(flip(a), flip(b)),
                    BinOp::Gt => Formula::Ult(flip(b), flip(a)),
                    BinOp::Le => Formula::Not(Box::new(Formula::Ult(flip(b), flip(a)))),
                    BinOp::Ge => Formula::Not(Box::new(Formula::Ult(flip(a), flip(b)))),
                    _ => return unsupported("this comparison"),
                })
            }
            None => unsupported("a comparison of two literals"),
        }
    }

    /// The exact overflow predicate of `l op r` at `ty`, over the operands.
    fn overflow(&self, op: BinOp, ty: IntTy, l: &Term, r: &Term) -> Result<Formula, Unsupported> {
        let (a, _) = self.int(l, Some(ty))?;
        let (b, _) = self.int(r, Some(ty))?;
        if op == BinOp::Mul {
            return Ok(mul_overflow(a, b, ty));
        }
        let (bin, signed) = match op {
            BinOp::Add => (BvOp::Add, ty.is_signed()),
            BinOp::Sub => (BvOp::Sub, ty.is_signed()),
            _ => return unsupported("this overflow check"),
        };
        let sum = BvExpr::Bin {
            op: bin,
            lhs: Box::new(a.clone()),
            rhs: Box::new(b.clone()),
        };
        Ok(match (op, signed) {
            // Unsigned addition wraps when the sum is below an operand.
            (BinOp::Add, false) => Formula::Ult(sum, a),
            // Unsigned subtraction wraps when the minuend is below the subtrahend.
            (_, false) => Formula::Ult(a, b),
            // Signed addition overflows when both operands share a sign and the
            // sum's sign differs.
            (BinOp::Add, true) => Formula::And(vec![
                Formula::Eq(sign_bit(a.clone()), sign_bit(b.clone())),
                Formula::Not(Box::new(Formula::Eq(sign_bit(sum), sign_bit(a)))),
            ]),
            // Signed subtraction overflows when the operands differ in sign and
            // the difference's sign differs from the minuend's.
            (_, true) => Formula::And(vec![
                Formula::Not(Box::new(Formula::Eq(sign_bit(a.clone()), sign_bit(b)))),
                Formula::Not(Box::new(Formula::Eq(sign_bit(sum), sign_bit(a)))),
            ]),
        })
    }
}

/// Whether `a * b` leaves the range of `ty`. The product of two `w`-bit values
/// is exact in `2w` bits, and the result fits exactly when the high bits of that
/// product carry no information. Unsigned: the high `w` bits are zero. Signed:
/// bits `w-1..2w` are all equal, which makes the product a `w`-bit signed value.
fn mul_overflow(a: BvExpr, b: BvExpr, ty: IntTy) -> Formula {
    let w = bits_u8(ty);
    let wide = 2 * w;
    let (ea, eb) = (
        BvExpr::Extend {
            arg: Box::new(a),
            width: wide,
            signed: ty.is_signed(),
        },
        BvExpr::Extend {
            arg: Box::new(b),
            width: wide,
            signed: ty.is_signed(),
        },
    );
    let product = BvExpr::Bin {
        op: BvOp::Mul,
        lhs: Box::new(ea),
        rhs: Box::new(eb),
    };
    if ty.is_signed() {
        let high = BvExpr::Extract {
            arg: Box::new(product),
            hi: wide - 1,
            lo: w - 1,
        };
        let zeros = BvExpr::Const {
            width: w + 1,
            value: 0,
        };
        let ones = BvExpr::Const {
            width: w + 1,
            value: mask(w + 1),
        };
        Formula::Not(Box::new(Formula::Or(vec![
            Formula::Eq(high.clone(), zeros),
            Formula::Eq(high, ones),
        ])))
    } else {
        let high = BvExpr::Extract {
            arg: Box::new(product),
            hi: wide - 1,
            lo: w,
        };
        let zeros = BvExpr::Const { width: w, value: 0 };
        Formula::Not(Box::new(Formula::Eq(high, zeros)))
    }
}

fn iff(a: Formula, b: Formula) -> Formula {
    Formula::Or(vec![
        Formula::And(vec![a.clone(), b.clone()]),
        Formula::And(vec![Formula::Not(Box::new(a)), Formula::Not(Box::new(b))]),
    ])
}

fn bits_u8(ty: IntTy) -> u8 {
    u8::try_from(ty.bits()).expect("integer widths are at most 128 bits")
}

/// Converts an integer between widths. Narrowing keeps the low bits, which
/// is the reduction modulo `2^width`. Widening extends by the source's
/// signedness.
fn resize(expr: BvExpr, from: IntTy, to: IntTy) -> BvExpr {
    let (from_bits, to_bits) = (bits_u8(from), bits_u8(to));
    match from_bits.cmp(&to_bits) {
        std::cmp::Ordering::Equal => expr,
        std::cmp::Ordering::Greater => BvExpr::Extract {
            arg: Box::new(expr),
            hi: to_bits - 1,
            lo: 0,
        },
        std::cmp::Ordering::Less => BvExpr::Extend {
            arg: Box::new(expr),
            width: to_bits,
            signed: from.is_signed(),
        },
    }
}

/// The query for one VC: `path ∧ ¬goal`. A model is a counterexample.
///
/// # Errors
///
/// Returns [`Unsupported`] when a term is outside the translation.
pub fn vc_query(types: &[Option<Ty>], vc: &Vc) -> Result<Query, Unsupported> {
    let translator = Translator::new(types);
    let mut parts = Vec::with_capacity(vc.path.len() + 1);
    for cond in &vc.path {
        parts.push(translator.formula(cond)?);
    }
    parts.push(Formula::Not(Box::new(translator.formula(&vc.goal)?)));
    Ok(Query {
        formula: Formula::And(parts),
    })
}

/// A backend that decides a query by trying every assignment to its
/// variables. It is exact, and it gives up with [`UnknownReason::ResourceLimit`]
/// when the variables have more than `max_bits` bits in total.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Enumerate {
    /// The largest total variable width it will enumerate.
    pub max_bits: u32,
}

impl Solver for Enumerate {
    type Query = Query;
    type Model = Assignment;

    fn check(&mut self, query: &Query, timeout: Option<Duration>) -> Outcome<Assignment> {
        let vars: Vec<(u32, u8)> = query.vars().into_iter().collect();
        let total: u32 = vars.iter().map(|(_, width)| u32::from(*width)).sum();
        if total > self.max_bits {
            return Outcome::Unknown(UnknownReason::ResourceLimit);
        }
        let started = std::time::Instant::now();
        for code in 0u128..(1u128 << total) {
            // The clock is read once per 1024 assignments, so the check costs
            // little next to evaluating the formula.
            if let Some(limit) = timeout
                && code % 1024 == 0
                && started.elapsed() >= limit
            {
                return Outcome::Unknown(UnknownReason::Timeout);
            }
            let mut env = BTreeMap::new();
            let mut shift = 0u32;
            for (id, width) in &vars {
                env.insert(*id, (code >> shift) & mask(*width));
                shift += u32::from(*width);
            }
            if eval_formula(&query.formula, &env) {
                return Outcome::Sat(Assignment(env));
            }
        }
        Outcome::Unsat
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::{Options, generate_vcs, infer_types};

    /// Returns its scripted answers in order, and `Unknown` once they run out.
    struct Scripted(Vec<Outcome<u32>>);

    impl Solver for Scripted {
        type Query = ();
        type Model = u32;

        fn check(&mut self, _query: &(), _timeout: Option<Duration>) -> Outcome<u32> {
            if self.0.is_empty() {
                Outcome::Unknown(UnknownReason::ResourceLimit)
            } else {
                self.0.remove(0)
            }
        }
    }

    #[test]
    fn mock_backend_returns_scripted_answers_in_order() {
        let mut solver = Scripted(vec![Outcome::Sat(7), Outcome::Unsat]);
        assert_eq!(solver.check(&(), None), Outcome::Sat(7));
        assert_eq!(solver.check(&(), None), Outcome::Unsat);
        assert_eq!(
            solver.check(&(), None),
            Outcome::Unknown(UnknownReason::ResourceLimit)
        );
    }

    #[test]
    fn unknown_is_distinct_from_sat_and_unsat() {
        let timeout: Outcome<u32> = Outcome::Unknown(UnknownReason::Timeout);
        assert_ne!(timeout, Outcome::Unsat);
        assert_ne!(timeout, Outcome::Sat(0));
    }

    fn lower_src(src: &str) -> crate::cfg::Body {
        let item: syn::ItemFn = syn::parse_str(src).expect("test source parses");
        crate::lower::lower_fn(&item).expect("test source lowers")
    }

    fn ints(lo: i128, hi: i128) -> Vec<Val> {
        (lo..=hi).map(Val::Int).collect()
    }

    fn cartesian(domains: &[Vec<Val>]) -> Vec<Vec<Val>> {
        domains.iter().fold(vec![Vec::new()], |acc, domain| {
            acc.iter()
                .flat_map(|prefix| {
                    domain.iter().map(move |v| {
                        let mut next = prefix.clone();
                        next.push(*v);
                        next
                    })
                })
                .collect()
        })
    }

    /// The assignment of the parameters, as variables of a query.
    fn env_of(body: &crate::cfg::Body, args: &[Val]) -> (BTreeMap<u32, u128>, Vec<Option<bool>>) {
        let mut env = BTreeMap::new();
        for (param, arg) in body.params.iter().zip(args) {
            let value = match arg {
                Val::Int(x) => {
                    let width = match body.local(*param).ty {
                        Some(Ty::Int(t)) => bits_u8(t),
                        _ => 1,
                    };
                    let modulus = 1i128 << width;
                    u128::try_from(x.rem_euclid(modulus)).expect("reduced")
                }
                Val::Bool(b) => u128::from(*b),
            };
            env.insert(u32::try_from(param.0).expect("small"), value);
        }
        (env, Vec::new())
    }

    /// The translated query agrees with the concrete VC semantics on every
    /// input of the domains.
    fn assert_translation_agrees(src: &str, domains: &[Vec<Val>]) {
        let body = lower_src(src);
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        for vc in &set.vcs {
            let query = vc_query(&types, vc).unwrap_or_else(|e| panic!("{src}: {e}"));
            for args in cartesian(domains) {
                let (env, _) = env_of(&body, &args);
                let concrete_env = |id: crate::cfg::LocalId| {
                    body.params.iter().position(|p| *p == id).map(|i| args[i])
                };
                let concrete = vc.fails_under(&concrete_env);
                let translated = eval_formula(&query.formula, &env);
                assert_eq!(
                    translated, concrete,
                    "{src}: {} disagrees at {args:?}",
                    vc.kind
                );
            }
        }
    }

    #[test]
    fn translation_agrees_on_unsigned_addition_and_subtraction() {
        assert_translation_agrees("fn a(x: u8) -> u8 { x + 1 }", &[ints(0, 255)]);
        assert_translation_agrees(
            "fn s(x: u8, y: u8) -> u8 { x - y }",
            &[ints(0, 255), ints(0, 255)],
        );
    }

    #[test]
    fn translation_agrees_on_signed_arithmetic() {
        assert_translation_agrees(
            "fn s(x: i8, y: i8) -> i8 { x + y }",
            &[ints(-128, 127), ints(-128, 127)],
        );
        assert_translation_agrees(
            "fn s(x: i8, y: i8) -> i8 { x - y }",
            &[ints(-128, 127), ints(-128, 127)],
        );
        assert_translation_agrees("fn n(x: i8) -> i8 { -x }", &[ints(-128, 127)]);
    }

    #[test]
    fn translation_agrees_on_division_and_shifts() {
        assert_translation_agrees(
            "fn q(a: i8, b: i8) -> i8 { a / b }",
            &[ints(-128, 127), ints(-128, 127)],
        );
        assert_translation_agrees("fn sh(a: u8) -> u8 { a << 3 }", &[ints(0, 255)]);
    }

    #[test]
    fn translation_agrees_on_comparisons_and_branches() {
        assert_translation_agrees(
            "fn g(x: i8) -> i8 { if x > 0 { assert!(x != 3); x } else { -x } }",
            &[ints(-128, 127)],
        );
        assert_translation_agrees(
            "fn m(x: i8, y: i8) -> i8 { x.min(y).max(-5).abs() }",
            &[ints(-128, 127), ints(-128, 127)],
        );
    }

    #[test]
    fn translation_agrees_on_casts() {
        assert_translation_agrees("fn c(x: i8) -> u16 { x as u16 }", &[ints(-128, 127)]);
        assert_translation_agrees("fn c(x: u16) -> i8 { x as i8 }", &[ints(0, 65535)]);
    }

    #[test]
    fn translation_agrees_on_multiplication() {
        assert_translation_agrees(
            "fn m(x: u8, y: u8) -> u8 { x * y }",
            &[ints(0, 255), ints(0, 255)],
        );
        assert_translation_agrees(
            "fn m(x: i8, y: i8) -> i8 { x * y }",
            &[ints(-128, 127), ints(-128, 127)],
        );
    }

    fn check_program(src: &str, opts: &Options) -> Outcome<Assignment> {
        let body = lower_src(src);
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, opts).expect("supported");
        let mut solver = Enumerate { max_bits: 16 };
        for vc in &set.vcs {
            let query = vc_query(&types, vc).expect("translates");
            if let Outcome::Sat(model) = solver.check(&query, None) {
                return Outcome::Sat(model);
            }
        }
        Outcome::Unsat
    }

    #[test]
    fn translation_agrees_on_quotients_and_remainders() {
        // The asserts depend on the values of the quotient and the remainder, so
        // a wrong value shows up as a disagreement.
        assert_translation_agrees(
            "fn q(a: u8, b: u8) -> u8 { let q = a / b; assert!(q <= a); q }",
            &[ints(0, 255), ints(0, 255)],
        );
        // The divisor avoids zero: the quotient is only defined for a non-zero
        // divisor, and the division-by-zero VC is what covers the rest.
        let nonzero: Vec<Val> = ints(-128, -1).into_iter().chain(ints(1, 127)).collect();
        assert_translation_agrees(
            "fn r(a: i8, b: i8) -> i8 { let q = a / b; let r = a % b; assert!(q.wrapping_mul(b).wrapping_add(r) == a); r }",
            &[ints(-128, 127), nonzero],
        );
    }

    #[test]
    fn translation_agrees_on_arithmetic_shift_right() {
        assert_translation_agrees(
            "fn s(a: i8) -> i8 { let b = a >> 2; assert!(b * 4 <= a); b }",
            &[ints(-128, 127)],
        );
        assert_translation_agrees(
            "fn s(a: i8) -> i8 { let b = a >> 7; assert!(b == -1 || b == 0); b }",
            &[ints(-128, 127)],
        );
    }

    #[test]
    fn enumeration_finds_the_overflow_at_max() {
        assert!(matches!(
            check_program("fn a(x: u8) -> u8 { x + 1 }", &Options::default()),
            Outcome::Sat(Assignment(m)) if m.get(&0) == Some(&255)
        ));
    }

    #[test]
    fn enumeration_proves_a_safe_function() {
        assert_eq!(
            check_program("fn h(x: u8) -> u8 { x / 2 }", &Options::default()),
            Outcome::Unsat
        );
    }

    #[test]
    fn enumeration_gives_up_at_the_timeout() {
        let body = lower_src("fn h(x: u8) -> u8 { let y = x / 2; assert!(y <= x); y }");
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        assert!(!set.vcs.is_empty(), "the assert gives a VC");
        let query = vc_query(&types, &set.vcs[0]).expect("translates");
        let mut solver = Enumerate { max_bits: 16 };
        // Without a timeout the search runs to its answer.
        assert_eq!(solver.check(&query, None), Outcome::Unsat);
        // A zero timeout has already passed at the first clock check.
        assert_eq!(
            solver.check(&query, Some(Duration::ZERO)),
            Outcome::Unknown(UnknownReason::Timeout)
        );
        // A generous timeout does not change the answer.
        assert_eq!(
            solver.check(&query, Some(Duration::from_secs(3600))),
            Outcome::Unsat
        );
    }

    #[test]
    fn enumeration_gives_up_above_the_bit_budget() {
        let body = lower_src("fn a(x: u64) -> u64 { x + 1 }");
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, &Options::default()).expect("supported");
        let query = vc_query(&types, &set.vcs[0]).expect("translates");
        assert_eq!(
            Enumerate { max_bits: 16 }.check(&query, None),
            Outcome::Unknown(UnknownReason::ResourceLimit)
        );
    }
}
