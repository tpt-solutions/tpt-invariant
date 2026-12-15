//! Symbolic execution and VC generation (todo.md, Phases 6 and 8).
//!
//! The executor walks the CFG path by path. Each branch forks the path, and
//! each block may be visited at most `bound` times on a path. That bounds loop
//! unrolling, so the result is a bounded one: a loop that needs more visits is
//! truncated and reported. Each assert, arithmetic operation, division, shift
//! and unreachable point becomes a [`Vc`], which is violated when its path
//! condition holds and its goal fails.
//!
//! Arithmetic uses debug semantics. An operation whose result leaves its type
//! is a VC, and the value is then taken to be in range, so later VCs on the
//! same path stay meaningful.
//!
//! Scope:
//! - Integers up to 64 bits. Wider integers are rejected until the 128-bit
//!   solver work is in.
//! - Free function calls are rejected, since contract abstraction is not done.
//! - Terms are checked by evaluation here. The solver translation (Phase 7)
//!   will decide them.
//!
//! Not done: `requires` / `ensures` / `old()`, callee contracts, state
//! merging, and non-linear detection.

use std::fmt;

use crate::cfg::{
    BinOp, BlockId, Body, Constant, IntTy, LocalId, Operand, Rvalue, Statement, Terminator, Ty,
    UnOp,
};

/// A concrete value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    /// An integer. Values of types up to 64 bits fit in `i128`.
    Int(i128),
    /// A `bool`.
    Bool(bool),
}

/// A symbolic term. Locals not yet written on a path are free variables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// A constant.
    Lit(Val),
    /// The initial value of a local, such as a parameter.
    Var(LocalId),
    /// A binary operation. Arithmetic is over mathematical integers, and
    /// `Shl` must be wrapped by the caller.
    Bin(BinOp, Box<Term>, Box<Term>),
    /// A unary operation. `Not` is logical on `bool` and bitwise on integers.
    Un(UnOp, Box<Term>),
    /// Logical and.
    And(Box<Term>, Box<Term>),
    /// `if c then a else b`.
    Ite(Box<Term>, Box<Term>, Box<Term>),
    /// The value reduced to the range of the type (wrapping).
    Wrap(IntTy, Box<Term>),
    /// Whether the exact result of `l op r` is outside the range of the type.
    Overflow(BinOp, IntTy, Box<Term>, Box<Term>),
}

/// Closed terms fold to a literal. Other terms are kept.
fn simplify(term: Term) -> Term {
    match term.eval(&no_env) {
        Some(value) => Term::Lit(value),
        None => term,
    }
}

fn no_env(_: LocalId) -> Option<Val> {
    None
}

impl Term {
    /// `l op r`, folded when closed.
    #[must_use]
    pub fn bin(op: BinOp, l: Term, r: Term) -> Term {
        simplify(Term::Bin(op, Box::new(l), Box::new(r)))
    }

    /// `op arg`, folded when closed.
    #[must_use]
    pub fn un(op: UnOp, arg: Term) -> Term {
        simplify(Term::Un(op, Box::new(arg)))
    }

    /// `a && b`, folded when closed.
    #[must_use]
    pub fn and(a: Term, b: Term) -> Term {
        simplify(Term::And(Box::new(a), Box::new(b)))
    }

    /// `if c then a else b`. A literal condition selects a branch.
    #[must_use]
    pub fn ite(c: Term, a: Term, b: Term) -> Term {
        match c {
            Term::Lit(Val::Bool(true)) => a,
            Term::Lit(Val::Bool(false)) => b,
            c => simplify(Term::Ite(Box::new(c), Box::new(a), Box::new(b))),
        }
    }

    /// Whether `l op r`, computed exactly, leaves the range of `ty`. Only
    /// `+`, `-` and `*` are meaningful here.
    #[must_use]
    pub fn overflow(op: BinOp, ty: IntTy, l: Term, r: Term) -> Term {
        simplify(Term::Overflow(op, ty, Box::new(l), Box::new(r)))
    }

    /// The term reduced to `ty`, folded when closed.
    #[must_use]
    pub fn wrap(ty: IntTy, arg: Term) -> Term {
        simplify(Term::Wrap(ty, Box::new(arg)))
    }

    /// Evaluates the term. `None` means the value is undefined: a free
    /// variable without a value in `env`, division by zero, or a shift out of
    /// range.
    #[must_use]
    pub fn eval(&self, env: &dyn Fn(LocalId) -> Option<Val>) -> Option<Val> {
        match self {
            Term::Lit(value) => Some(*value),
            Term::Var(id) => env(*id),
            Term::Bin(op, l, r) => bin_val(*op, l.eval(env)?, r.eval(env)?),
            Term::Un(op, arg) => un_val(*op, arg.eval(env)?),
            Term::And(a, b) => match (a.eval(env)?, b.eval(env)?) {
                (Val::Bool(x), Val::Bool(y)) => Some(Val::Bool(x && y)),
                _ => None,
            },
            Term::Ite(c, a, b) => match c.eval(env)? {
                Val::Bool(true) => a.eval(env),
                Val::Bool(false) => b.eval(env),
                Val::Int(_) => None,
            },
            Term::Overflow(op, ty, l, r) => match bin_val(*op, l.eval(env)?, r.eval(env)?)? {
                Val::Int(x) => {
                    let (min, max) = int_range(*ty);
                    Some(Val::Bool(x < min || x > max))
                }
                Val::Bool(_) => None,
            },
            Term::Wrap(ty, arg) => match arg.eval(env)? {
                Val::Int(x) => Some(Val::Int(wrap(*ty, x))),
                Val::Bool(_) => None,
            },
        }
    }
}

/// Wraps `x` into the range of `ty` (two's complement). Only for widths up to
/// 64 bits, so `1 << bits` fits in `i128`.
fn wrap(ty: IntTy, x: i128) -> i128 {
    let bits = ty.bits();
    debug_assert!(bits <= 64, "wrap is only defined up to 64 bits");
    let modulus = 1i128 << bits;
    let r = x.rem_euclid(modulus);
    if ty.is_signed() && r >= modulus / 2 {
        r - modulus
    } else {
        r
    }
}

/// The inclusive range of `ty`.
fn int_range(ty: IntTy) -> (i128, i128) {
    let bits = ty.bits();
    if ty.is_signed() {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    }
}

fn bin_val(op: BinOp, l: Val, r: Val) -> Option<Val> {
    Some(match (l, r) {
        (Val::Int(a), Val::Int(b)) => match op {
            BinOp::Add => Val::Int(a.checked_add(b)?),
            BinOp::Sub => Val::Int(a.checked_sub(b)?),
            BinOp::Mul => Val::Int(a.checked_mul(b)?),
            BinOp::Div => Val::Int(a.checked_div(b)?),
            BinOp::Rem => Val::Int(a.checked_rem(b)?),
            BinOp::BitAnd => Val::Int(a & b),
            BinOp::BitOr => Val::Int(a | b),
            BinOp::BitXor => Val::Int(a ^ b),
            BinOp::Shl => Val::Int(a.wrapping_shl(shift_amount(b)?)),
            BinOp::Shr => Val::Int(a >> shift_amount(b)?),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            BinOp::Lt => Val::Bool(a < b),
            BinOp::Le => Val::Bool(a <= b),
            BinOp::Gt => Val::Bool(a > b),
            BinOp::Ge => Val::Bool(a >= b),
        },
        (Val::Bool(a), Val::Bool(b)) => match op {
            BinOp::BitAnd => Val::Bool(a & b),
            BinOp::BitOr => Val::Bool(a | b),
            BinOp::BitXor => Val::Bool(a ^ b),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            _ => return None,
        },
        _ => return None,
    })
}

/// A shift amount that the evaluator can compute: `0..64`.
fn shift_amount(b: i128) -> Option<u32> {
    u32::try_from(b).ok().filter(|s| *s < 64)
}

fn un_val(op: UnOp, v: Val) -> Option<Val> {
    Some(match (op, v) {
        (UnOp::Neg, Val::Int(a)) => Val::Int(a.checked_neg()?),
        (UnOp::Not, Val::Bool(b)) => Val::Bool(!b),
        (UnOp::Not, Val::Int(a)) => Val::Int(!a),
        _ => return None,
    })
}

/// Why the executor cannot handle a body. Never a verdict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported(pub String);

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "not verified: {}", self.0)
    }
}

impl std::error::Error for Unsupported {}

/// What a VC checks, for messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VcKind {
    /// An `assert!`-style condition. The text is the source of the condition.
    Assert(String),
    /// An arithmetic result out of range for `ty`.
    Overflow {
        /// The operator, such as `+` or `abs`.
        op: String,
        /// The type.
        ty: IntTy,
    },
    /// A division or remainder by zero.
    DivByZero {
        /// The operator.
        op: String,
    },
    /// `MIN / -1` or `MIN % -1` on a signed type.
    DivOverflow {
        /// The operator.
        op: String,
    },
    /// A shift amount outside `0..bits`.
    ShiftRange {
        /// The operator.
        op: String,
        /// The type of the shifted value.
        ty: IntTy,
    },
    /// Code that the CFG marks unreachable (for example, an exhaustive `match`
    /// fallthrough) is reached.
    Unreachable,
}

impl fmt::Display for VcKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Assert(text) => write!(f, "assertion `{text}` may fail"),
            Self::Overflow { op, ty } => {
                write!(f, "arithmetic overflow in `{op}` on {}", ty.name())
            }
            Self::DivByZero { op } => write!(f, "division by zero in `{op}`"),
            Self::DivOverflow { op } => write!(f, "overflow in `{op}` (MIN / -1)"),
            Self::ShiftRange { op, ty } => {
                write!(f, "shift amount out of range in `{op}` on {}", ty.name())
            }
            Self::Unreachable => f.write_str("unreachable code is reached"),
        }
    }
}

/// A verification condition: violated when every `path` condition holds and
/// `goal` is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vc {
    /// What is being checked.
    pub kind: VcKind,
    /// The source line of the statement that produced the VC, or zero when
    /// unknown.
    pub line: u32,
    /// The branch conditions and assertions that lead here.
    pub path: Vec<Term>,
    /// The condition that must hold.
    pub goal: Term,
}

impl Vc {
    /// Whether the VC is violated under `env`. Undefined values count as not
    /// violated, so a violation must be witnessed by defined values.
    #[must_use]
    pub fn fails_under(&self, env: &dyn Fn(LocalId) -> Option<Val>) -> bool {
        self.path
            .iter()
            .all(|c| c.eval(env) == Some(Val::Bool(true)))
            && self.goal.eval(env) == Some(Val::Bool(false))
    }
}

/// Limits on exploration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The most visits to one block on one path. This bounds loop unrolling.
    pub bound: u32,
    /// The most paths explored before giving up.
    pub max_paths: usize,
    /// The wall-clock limit for each solver query in the bounded tier. A query
    /// past it is `Unknown`, so the function is not reported as verified. `None`
    /// leaves queries unlimited.
    pub query_timeout: Option<std::time::Duration>,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            bound: 50,
            max_paths: 10_000,
            query_timeout: None,
        }
    }
}

/// The VCs of one body, and whether the bound cut off any path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VcSet {
    /// Every VC that was not trivially true.
    pub vcs: Vec<Vc>,
    /// Whether some path reached the bound. Then the result only covers the
    /// explored depth.
    pub truncated: bool,
    /// How many complete paths were explored.
    pub paths: usize,
    /// The types of the fresh variables that the VCs refer to. Variable
    /// `body.locals.len() + i` has type `fresh_types[i]`.
    pub fresh_types: Vec<Ty>,
}

/// Infers the type of every local the executor needs. Declared types, literal
/// suffixes, and the return type seed the inference. Operands of an operation
/// share one type.
///
/// # Errors
///
/// Returns [`Unsupported`] when two uses disagree on a type.
pub fn infer_types(body: &Body) -> Result<Vec<Option<Ty>>, Unsupported> {
    let mut types: Vec<Option<Ty>> = body.locals.iter().map(|local| local.ty).collect();
    loop {
        let mut changed = false;
        for block in &body.blocks {
            for stmt in &block.stmts {
                match stmt {
                    Statement::Assign { dst, rvalue } => {
                        unify_rvalue(body, &mut types, *dst, rvalue, &mut changed)?;
                    }
                    Statement::Assert { cond, .. } => {
                        constrain(body, &mut types, *cond, Ty::Bool, &mut changed)?;
                    }
                }
            }
            match &block.term {
                Terminator::Branch { cond, .. } => {
                    constrain(body, &mut types, *cond, Ty::Bool, &mut changed)?;
                }
                Terminator::Return(Some(op)) => {
                    if let Some(ret) = body.ret_ty {
                        constrain(body, &mut types, *op, ret, &mut changed)?;
                    }
                }
                _ => {}
            }
        }
        if !changed {
            return Ok(types);
        }
    }
}

fn unify_rvalue(
    body: &Body,
    types: &mut [Option<Ty>],
    dst: LocalId,
    rvalue: &Rvalue,
    changed: &mut bool,
) -> Result<(), Unsupported> {
    let dst_op = Operand::Local(dst);
    match rvalue {
        Rvalue::Use(op) => unify(body, types, dst_op, *op, changed),
        Rvalue::Binary { op, lhs, rhs } => {
            if op.is_comparison() {
                constrain(body, types, dst_op, Ty::Bool, changed)?;
                unify(body, types, *lhs, *rhs, changed)
            } else if matches!(op, BinOp::Shl | BinOp::Shr) {
                unify(body, types, dst_op, *lhs, changed)
            } else {
                unify(body, types, dst_op, *lhs, changed)?;
                unify(body, types, dst_op, *rhs, changed)
            }
        }
        Rvalue::Unary { arg, .. } => unify(body, types, dst_op, *arg, changed),
        Rvalue::Method { recv, args, .. } => {
            unify(body, types, dst_op, *recv, changed)?;
            for arg in args {
                unify(body, types, dst_op, *arg, changed)?;
            }
            Ok(())
        }
        Rvalue::Cast { to, .. } => constrain(body, types, dst_op, *to, changed),
        Rvalue::Ite { cond, then, els } => {
            constrain(body, types, *cond, Ty::Bool, changed)?;
            unify(body, types, dst_op, *then, changed)?;
            unify(body, types, dst_op, *els, changed)
        }
        Rvalue::Call { .. } | Rvalue::Havoc => Ok(()),
    }
}

fn op_ty(types: &[Option<Ty>], op: Operand) -> Option<Ty> {
    match op {
        Operand::Const(Constant::Int { ty: Some(t), .. }) => Some(Ty::Int(t)),
        Operand::Const(Constant::Int { ty: None, .. }) => None,
        Operand::Const(Constant::Bool(_)) => Some(Ty::Bool),
        Operand::Local(id) => types[id.0],
    }
}

/// Makes two operands share a type, where either one is known.
fn unify(
    body: &Body,
    types: &mut [Option<Ty>],
    a: Operand,
    b: Operand,
    changed: &mut bool,
) -> Result<(), Unsupported> {
    if let Some(t) = op_ty(types, b) {
        constrain(body, types, a, t, changed)?;
    }
    if let Some(t) = op_ty(types, a) {
        constrain(body, types, b, t, changed)?;
    }
    Ok(())
}

fn constrain(
    body: &Body,
    types: &mut [Option<Ty>],
    op: Operand,
    ty: Ty,
    changed: &mut bool,
) -> Result<(), Unsupported> {
    match op {
        Operand::Local(id) => match types[id.0] {
            None => {
                types[id.0] = Some(ty);
                *changed = true;
                Ok(())
            }
            Some(t) if t == ty => Ok(()),
            Some(t) => Err(Unsupported(format!(
                "`{}` is used as both {t} and {ty}",
                body.local(id).name
            ))),
        },
        // An unsuffixed literal takes any integer type.
        Operand::Const(Constant::Int { ty: None, .. }) if matches!(ty, Ty::Int(_)) => Ok(()),
        Operand::Const(_) if op_ty(types, op) == Some(ty) => Ok(()),
        Operand::Const(_) => Err(Unsupported(format!("a literal is used as {ty}"))),
    }
}

/// Generates the VCs of `body` under `opts`.
///
/// # Errors
///
/// Returns [`Unsupported`] for wide integers, calls, unsupported methods, type
/// inference failures. Exploration stops at `opts.max_paths` leaves and marks
/// the result truncated, so a large search is bounded rather than an error.
pub fn generate_vcs(body: &Body, opts: &Options) -> Result<VcSet, Unsupported> {
    explore_from(body, opts, BlockId(0), None)
}

/// Generates the VCs of the inductive step for the function's loop (todo.md,
/// Phase 8), or `Unsupported` when the body has no step entry (see
/// [`Body::loop_entry`]).
///
/// The step starts at the loop's entry block in an arbitrary state, with the
/// invariants assumed. It runs the loop body once and checks the invariants
/// at the second arrival at the header. It then follows every exit to the
/// end of the function, so the `ensures` checks are included. Paths are not
/// unrolled: the second arrival at the header ends its path.
///
/// # Errors
///
/// Returns [`Unsupported`] for the same reasons as [`generate_vcs`], and when
/// the body has no step entry.
pub fn generate_step_vcs(body: &Body, opts: &Options) -> Result<VcSet, Unsupported> {
    let Some(entry) = body.loop_entry else {
        return Err(Unsupported(
            "the inductive step needs exactly one loop, and no nested loops".into(),
        ));
    };
    explore_from(body, opts, entry.entry, Some(entry.header))
}

/// Explores `body` from `start` in an arbitrary state. `step_header` marks the
/// loop header of an inductive step, whose second arrival ends the path.
fn explore_from(
    body: &Body,
    opts: &Options,
    start: BlockId,
    step_header: Option<BlockId>,
) -> Result<VcSet, Unsupported> {
    let types = infer_types(body)?;
    for ty in types.iter().flatten() {
        if let Ty::Int(int) = ty {
            if int.bits() > 64 {
                return Err(Unsupported(format!(
                    "`{}` integers: widths above 64 bits are not verified yet",
                    int.name()
                )));
            }
        }
    }
    let mut explorer = Explorer {
        line: 0,
        body,
        types,
        opts,
        step_header,
        explored: 0,
        fresh: Vec::new(),
        out: VcSet::default(),
    };
    let state = State {
        store: vec![None; body.locals.len()],
        path: Vec::new(),
        visits: vec![0; body.blocks.len()],
        cut: false,
    };
    explorer.explore(start, state)?;
    explorer.out.fresh_types = explorer.fresh;
    Ok(explorer.out)
}

/// The state of one path.
#[derive(Clone)]
struct State {
    /// The current term of each local. `None` means the initial value.
    store: Vec<Option<Term>>,
    /// The conditions that hold on this path.
    path: Vec<Term>,
    /// How often each block has been visited on this path.
    visits: Vec<u32>,
    /// Set when a term grew past [`MAX_TERM_NODES`]. The path is then cut
    /// off and reported as truncated, since its later VCs could not be
    /// decided.
    cut: bool,
}

/// The largest term kept in a local. Terms are trees, not shared graphs, so a
/// loop that feeds each value into the next (such as Euclid's `b = a % b`)
/// doubles the size on every iteration. Past this bound the path is cut
/// rather than copied.
pub const MAX_TERM_NODES: usize = 1_000;

/// Whether `term` has at most `limit` nodes.
fn size_at_most(term: &Term, limit: usize) -> bool {
    // `Overflow` has four fields, so its arm cannot share a pattern with `Bin`.
    #[allow(clippy::match_same_arms)]
    fn walk(term: &Term, budget: &mut usize) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match term {
            Term::Lit(_) | Term::Var(_) => true,
            Term::Un(_, a) | Term::Wrap(_, a) => walk(a, budget),
            Term::Bin(_, a, b) | Term::And(a, b) => walk(a, budget) && walk(b, budget),
            Term::Ite(c, a, b) => walk(c, budget) && walk(a, budget) && walk(b, budget),
            Term::Overflow(_, _, a, b) => walk(a, budget) && walk(b, budget),
        }
    }
    let mut budget = limit;
    walk(term, &mut budget)
}

struct Explorer<'a> {
    body: &'a Body,
    /// The source line of the statement being executed, or zero.
    line: u32,
    types: Vec<Option<Ty>>,
    opts: &'a Options,
    /// The loop header of an inductive step, if this run is one.
    step_header: Option<BlockId>,
    /// Leaves reached so far, complete or cut off. This is the budget.
    explored: usize,
    /// The type of each fresh variable made by [`Rvalue::Havoc`].
    fresh: Vec<Ty>,
    out: VcSet,
}

impl Explorer<'_> {
    fn explore(&mut self, bb: BlockId, mut st: State) -> Result<(), Unsupported> {
        let body = self.body;
        // Every leaf, including truncated and infeasible ones, counts against
        // the budget. Otherwise a search whose branches are cut off could grow
        // without limit. Once the budget is spent, the rest of the tree is
        // dropped and the result is reported as truncated.
        if self.explored >= self.opts.max_paths {
            self.out.truncated = true;
            return Ok(());
        }
        st.visits[bb.0] += 1;
        if self.step_header == Some(bb) && st.visits[bb.0] == 2 {
            // The second arrival checks that the invariants are preserved.
            // The step does not assume them again, so the path ends here.
            for (index, stmt) in body.blocks[bb.0].stmts.iter().enumerate() {
                if st.cut {
                    break;
                }
                self.line = body.line_at(bb.0, index);
                self.stmt(stmt, &mut st)?;
            }
            if st.cut {
                self.out.truncated = true;
            }
            return self.end_path();
        }
        if st.visits[bb.0] > self.opts.bound {
            self.out.truncated = true;
            self.explored += 1;
            return Ok(());
        }
        for (index, stmt) in body.blocks[bb.0].stmts.iter().enumerate() {
            if st.cut {
                break;
            }
            self.line = body.line_at(bb.0, index);
            self.stmt(stmt, &mut st)?;
        }
        if st.cut {
            self.out.truncated = true;
            return self.end_path();
        }
        // The terminator has no statement of its own, so its VCs have no line.
        self.line = 0;
        match &body.blocks[bb.0].term {
            Terminator::Goto(target) => self.explore(*target, st),
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                let c = Self::operand(*cond, &st)?;
                match &c {
                    Term::Lit(Val::Bool(true)) => self.explore(*then_bb, st),
                    Term::Lit(Val::Bool(false)) => self.explore(*else_bb, st),
                    _ => {
                        let mut taken = st.clone();
                        taken.path.push(c.clone());
                        self.explore(*then_bb, taken)?;
                        let mut other = st;
                        other.path.push(Term::un(UnOp::Not, c));
                        self.explore(*else_bb, other)
                    }
                }
            }
            Terminator::Return(_) | Terminator::Panic => self.end_path(),
            Terminator::Infeasible => {
                self.explored += 1;
                Ok(())
            }
            Terminator::Unreachable => {
                self.vc(VcKind::Unreachable, &st, Term::Lit(Val::Bool(false)));
                self.end_path()
            }
        }
    }

    // Kept as a `Result` so every terminator arm has the same type.
    #[allow(clippy::unnecessary_wraps)]
    fn end_path(&mut self) -> Result<(), Unsupported> {
        self.out.paths += 1;
        self.explored += 1;
        Ok(())
    }

    fn stmt(&mut self, stmt: &Statement, st: &mut State) -> Result<(), Unsupported> {
        match stmt {
            Statement::Assign { dst, rvalue } => {
                let term = self.rvalue(*dst, rvalue, st)?;
                if size_at_most(&term, MAX_TERM_NODES) {
                    st.store[dst.0] = Some(term);
                } else {
                    st.cut = true;
                }
                Ok(())
            }
            Statement::Assert { cond, text } => {
                let c = Self::operand(*cond, st)?;
                self.vc(VcKind::Assert(text.clone()), st, c.clone());
                if c != Term::Lit(Val::Bool(true)) {
                    st.path.push(c);
                }
                Ok(())
            }
        }
    }

    fn vc(&mut self, kind: VcKind, st: &State, goal: Term) {
        if goal == Term::Lit(Val::Bool(true)) {
            return;
        }
        self.out.vcs.push(Vc {
            kind,
            line: self.line,
            path: st.path.clone(),
            goal,
        });
    }

    fn operand(op: Operand, st: &State) -> Result<Term, Unsupported> {
        Ok(match op {
            Operand::Const(Constant::Int { value, .. }) => {
                Term::Lit(Val::Int(i128::try_from(value).map_err(|_| {
                    Unsupported("integer literals above i128::MAX".into())
                })?))
            }
            Operand::Const(Constant::Bool(b)) => Term::Lit(Val::Bool(b)),
            Operand::Local(id) => st.store[id.0].clone().unwrap_or(Term::Var(id)),
        })
    }

    fn is_bool(&self, op: Operand) -> bool {
        op_ty(&self.types, op) == Some(Ty::Bool)
    }

    fn int_of(&self, dst: LocalId) -> Result<IntTy, Unsupported> {
        match self.types[dst.0] {
            Some(Ty::Int(ty)) => Ok(ty),
            _ => Err(Unsupported(format!(
                "cannot infer the integer type of `{}`",
                self.body.local(dst).name
            ))),
        }
    }

    fn rvalue(&mut self, dst: LocalId, rvalue: &Rvalue, st: &State) -> Result<Term, Unsupported> {
        let dst_ty = self.types[dst.0];
        match rvalue {
            Rvalue::Use(op) => Self::operand(*op, st),
            Rvalue::Havoc => {
                // Each execution gets a variable of its own. Its id follows the
                // body's locals, and `VcSet::fresh_types` gives its type.
                let ty = dst_ty
                    .ok_or_else(|| Unsupported("the type of a call result is not known".into()))?;
                let id = self.body.locals.len() + self.fresh.len();
                self.fresh.push(ty);
                Ok(Term::Var(LocalId(id)))
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let l = Self::operand(*lhs, st)?;
                let r = Self::operand(*rhs, st)?;
                if op.is_comparison() || dst_ty == Some(Ty::Bool) {
                    return Ok(Term::bin(*op, l, r));
                }
                let ty = self.int_of(dst)?;
                self.arith(*op, ty, l, r, st)
            }
            Rvalue::Unary { op: UnOp::Neg, arg } => {
                let ty = self.int_of(dst)?;
                let a = Self::operand(*arg, st)?;
                // `-a` overflows exactly when `0 - a` does.
                let overflow = Term::overflow(BinOp::Sub, ty, Term::Lit(Val::Int(0)), a.clone());
                self.vc(
                    VcKind::Overflow { op: "-".into(), ty },
                    st,
                    Term::un(UnOp::Not, overflow),
                );
                Ok(Term::un(UnOp::Neg, a))
            }
            Rvalue::Unary { op: UnOp::Not, arg } => {
                let a = Self::operand(*arg, st)?;
                match dst_ty {
                    Some(Ty::Bool) => Ok(Term::un(UnOp::Not, a)),
                    Some(Ty::Int(ty)) => Ok(Term::wrap(ty, Term::un(UnOp::Not, a))),
                    None => Err(Unsupported(format!(
                        "cannot infer the type of `{}`",
                        self.body.local(dst).name
                    ))),
                }
            }
            Rvalue::Method { name, recv, args } => self.method(dst, name, *recv, args, st),
            Rvalue::Cast { arg, to } => {
                let a = Self::operand(*arg, st)?;
                match to {
                    Ty::Bool => Err(Unsupported("a cast to `bool`".into())),
                    Ty::Int(_) if self.is_bool(*arg) => {
                        Ok(Term::ite(a, Term::Lit(Val::Int(1)), Term::Lit(Val::Int(0))))
                    }
                    Ty::Int(ty) => Ok(Term::wrap(*ty, a)),
                }
            }
            Rvalue::Ite { cond, then, els } => Ok(Term::ite(
                Self::operand(*cond, st)?,
                Self::operand(*then, st)?,
                Self::operand(*els, st)?,
            )),
            Rvalue::Call { func, .. } => Err(Unsupported(format!(
                "calls to `{func}`: function calls are not verified yet"
            ))),
        }
    }

    /// Binary arithmetic and bit operations on integers of type `ty`.
    fn arith(
        &mut self,
        op: BinOp,
        ty: IntTy,
        l: Term,
        r: Term,
        st: &State,
    ) -> Result<Term, Unsupported> {
        let sym = op.symbol().to_owned();
        let (min, _) = int_range(ty);
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let overflow = Term::overflow(op, ty, l.clone(), r.clone());
                self.vc(
                    VcKind::Overflow { op: sym, ty },
                    st,
                    Term::un(UnOp::Not, overflow),
                );
                Ok(Term::bin(op, l, r))
            }
            BinOp::Div | BinOp::Rem => {
                self.vc(
                    VcKind::DivByZero { op: sym.clone() },
                    st,
                    Term::bin(BinOp::Ne, r.clone(), Term::Lit(Val::Int(0))),
                );
                if ty.is_signed() {
                    let overflow = Term::and(
                        Term::bin(BinOp::Eq, l.clone(), Term::Lit(Val::Int(min))),
                        Term::bin(BinOp::Eq, r.clone(), Term::Lit(Val::Int(-1))),
                    );
                    self.vc(
                        VcKind::DivOverflow { op: sym },
                        st,
                        Term::un(UnOp::Not, overflow),
                    );
                }
                Ok(Term::bin(op, l, r))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => Ok(Term::bin(op, l, r)),
            BinOp::Shl | BinOp::Shr => {
                let bits = i128::from(ty.bits());
                let in_range = Term::and(
                    Term::bin(BinOp::Ge, r.clone(), Term::Lit(Val::Int(0))),
                    Term::bin(BinOp::Lt, r.clone(), Term::Lit(Val::Int(bits))),
                );
                self.vc(VcKind::ShiftRange { op: sym, ty }, st, in_range);
                if op == BinOp::Shl {
                    // Debug semantics check only the shift amount. Bits shifted
                    // out are discarded.
                    Ok(Term::wrap(ty, Term::bin(op, l, r)))
                } else {
                    Ok(Term::bin(op, l, r))
                }
            }
            _ => Err(Unsupported(format!("the operator `{sym}` on integers"))),
        }
    }

    fn method(
        &mut self,
        dst: LocalId,
        name: &str,
        recv: Operand,
        args: &[Operand],
        st: &State,
    ) -> Result<Term, Unsupported> {
        let a = Self::operand(recv, st)?;
        let first_arg = || -> Result<Term, Unsupported> {
            let op = args
                .first()
                .ok_or_else(|| Unsupported(format!("`{name}` without an argument")))?;
            Self::operand(*op, st)
        };
        match name {
            "abs" => {
                let ty = self.int_of(dst)?;
                // `abs` overflows exactly when `0 - a` does, that is at MIN.
                let overflow = Term::overflow(BinOp::Sub, ty, Term::Lit(Val::Int(0)), a.clone());
                self.vc(
                    VcKind::Overflow {
                        op: "abs".into(),
                        ty,
                    },
                    st,
                    Term::un(UnOp::Not, overflow),
                );
                Ok(Term::ite(
                    Term::bin(BinOp::Lt, a.clone(), Term::Lit(Val::Int(0))),
                    Term::un(UnOp::Neg, a.clone()),
                    a,
                ))
            }
            "min" | "max" => {
                let b = first_arg()?;
                let cmp = if name == "min" { BinOp::Le } else { BinOp::Ge };
                Ok(Term::ite(Term::bin(cmp, a.clone(), b.clone()), a, b))
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                let ty = self.int_of(dst)?;
                let b = first_arg()?;
                let op = match name {
                    "wrapping_add" => BinOp::Add,
                    "wrapping_sub" => BinOp::Sub,
                    _ => BinOp::Mul,
                };
                Ok(Term::wrap(ty, Term::bin(op, a, b)))
            }
            other => Err(Unsupported(format!("the method `{other}`"))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower_src(src: &str) -> Body {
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

    #[derive(Debug, PartialEq, Eq)]
    enum Run {
        Returned(Option<Val>),
        Failed(String),
        Infeasible,
    }

    fn value(store: &[Option<Val>], op: Operand) -> Val {
        match op {
            Operand::Const(Constant::Int { value, .. }) => {
                Val::Int(i128::try_from(value).expect("test literals fit"))
            }
            Operand::Const(Constant::Bool(b)) => Val::Bool(b),
            Operand::Local(id) => store[id.0].expect("local read before assignment"),
        }
    }

    fn int(v: Val) -> i128 {
        match v {
            Val::Int(x) => x,
            Val::Bool(_) => panic!("expected an integer"),
        }
    }

    /// The operational semantics of Rust in debug mode, written separately
    /// from [`bin_val`] so the two can be compared. The single-letter names
    /// follow the arithmetic they name.
    #[allow(clippy::many_single_char_names, clippy::too_many_lines)]
    fn eval_rvalue(
        types: &[Option<Ty>],
        dst: LocalId,
        rvalue: &Rvalue,
        store: &[Option<Val>],
    ) -> Result<Val, String> {
        let dst_ty = types[dst.0];
        let int_ty = match dst_ty {
            Some(Ty::Int(t)) => Some(t),
            _ => None,
        };
        Ok(match rvalue {
            Rvalue::Use(op) => value(store, *op),
            Rvalue::Binary { op, lhs, rhs } => {
                let (l, r) = (value(store, *lhs), value(store, *rhs));
                match (l, r) {
                    (Val::Bool(a), Val::Bool(b)) => match op {
                        BinOp::BitAnd => Val::Bool(a & b),
                        BinOp::BitOr => Val::Bool(a | b),
                        BinOp::BitXor => Val::Bool(a ^ b),
                        BinOp::Eq => Val::Bool(a == b),
                        BinOp::Ne => Val::Bool(a != b),
                        _ => panic!("unexpected bool operator"),
                    },
                    (l, r) => {
                        let (a, b) = (int(l), int(r));
                        let cmp = match op {
                            BinOp::Eq => Some(a == b),
                            BinOp::Ne => Some(a != b),
                            BinOp::Lt => Some(a < b),
                            BinOp::Le => Some(a <= b),
                            BinOp::Gt => Some(a > b),
                            BinOp::Ge => Some(a >= b),
                            _ => None,
                        };
                        if let Some(result) = cmp {
                            return Ok(Val::Bool(result));
                        }
                        let t = int_ty.expect("integer operation has an integer type");
                        let (min, max) = int_range(t);
                        match op {
                            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                                let x = match op {
                                    BinOp::Add => a.checked_add(b),
                                    BinOp::Sub => a.checked_sub(b),
                                    _ => a.checked_mul(b),
                                };
                                match x {
                                    Some(x) if (min..=max).contains(&x) => Val::Int(x),
                                    _ => return Err("arithmetic overflow".into()),
                                }
                            }
                            BinOp::Div | BinOp::Rem => {
                                if b == 0 {
                                    return Err("division by zero".into());
                                }
                                if t.is_signed() && a == min && b == -1 {
                                    return Err("overflow in division".into());
                                }
                                Val::Int(if *op == BinOp::Div { a / b } else { a % b })
                            }
                            BinOp::BitAnd => Val::Int(a & b),
                            BinOp::BitOr => Val::Int(a | b),
                            BinOp::BitXor => Val::Int(a ^ b),
                            BinOp::Shl | BinOp::Shr => {
                                if !(0..i128::from(t.bits())).contains(&b) {
                                    return Err("shift overflow".into());
                                }
                                let s = u32::try_from(b).expect("range checked");
                                if *op == BinOp::Shl {
                                    Val::Int(wrap(t, a.wrapping_shl(s)))
                                } else {
                                    Val::Int(a >> s)
                                }
                            }
                            _ => unreachable!("comparisons returned above"),
                        }
                    }
                }
            }
            Rvalue::Unary { op: UnOp::Neg, arg } => {
                let a = int(value(store, *arg));
                let t = int_ty.expect("negation has an integer type");
                if a == int_range(t).0 {
                    return Err("overflow in negation".into());
                }
                Val::Int(-a)
            }
            Rvalue::Unary { op: UnOp::Not, arg } => match value(store, *arg) {
                Val::Bool(b) => Val::Bool(!b),
                Val::Int(a) => Val::Int(wrap(int_ty.expect("typed"), !a)),
            },
            Rvalue::Method { name, recv, args } => {
                let a = int(value(store, *recv));
                let t = int_ty.unwrap_or(IntTy::I64);
                let (min, _) = int_range(t);
                match name.as_str() {
                    "abs" => {
                        if a == min {
                            return Err("overflow in abs".into());
                        }
                        Val::Int(a.abs())
                    }
                    "min" => Val::Int(a.min(int(value(store, args[0])))),
                    "max" => Val::Int(a.max(int(value(store, args[0])))),
                    "wrapping_add" => Val::Int(wrap(t, a + int(value(store, args[0])))),
                    "wrapping_sub" => Val::Int(wrap(t, a - int(value(store, args[0])))),
                    "wrapping_mul" => Val::Int(wrap(t, a * int(value(store, args[0])))),
                    other => panic!("unexpected method {other}"),
                }
            }
            Rvalue::Cast { arg, to } => match (value(store, *arg), to) {
                (Val::Bool(b), Ty::Int(_)) => Val::Int(i128::from(b)),
                (Val::Int(a), Ty::Int(t)) => Val::Int(wrap(*t, a)),
                _ => panic!("unexpected cast"),
            },
            Rvalue::Ite { cond, then, els } => {
                let Val::Bool(c) = value(store, *cond) else {
                    return Err("a non-bool condition".into());
                };
                value(store, if c { *then } else { *els })
            }
            Rvalue::Call { .. } | Rvalue::Havoc => panic!("the tests use no calls"),
        })
    }

    fn run_concrete(body: &Body, types: &[Option<Ty>], args: &[Val]) -> Run {
        let mut store: Vec<Option<Val>> = vec![None; body.locals.len()];
        for (param, arg) in body.params.iter().zip(args) {
            store[param.0] = Some(*arg);
        }
        let mut bb = BlockId(0);
        for _ in 0..100_000 {
            let block = &body.blocks[bb.0];
            for stmt in &block.stmts {
                match stmt {
                    Statement::Assert { cond, text } => {
                        if value(&store, *cond) != Val::Bool(true) {
                            return Run::Failed(format!("assertion `{text}` failed"));
                        }
                    }
                    Statement::Assign { dst, rvalue } => {
                        match eval_rvalue(types, *dst, rvalue, &store) {
                            Ok(v) => store[dst.0] = Some(v),
                            Err(msg) => return Run::Failed(msg),
                        }
                    }
                }
            }
            match &block.term {
                Terminator::Goto(target) => bb = *target,
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    bb = if value(&store, *cond) == Val::Bool(true) {
                        *then_bb
                    } else {
                        *else_bb
                    };
                }
                Terminator::Return(op) => {
                    return Run::Returned(op.map(|o| value(&store, o)));
                }
                Terminator::Panic => return Run::Failed("panic".into()),
                Terminator::Unreachable => return Run::Failed("unreachable".into()),
                Terminator::Infeasible => return Run::Infeasible,
            }
        }
        panic!("the concrete run did not terminate");
    }

    /// Checks that the symbolic VCs fail on exactly the inputs where the
    /// concrete run fails. The domains must be small enough to enumerate.
    fn assert_equivalent(src: &str, domains: &[Vec<Val>], opts: &Options) {
        let body = lower_src(src);
        let types = infer_types(&body).expect("types infer");
        let set = generate_vcs(&body, opts).unwrap_or_else(|e| panic!("{src}: {e}"));
        // A truncated set still covers every input whose run fits in the bound,
        // which is what these domains are chosen to test.
        for args in cartesian(domains) {
            let concrete = run_concrete(&body, &types, &args);
            let env = |id: LocalId| body.params.iter().position(|p| *p == id).map(|i| args[i]);
            let symbolic = set.vcs.iter().any(|vc| vc.fails_under(&env));
            assert_eq!(
                matches!(concrete, Run::Failed(_)),
                symbolic,
                "{src}: disagreement at {args:?}: concrete {concrete:?}"
            );
        }
    }

    fn generate(src: &str) -> Result<VcSet, Unsupported> {
        generate_vcs(&lower_src(src), &Options::default())
    }

    #[test]
    fn add_one_overflows_exactly_at_max() {
        let src = "fn add1(x: u8) -> u8 { x + 1 }";
        assert_equivalent(src, &[ints(0, 255)], &Options::default());
        let set = generate(src).expect("supported");
        assert!(
            set.vcs
                .iter()
                .any(|vc| matches!(vc.kind, VcKind::Overflow { .. }))
        );
    }

    #[test]
    fn division_matches_concrete_on_i8() {
        assert_equivalent(
            "fn quot(a: i8, b: i8) -> i8 { a / b }",
            &[ints(-128, 127), ints(-128, 127)],
            &Options::default(),
        );
    }

    #[test]
    fn negation_and_remainder_match_concrete_on_i8() {
        assert_equivalent(
            "fn r(a: i8, b: i8) -> i8 { let n = -a; n % b }",
            &[ints(-128, 127), ints(-128, 127)],
            &Options::default(),
        );
    }

    #[test]
    fn shifts_match_concrete() {
        assert_equivalent(
            "fn sh(a: u8, b: u32) -> u8 { a << b }",
            &[ints(0, 255), ints(0, 40)],
            &Options::default(),
        );
        assert_equivalent(
            "fn sr(a: i8, b: u32) -> i8 { a >> b }",
            &[ints(-128, 127), ints(0, 40)],
            &Options::default(),
        );
    }

    #[test]
    fn branches_and_asserts_match_concrete() {
        assert_equivalent(
            "fn g(x: i8) -> i8 { if x > 0 { assert!(x != 3); x } else { -x } }",
            &[ints(-128, 127)],
            &Options::default(),
        );
    }

    #[test]
    fn array_reads_match_concrete_including_bounds() {
        // The index runs past the length, so the bounds check fails there.
        assert_equivalent(
            "fn g(a: [i8; 3], i: usize) -> i8 { a[i] }",
            &[ints(-2, 2), ints(-2, 2), ints(-2, 2), ints(0, 4)],
            &Options::default(),
        );
    }

    #[test]
    fn array_writes_match_concrete_including_bounds() {
        assert_equivalent(
            "fn g(i: usize, v: i8) -> i8 { let mut a = [0i8; 3]; a[i] = v; a[0] + a[1] + a[2] }",
            &[ints(0, 4), ints(-2, 2)],
            &Options::default(),
        );
    }

    #[test]
    fn compound_element_assignment_matches_concrete() {
        assert_equivalent(
            "fn g(i: usize) -> i8 { let mut a = [1i8, 2, 3]; a[i] += 1; a[0] * 10 + a[2] }",
            &[ints(0, 4)],
            &Options::default(),
        );
    }

    #[test]
    fn array_len_and_copies_match_concrete() {
        assert_equivalent(
            "fn g(a: [i8; 2]) -> i8 { let mut b = a; b = [b[1], b[0]]; b[0] - b[1] + a.len() as i8 }",
            &[ints(-2, 2), ints(-2, 2)],
            &Options::default(),
        );
    }

    #[test]
    fn repeat_arrays_match_concrete() {
        assert_equivalent(
            "fn g(i: usize) -> bool { let a = [true; 2]; a[i] }",
            &[ints(0, 3)],
            &Options::default(),
        );
    }

    #[test]
    fn array_elements_are_checked_for_overflow() {
        // `a[0] + a[1]` overflows i8 when both elements are large.
        let set = generate("fn g(a: [i8; 2]) -> i8 { a[0] + a[1] }").expect("generates");
        assert!(
            set.vcs
                .iter()
                .any(|vc| matches!(vc.kind, VcKind::Overflow { .. }))
        );
    }

    #[test]
    fn bounded_loop_matches_concrete() {
        assert_equivalent(
            "fn sum(n: u8) -> u8 { let mut s: u8 = 0; let mut i: u8 = 0; while i < n { s += 1; i += 1; } s }",
            &[ints(0, 40)],
            &Options::default(),
        );
    }

    #[test]
    fn loop_past_the_bound_is_reported_as_truncated() {
        let opts = Options {
            bound: 5,
            max_paths: 10_000,
            query_timeout: None,
        };
        let set = generate_vcs(
            &lower_src(
                "fn sum(n: u8) -> u8 { let mut s: u8 = 0; let mut i: u8 = 0; while i < n { s += 1; i += 1; } s }",
            ),
            &opts,
        )
        .expect("supported");
        assert!(set.truncated);
    }

    #[test]
    fn match_fallthrough_is_unreachable_and_safe() {
        assert_equivalent(
            "fn m(x: bool) -> u8 { match x { true => 1, false => 2 } }",
            &[vec![Val::Bool(false), Val::Bool(true)]],
            &Options::default(),
        );
        assert_equivalent(
            "fn m(x: i8) -> i8 { match x { 0 => 1, n => n } }",
            &[ints(-128, 127)],
            &Options::default(),
        );
    }

    #[test]
    fn casts_match_concrete() {
        assert_equivalent(
            "fn c(x: i8) -> u8 { x as u8 }",
            &[ints(-128, 127)],
            &Options::default(),
        );
        assert_equivalent(
            "fn b(x: bool) -> u8 { x as u8 }",
            &[vec![Val::Bool(false), Val::Bool(true)]],
            &Options::default(),
        );
    }

    #[test]
    fn abs_min_max_chain_matches_concrete() {
        assert_equivalent(
            "fn f(x: i8, y: i8) -> i8 { x.abs().min(y).max(0) }",
            &[ints(-128, 127), ints(-128, 127)],
            &Options::default(),
        );
    }

    #[test]
    fn wrapping_add_has_no_overflow_vc() {
        let set = generate("fn w(a: u8, b: u8) -> u8 { a.wrapping_add(b) }").expect("supported");
        assert_eq!(set.vcs, Vec::new());
    }

    #[test]
    fn untyped_literal_is_reported_when_uninferable() {
        let err = generate("fn f() { let x = 1 + 2; }").expect_err("cannot infer");
        assert!(err.0.contains("cannot infer"));
    }

    #[test]
    fn calls_are_unsupported() {
        let err = generate("fn f(x: i32) -> i32 { g(x) }").expect_err("calls rejected");
        assert!(err.0.contains("calls to"));
    }

    #[test]
    fn wide_integers_are_unsupported() {
        let err = generate("fn f(x: u128) -> u128 { x }").expect_err("128-bit rejected");
        assert!(err.0.contains("64 bits"));
    }

    #[test]
    fn type_conflicts_are_reported() {
        let err = generate("fn f(x: u8, y: u16) -> u8 { x + y }").expect_err("conflict");
        assert!(err.0.contains("both"));
    }

    #[test]
    fn term_folding_keeps_only_closed_results() {
        let closed = Term::bin(BinOp::Add, Term::Lit(Val::Int(2)), Term::Lit(Val::Int(3)));
        assert_eq!(closed, Term::Lit(Val::Int(5)));
        let open = Term::bin(BinOp::Add, Term::Var(LocalId(0)), Term::Lit(Val::Int(3)));
        assert!(matches!(open, Term::Bin(..)));
    }
}
