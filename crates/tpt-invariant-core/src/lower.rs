//! Lowering from `syn` function items to the [`crate::cfg`] IR (todo.md, Phase 5).
//!
//! The MVP subset: integer and `bool` parameters, `let` with an identifier or
//! `_` pattern and an optional type, assignment and compound assignment to
//! locals, `if` / `else` (including `else if`), short-circuit `&&` and `||`,
//! `while`, `loop`, `for` over `a..b` and `a..=b`, unlabeled `break` and
//! `continue`, `return`, `match` on integers and `bool` (literal, `|`, `_` and
//! binding patterns, with guards), calls of free functions, the methods `abs`,
//! `min`, `max`, `wrapping_add`, `wrapping_sub` and `wrapping_mul`, `assert!`,
//! `assert_eq!`, `assert_ne!` (and their `debug_` forms), `panic!`,
//! `unreachable!`, `as` casts between integers and `bool`, `invariant!(..)`
//! inside a loop body, and fixed-size arrays of integers or `bool`. Anything
//! else is rejected with a span-accurate "not supported in the MVP subset"
//! error.
//!
//! An array of length `N` is scalarised: each element is its own local, named
//! `a[k]`. A read `a[i]` asserts `i < N` and selects the element with a chain
//! of [`Rvalue::Ite`]. A write `a[i] = v` assigns each element
//! `if i == k { v } else { old }`. Arrays are limited to [`MAX_ARRAY_LEN`]
//! elements, so the chain stays short.

use std::fmt::Display;

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{BinOp as SynBinOp, Expr, FnArg, Lit, Pat, PatIdent, ReturnType, Stmt, Token};

use crate::cfg::{
    BasicBlock, BinOp, BlockId, Body, Constant, IntTy, LocalDecl, LocalId, LocalKind, LoopEntry,
    Operand, Rvalue, Statement, Terminator, Ty, UnOp,
};

/// The longest array the lowering accepts.
pub const MAX_ARRAY_LEN: usize = 256;

/// What a name is bound to in a lexical scope.
#[derive(Clone)]
enum Slot {
    /// A scalar local.
    Scalar(LocalId),
    /// An array, as its elements in order.
    Array(Vec<LocalId>),
}

/// Lowers one free function to a CFG [`Body`].
///
/// # Errors
///
/// Returns a spanned error for generics, `self`, types other than integers and
/// `bool`, and for any construct outside the MVP subset.
pub fn lower_fn(item: &syn::ItemFn) -> syn::Result<Body> {
    lower_fn_with(item, &Contracts::default())
}

/// Like [`lower_fn`], but a call to a function in `contracts` is lowered
/// through that function's contract rather than rejected. See [`Contracts`].
///
/// # Errors
///
/// The same as [`lower_fn`].
pub fn lower_fn_with(item: &syn::ItemFn, contracts: &Contracts) -> syn::Result<Body> {
    lower_fn_in(item, contracts, None)
}

/// Lowers a function found by [`verifiable_fns`], so that `Self::name` calls
/// inside an associated function resolve to its own type.
///
/// # Errors
///
/// As [`lower_fn_with`].
pub fn lower_verifiable(func: &Verifiable, contracts: &Contracts) -> syn::Result<Body> {
    lower_fn_in(&func.item, contracts, func.self_type.as_deref())
}

/// Lowers `item`. `self_type` is the type named by `Self` in the function, when
/// it is an associated function.
fn lower_fn_in(
    item: &syn::ItemFn,
    contracts: &Contracts,
    self_type: Option<&str>,
) -> syn::Result<Body> {
    let sig = &item.sig;
    if let Some(token) = &sig.constness {
        return unsupported(token, "`const fn`");
    }
    if let Some(token) = &sig.asyncness {
        return unsupported(token, "`async fn`");
    }
    if let Some(token) = &sig.unsafety {
        return unsupported(token, "`unsafe fn`");
    }
    if let Some(abi) = &sig.abi {
        return unsupported(abi, "`extern` functions");
    }
    if !sig.generics.params.is_empty() {
        return unsupported(&sig.generics, "generic functions");
    }
    let ret_ty = match &sig.output {
        ReturnType::Default => None,
        ReturnType::Type(_, ty) => Some(parse_ty(ty)?),
    };

    let mut builder = Builder::new(contracts.clone());
    builder.line = line_of(sig.ident.span());
    builder.self_type = self_type.map(str::to_owned);
    let mut params = Vec::new();
    for input in &sig.inputs {
        let FnArg::Typed(pat_ty) = input else {
            return unsupported(input, "methods taking `self`");
        };
        let Pat::Ident(ident) = &*pat_ty.pat else {
            return unsupported(&*pat_ty.pat, "non-identifier parameter patterns");
        };
        if !is_plain_ident(ident) {
            return unsupported(ident, "`ref` and `@` parameter patterns");
        }
        let name = ident.ident.to_string();
        if let Some((elem, len)) = parse_array_ty(&pat_ty.ty)? {
            let mut elems = Vec::with_capacity(len);
            for k in 0..len {
                let id = builder.new_local(format!("{name}[{k}]"), Some(elem), LocalKind::Param);
                params.push(id);
                elems.push(id);
            }
            builder.bind_array(name, elems);
            continue;
        }
        let ty = parse_ty(&pat_ty.ty)?;
        let id = builder.new_local(name.clone(), Some(ty), LocalKind::Param);
        builder.bind(name, id);
        params.push(id);
    }

    let (requires, ensures) = contract_exprs(&item.attrs)?;
    builder.ret_ty = ret_ty;
    builder.snapshot_old(&ensures)?;
    builder.ensures = ensures;
    for req in &requires {
        builder.assume(req)?;
    }

    let value = builder.lower_block_value(&item.block)?;
    // A unit function has no return value, even if its tail expression yields one.
    let value = if ret_ty.is_some() { value } else { None };
    // The `ensures` checks belong to the tail expression, which is the last statement.
    if let Some(last) = item.block.stmts.last() {
        builder.line = line_of(last.span());
    }
    builder.finish_return(value)?;
    let mut body = builder.finish(sig.ident.to_string(), params, ret_ty);
    body.file = crate::source::source_file_of(&item.attrs);
    Ok(body)
}

/// The line a span starts on, or zero when span locations are unavailable.
fn line_of(span: proc_macro2::Span) -> u32 {
    u32::try_from(span.start().line).unwrap_or(0)
}

/// Collects the argument of each `old(..)` call in `tokens`. Nested
/// `old(..)` calls are left in the argument, where lowering rejects them.
///
/// # Errors
///
/// Returns an error when an `old(..)` argument does not parse as an
/// expression.
fn collect_old_args(tokens: TokenStream, out: &mut Vec<Expr>) -> syn::Result<()> {
    let mut iter = tokens.into_iter().peekable();
    while let Some(tree) = iter.next() {
        match tree {
            TokenTree::Ident(ident) if ident == "old" => {
                if let Some(TokenTree::Group(group)) = iter.peek() {
                    if group.delimiter() == Delimiter::Parenthesis {
                        out.push(syn::parse2(group.stream())?);
                        iter.next();
                    }
                }
            }
            TokenTree::Group(group) => collect_old_args(group.stream(), out)?,
            _ => {}
        }
    }
    Ok(())
}

/// Splits a loop body into its top-level `invariant!(..)` conditions and the
/// rest of the body, which is lowered on its own.
///
/// # Errors
///
/// Returns an error when an invariant's condition does not parse.
fn split_invariants(body: &syn::Block) -> syn::Result<(Vec<Expr>, syn::Block)> {
    let mut invariants = Vec::new();
    let mut rest = body.clone();
    rest.stmts.clear();
    for stmt in &body.stmts {
        let mac = match stmt {
            Stmt::Macro(stmt_mac) => Some(&stmt_mac.mac),
            Stmt::Expr(Expr::Macro(expr_mac), _) => Some(&expr_mac.mac),
            _ => None,
        };
        match mac {
            Some(mac) if mac.path.is_ident("invariant") => {
                invariants.push(mac.parse_body::<Expr>()?);
            }
            _ => rest.stmts.push(stmt.clone()),
        }
    }
    Ok((invariants, rest))
}

/// The contract of one function, as a call site needs it.
#[derive(Clone)]
pub struct FnContract {
    /// The parameters, in order, with their types.
    pub params: Vec<(String, Ty)>,
    /// The return type, or `None` for unit functions.
    pub ret_ty: Option<Ty>,
    /// The `requires` clauses. They may name only the parameters.
    pub requires: Vec<Expr>,
    /// The `ensures` clauses. They may name the parameters, `result`, and
    /// `old(param)`.
    pub ensures: Vec<Expr>,
}

/// The contracts that calls may use, keyed by function name.
///
/// Calls are matched by name, so a name defined more than once in the crate
/// is left out, and calls to it stay unsupported. A function is included only
/// when its parameters, return type and contract can be read, so the other
/// functions are left out as well.
#[derive(Clone, Default)]
pub struct Contracts {
    by_name: std::collections::BTreeMap<String, FnContract>,
}

impl Contracts {
    /// Collects the contracts of `items`, which are the contracted free
    /// functions of a crate (see [`contracted_fns`]).
    #[must_use]
    pub fn from_items(items: &[&syn::ItemFn]) -> Self {
        Self::from_named(items.iter().map(|item| (item.sig.ident.to_string(), *item)))
    }

    /// Collects the contracts of the functions in `fns`, keyed by the names
    /// their calls use (see [`verifiable_fns`]).
    #[must_use]
    pub fn from_verifiable(fns: &[Verifiable]) -> Self {
        Self::from_named(fns.iter().map(|f| (f.name.clone(), &f.item)))
    }

    /// Builds the table from `(call name, function)` pairs. A name given twice
    /// is dropped, so no call can use an ambiguous contract.
    fn from_named<'a>(named: impl Iterator<Item = (String, &'a syn::ItemFn)>) -> Self {
        let mut by_name = std::collections::BTreeMap::new();
        let mut duplicated = std::collections::BTreeSet::new();
        for (name, item) in named {
            if duplicated.contains(&name) {
                continue;
            }
            let Some(contract) = fn_contract(item) else {
                continue;
            };
            if by_name.insert(name.clone(), contract).is_some() {
                by_name.remove(&name);
                duplicated.insert(name);
            }
        }
        Self { by_name }
    }

    /// The contract of the function called `name`, if one is known.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&FnContract> {
        self.by_name.get(name)
    }
}

/// Reads the contract of `item`, or `None` when its signature or contract is
/// outside the subset.
fn fn_contract(item: &syn::ItemFn) -> Option<FnContract> {
    let sig = &item.sig;
    if !sig.generics.params.is_empty() || sig.asyncness.is_some() || sig.constness.is_some() {
        return None;
    }
    let ret_ty = match &sig.output {
        ReturnType::Default => None,
        ReturnType::Type(_, ty) => Some(parse_ty(ty).ok()?),
    };
    let mut params = Vec::new();
    for input in &sig.inputs {
        let FnArg::Typed(pat_ty) = input else {
            return None;
        };
        let Pat::Ident(ident) = &*pat_ty.pat else {
            return None;
        };
        if !is_plain_ident(ident) {
            return None;
        }
        params.push((ident.ident.to_string(), parse_ty(&pat_ty.ty).ok()?));
    }
    let (requires, ensures) = contract_exprs(&item.attrs).ok()?;
    Some(FnContract {
        params,
        ret_ty,
        requires,
        ensures,
    })
}

/// The `requires` and `ensures` expressions of an item, in source order.
///
/// # Errors
///
/// Returns a syntax error when a contract attribute is not one expression.
pub fn contract_exprs(attrs: &[syn::Attribute]) -> syn::Result<(Vec<Expr>, Vec<Expr>)> {
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    for attr in attrs {
        let Some(name) = attr.path().segments.last().map(|seg| seg.ident.to_string()) else {
            continue;
        };
        match name.as_str() {
            "requires" => requires.push(attr.parse_args::<Expr>()?),
            "ensures" => ensures.push(attr.parse_args::<Expr>()?),
            _ => {}
        }
    }
    Ok((requires, ensures))
}

/// Finds the functions in `items` (and in inline `mod` blocks) that carry
/// `#[requires]` or `#[ensures]`. Methods inside `impl` blocks are not
/// returned yet.
#[must_use]
pub fn contracted_fns(items: &[syn::Item]) -> Vec<&syn::ItemFn> {
    let mut out = Vec::new();
    collect_contracted(items, &mut out);
    out
}

/// A function the verifier checks, with the name that calls to it use: `max`
/// for a free function, and `Counter::bump` for an associated function of the
/// inherent `impl Counter`.
#[derive(Clone)]
pub struct Verifiable {
    /// The name calls use.
    pub name: String,
    /// The function, with its contract attributes.
    pub item: syn::ItemFn,
    /// The type of an associated function, which `Self` names in its body.
    pub self_type: Option<String>,
}

/// The contracted functions of `items`, free and associated, in source order.
///
/// Associated functions come from inherent `impl` blocks of a type named by a
/// plain path, without generics. Methods that take `self` are included too, so
/// that lowering reports them as unsupported rather than skipping them silently.
#[must_use]
pub fn verifiable_fns(items: &[syn::Item]) -> Vec<Verifiable> {
    let mut out = Vec::new();
    collect_verifiable(items, &mut out);
    out
}

fn collect_verifiable(items: &[syn::Item], out: &mut Vec<Verifiable>) {
    for item in items {
        match item {
            syn::Item::Fn(func) if has_contract_attr(&func.attrs) => out.push(Verifiable {
                name: func.sig.ident.to_string(),
                item: func.clone(),
                self_type: None,
            }),
            syn::Item::Impl(imp) if imp.trait_.is_none() && imp.generics.params.is_empty() => {
                let Some(type_name) = plain_type_name(&imp.self_ty) else {
                    continue;
                };
                for member in &imp.items {
                    if let syn::ImplItem::Fn(method) = member {
                        if has_contract_attr(&method.attrs) {
                            out.push(Verifiable {
                                name: format!("{type_name}::{}", method.sig.ident),
                                item: method_as_fn(method),
                                self_type: Some(type_name.clone()),
                            });
                        }
                    }
                }
            }
            syn::Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    collect_verifiable(inner, out);
                }
            }
            _ => {}
        }
    }
}

/// The last segment of a type path with no generic arguments, such as `Counter`.
fn plain_type_name(ty: &syn::Type) -> Option<String> {
    let syn::Type::Path(type_path) = ty else {
        return None;
    };
    if type_path.qself.is_some() {
        return None;
    }
    let segment = type_path.path.segments.last()?;
    if !segment.arguments.is_empty() {
        return None;
    }
    Some(segment.ident.to_string())
}

/// An associated function as a free function, so that it lowers the same way.
fn method_as_fn(method: &syn::ImplItemFn) -> syn::ItemFn {
    syn::ItemFn {
        attrs: method.attrs.clone(),
        vis: method.vis.clone(),
        sig: method.sig.clone(),
        block: Box::new(method.block.clone()),
    }
}

fn collect_contracted<'a>(items: &'a [syn::Item], out: &mut Vec<&'a syn::ItemFn>) {
    for item in items {
        match item {
            syn::Item::Fn(func) if has_contract_attr(&func.attrs) => out.push(func),
            syn::Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    collect_contracted(inner, out);
                }
            }
            _ => {}
        }
    }
}

fn has_contract_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path()
            .segments
            .last()
            .is_some_and(|seg| seg.ident == "requires" || seg.ident == "ensures")
    })
}

fn err(node: &impl Spanned, message: impl Display) -> syn::Error {
    syn::Error::new(node.span(), message)
}

fn unsupported<T>(node: &impl Spanned, what: impl Display) -> syn::Result<T> {
    Err(err(
        node,
        format!("{what} is not supported in the MVP subset"),
    ))
}

fn is_plain_ident(ident: &PatIdent) -> bool {
    ident.by_ref.is_none() && ident.subpat.is_none()
}

/// A `match` arm that is a bare identifier binds the scrutinee. Constants are
/// not supported, and Rust reads an uppercase name as a constant pattern, so
/// such a name is rejected rather than read as a binding.
fn check_binding_ident(ident: &PatIdent) -> syn::Result<()> {
    if !is_plain_ident(ident) {
        return unsupported(ident, "`ref` and `@` patterns");
    }
    if ident.ident.to_string().starts_with(char::is_uppercase) {
        return unsupported(ident, "constant patterns");
    }
    Ok(())
}

/// The message arguments of an `assert!`-style macro, after the condition.
/// Only a plain string literal is supported, since format arguments would
/// need their own lowering.
fn message_is_literal(rest: &[Expr]) -> bool {
    match rest {
        [] => true,
        [Expr::Lit(lit)] => matches!(lit.lit, Lit::Str(_)),
        _ => false,
    }
}

fn local_name(path: &syn::ExprPath) -> Option<String> {
    if path.qself.is_some() {
        return None;
    }
    path.path.get_ident().map(ToString::to_string)
}

/// The name of a call path such as `max` or `Counter::bump`: its segments
/// joined by `::`. Segments with generic arguments are not names.
fn path_name(path: &syn::ExprPath) -> Option<String> {
    if path.qself.is_some() {
        return None;
    }
    let mut names = Vec::new();
    for segment in &path.path.segments {
        if !segment.arguments.is_empty() {
            return None;
        }
        names.push(segment.ident.to_string());
    }
    Some(names.join("::"))
}

fn parse_ty(ty: &syn::Type) -> syn::Result<Ty> {
    if let syn::Type::Path(syn::TypePath {
        qself: None, path, ..
    }) = ty
    {
        if let Some(ident) = path.get_ident() {
            let name = ident.to_string();
            if name == "bool" {
                return Ok(Ty::Bool);
            }
            if let Some(int) = IntTy::from_name(&name) {
                return Ok(Ty::Int(int));
            }
        }
    }
    unsupported(ty, "this type (only integers and `bool` are supported)")
}

/// `[T; N]`: the element type and the length. `None` for any other type.
fn parse_array_ty(ty: &syn::Type) -> syn::Result<Option<(Ty, usize)>> {
    let syn::Type::Array(array) = ty else {
        return Ok(None);
    };
    let elem = parse_ty(&array.elem)?;
    Ok(Some((elem, array_len(&array.len)?)))
}

/// The source text of an indexing expression `a[i]`, for messages.
fn index_text(index: &syn::ExprIndex) -> String {
    format!(
        "{}[{}]",
        index.expr.to_token_stream(),
        index.index.to_token_stream()
    )
}

/// The length written as an integer literal, checked against the limits.
fn array_len(expr: &Expr) -> syn::Result<usize> {
    let Expr::Lit(lit) = expr else {
        return unsupported(expr, "array lengths other than integer literals");
    };
    let Lit::Int(int) = &lit.lit else {
        return unsupported(expr, "array lengths other than integer literals");
    };
    let len = int.base10_parse::<usize>()?;
    if len == 0 {
        return Err(err(expr, "zero-length arrays are not supported"));
    }
    if len > MAX_ARRAY_LEN {
        return Err(err(
            expr,
            format!("arrays longer than {MAX_ARRAY_LEN} elements are not supported"),
        ));
    }
    Ok(len)
}

/// The constant `value` of type `usize`, as an index operand.
fn usize_const(value: usize) -> Operand {
    Operand::Const(Constant::Int {
        value: value as u128,
        ty: Some(IntTy::Usize),
    })
}

fn plain_binop(op: &SynBinOp) -> Option<BinOp> {
    Some(match op {
        SynBinOp::Add(_) => BinOp::Add,
        SynBinOp::Sub(_) => BinOp::Sub,
        SynBinOp::Mul(_) => BinOp::Mul,
        SynBinOp::Div(_) => BinOp::Div,
        SynBinOp::Rem(_) => BinOp::Rem,
        SynBinOp::BitAnd(_) => BinOp::BitAnd,
        SynBinOp::BitOr(_) => BinOp::BitOr,
        SynBinOp::BitXor(_) => BinOp::BitXor,
        SynBinOp::Shl(_) => BinOp::Shl,
        SynBinOp::Shr(_) => BinOp::Shr,
        SynBinOp::Eq(_) => BinOp::Eq,
        SynBinOp::Ne(_) => BinOp::Ne,
        SynBinOp::Lt(_) => BinOp::Lt,
        SynBinOp::Le(_) => BinOp::Le,
        SynBinOp::Gt(_) => BinOp::Gt,
        SynBinOp::Ge(_) => BinOp::Ge,
        _ => return None,
    })
}

fn compound_binop(op: &SynBinOp) -> Option<BinOp> {
    Some(match op {
        SynBinOp::AddAssign(_) => BinOp::Add,
        SynBinOp::SubAssign(_) => BinOp::Sub,
        SynBinOp::MulAssign(_) => BinOp::Mul,
        SynBinOp::DivAssign(_) => BinOp::Div,
        SynBinOp::RemAssign(_) => BinOp::Rem,
        SynBinOp::BitAndAssign(_) => BinOp::BitAnd,
        SynBinOp::BitOrAssign(_) => BinOp::BitOr,
        SynBinOp::BitXorAssign(_) => BinOp::BitXor,
        SynBinOp::ShlAssign(_) => BinOp::Shl,
        SynBinOp::ShrAssign(_) => BinOp::Shr,
        _ => return None,
    })
}

/// Mutable state while one function is lowered.
struct Builder {
    locals: Vec<LocalDecl>,
    blocks: Vec<PendingBlock>,
    cur: BlockId,
    scopes: Vec<Vec<(String, Slot)>>,
    /// The enclosing loops, innermost last.
    loops: Vec<LoopCtx>,
    /// The return type, which `result` in an `ensures` clause has.
    ret_ty: Option<Ty>,
    /// The `ensures` clauses, checked at every return point.
    ensures: Vec<Expr>,
    /// The inductive-step entry of each loop lowered so far.
    loop_entries: Vec<LoopEntry>,
    /// Whether some loop was lowered inside another loop.
    nested_loops: bool,
    /// The value of each `old(..)` argument at entry, keyed by its source text.
    old_snapshots: Vec<(String, LocalId)>,
    /// The functions whose contracts may be used at call sites.
    contracts: Contracts,
    /// The source line of the statement being lowered, or zero.
    line: u32,
    /// The type that `Self` names, in an associated function.
    self_type: Option<String>,
    /// The names whose contracts were assumed, in order of first use.
    assumed_callees: Vec<String>,
}

/// Jump targets of one enclosing loop.
#[derive(Clone, Copy)]
struct LoopCtx {
    /// Target of `continue`. For `for` loops this is the latch, not the header.
    continue_bb: BlockId,
    /// Target of `break`.
    exit: BlockId,
    /// Whether a `break` has targeted `exit`.
    broke: bool,
}

#[derive(Default)]
struct PendingBlock {
    stmts: Vec<Statement>,
    /// The source line of each statement in `stmts`.
    lines: Vec<u32>,
    term: Option<Terminator>,
}

impl Builder {
    fn new(contracts: Contracts) -> Self {
        let mut builder = Self {
            contracts,
            line: 0,
            self_type: None,
            assumed_callees: Vec::new(),
            locals: Vec::new(),
            blocks: Vec::new(),
            cur: BlockId(0),
            scopes: vec![Vec::new()],
            loops: Vec::new(),
            ret_ty: None,
            ensures: Vec::new(),
            loop_entries: Vec::new(),
            nested_loops: false,
            old_snapshots: Vec::new(),
        };
        builder.new_block(); // the entry block, BlockId(0)
        builder
    }

    fn finish(self, name: String, params: Vec<LocalId>, ret_ty: Option<Ty>) -> Body {
        let mut lines = Vec::with_capacity(self.blocks.len());
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                lines.push(block.lines);
                BasicBlock {
                    stmts: block.stmts,
                    term: block.term.unwrap_or(Terminator::Unreachable),
                }
            })
            .collect();
        // The inductive step is offered only for a single, non-nested loop.
        let loop_entry = match self.loop_entries.as_slice() {
            [only] if !self.nested_loops => Some(*only),
            _ => None,
        };
        Body {
            name,
            params,
            ret_ty,
            locals: self.locals,
            blocks,
            loop_entry,
            assumed_callees: self.assumed_callees,
            lines,
            file: None,
        }
    }

    fn new_block(&mut self) -> BlockId {
        self.blocks.push(PendingBlock::default());
        BlockId(self.blocks.len() - 1)
    }

    fn new_local(&mut self, name: String, ty: Option<Ty>, kind: LocalKind) -> LocalId {
        self.locals.push(LocalDecl { name, ty, kind });
        LocalId(self.locals.len() - 1)
    }

    fn temp(&mut self, ty: Option<Ty>) -> LocalId {
        let name = format!("_t{}", self.locals.len());
        self.new_local(name, ty, LocalKind::Temp)
    }

    fn emit(&mut self, stmt: Statement) {
        let block = &mut self.blocks[self.cur.0];
        block.stmts.push(stmt);
        block.lines.push(self.line);
    }

    fn assign_temp(&mut self, rvalue: Rvalue, ty: Option<Ty>) -> LocalId {
        let dst = self.temp(ty);
        self.emit(Statement::Assign { dst, rvalue });
        dst
    }

    fn terminate(&mut self, term: Terminator) {
        let block = &mut self.blocks[self.cur.0];
        debug_assert!(block.term.is_none(), "block terminated twice");
        block.term = Some(term);
    }

    fn goto(&mut self, target: BlockId) {
        self.terminate(Terminator::Goto(target));
    }

    fn switch_to(&mut self, bb: BlockId) {
        self.cur = bb;
    }

    /// Copies the value of every `old(..)` argument in `ensures` at entry, so
    /// that `old(..)` can later refer to the copy after the body changes it.
    fn snapshot_old(&mut self, ensures: &[Expr]) -> syn::Result<()> {
        let mut args = Vec::new();
        for expr in ensures {
            collect_old_args(expr.to_token_stream(), &mut args)?;
        }
        for arg in args {
            let key = arg.to_token_stream().to_string();
            if self.old_snapshots.iter().any(|(known, _)| *known == key) {
                continue;
            }
            let value = self.lower_value(&arg)?;
            let copy = self.temp(None);
            self.emit(Statement::Assign {
                dst: copy,
                rvalue: Rvalue::Use(value),
            });
            self.old_snapshots.push((key, copy));
        }
        Ok(())
    }

    /// Builds the inductive-step entry for a loop with header `header`. The
    /// entry assumes each invariant and jumps to the header. The real
    /// execution never reaches it. The current block is left unchanged.
    fn loop_entry_block(&mut self, header: BlockId, invariants: &[Expr]) -> syn::Result<BlockId> {
        if !self.loops.is_empty() {
            self.nested_loops = true;
        }
        let saved = self.cur;
        let entry = self.new_block();
        self.switch_to(entry);
        for inv in invariants {
            self.assume(inv)?;
        }
        self.goto(header);
        self.switch_to(saved);
        self.loop_entries.push(LoopEntry { header, entry });
        Ok(entry)
    }

    /// Asserts each invariant at the current point, which is a loop header.
    fn assert_invariants(&mut self, invariants: &[Expr]) -> syn::Result<()> {
        for inv in invariants {
            let cond = self.lower_value(inv)?;
            self.emit(Statement::Assert {
                cond,
                text: format!("invariant {}", inv.to_token_stream()),
            });
        }
        Ok(())
    }

    /// Assumes `expr` holds. The path where it fails is `Infeasible`, which is
    /// not a failure. Lowering continues on the path where it holds.
    fn assume(&mut self, expr: &Expr) -> syn::Result<()> {
        let cond = self.lower_value(expr)?;
        let holds = self.new_block();
        let excluded = self.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then_bb: holds,
            else_bb: excluded,
        });
        self.blocks[excluded.0].term = Some(Terminator::Infeasible);
        self.switch_to(holds);
        Ok(())
    }

    /// Returns `value` from the current point. Each `ensures` clause is
    /// asserted first, with `result` bound to the value.
    fn finish_return(&mut self, value: Option<Operand>) -> syn::Result<()> {
        if self.ensures.is_empty() {
            self.terminate(Terminator::Return(value));
            return Ok(());
        }
        let ensures = self.ensures.clone();
        self.push_scope();
        if let (Some(op), Some(ty)) = (value, self.ret_ty) {
            let result = self.new_local("result".to_owned(), Some(ty), LocalKind::User);
            self.emit(Statement::Assign {
                dst: result,
                rvalue: Rvalue::Use(op),
            });
            self.bind("result".to_owned(), result);
        }
        for expr in &ensures {
            let cond = self.lower_value(expr)?;
            self.emit(Statement::Assert {
                cond,
                text: format!("ensures {}", expr.to_token_stream()),
            });
        }
        self.pop_scope();
        self.terminate(Terminator::Return(value));
        Ok(())
    }

    /// After a `return`, code that follows is unreachable. It goes into a
    /// fresh block with no predecessors.
    fn switch_to_dead_block(&mut self) {
        let dead = self.new_block();
        self.switch_to(dead);
    }

    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind(&mut self, name: String, id: LocalId) {
        self.bind_slot(name, Slot::Scalar(id));
    }

    fn bind_array(&mut self, name: String, elems: Vec<LocalId>) {
        self.bind_slot(name, Slot::Array(elems));
    }

    fn bind_slot(&mut self, name: String, slot: Slot) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.push((name, slot));
        }
    }

    /// What `name` is bound to in the innermost scope that binds it.
    fn lookup_entry(&self, name: &str) -> Option<Slot> {
        self.scopes
            .iter()
            .rev()
            .flat_map(|scope| scope.iter().rev())
            .find(|entry| entry.0 == name)
            .map(|entry| entry.1.clone())
    }

    /// The scalar local `name` is bound to, if it is a scalar.
    fn lookup(&self, name: &str) -> Option<LocalId> {
        match self.lookup_entry(name)? {
            Slot::Scalar(id) => Some(id),
            Slot::Array(_) => None,
        }
    }

    /// The elements of the local array `expr`, which must be a plain name.
    fn array_base(&self, expr: &Expr) -> syn::Result<Vec<LocalId>> {
        if let Expr::Path(path) = expr {
            if let Some(Slot::Array(elems)) = local_name(path).and_then(|n| self.lookup_entry(&n)) {
                return Ok(elems);
            }
        }
        unsupported(expr, "indexing other than a local array")
    }

    /// Asserts that `index < len`. `text` describes the access in messages.
    fn assert_in_bounds(&mut self, index: Operand, len: usize, text: &str) {
        let cond = self.assign_temp(
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: index,
                rhs: usize_const(len),
            },
            Some(Ty::Bool),
        );
        self.emit(Statement::Assert {
            cond: Operand::Local(cond),
            text: format!("{text} index in bounds, length {len}"),
        });
    }

    /// `elems[index]`, after the bounds check.
    fn read_elem(&mut self, elems: &[LocalId], index: Operand, text: &str) -> Operand {
        self.assert_in_bounds(index, elems.len(), text);
        let mut acc = Operand::Local(elems[0]);
        for (k, elem) in elems.iter().enumerate().skip(1) {
            let is_k = self.assign_temp(
                Rvalue::Binary {
                    op: BinOp::Eq,
                    lhs: index,
                    rhs: usize_const(k),
                },
                Some(Ty::Bool),
            );
            acc = Operand::Local(self.assign_temp(
                Rvalue::Ite {
                    cond: Operand::Local(is_k),
                    then: Operand::Local(*elem),
                    els: acc,
                },
                None,
            ));
        }
        acc
    }

    /// `elems[index] = value`, after the bounds check. Each element keeps its
    /// old value unless `index` names it.
    fn write_elem(&mut self, elems: &[LocalId], index: Operand, value: Operand, text: &str) {
        self.assert_in_bounds(index, elems.len(), text);
        for (k, elem) in elems.iter().enumerate() {
            let is_k = self.assign_temp(
                Rvalue::Binary {
                    op: BinOp::Eq,
                    lhs: index,
                    rhs: usize_const(k),
                },
                Some(Ty::Bool),
            );
            self.emit(Statement::Assign {
                dst: *elem,
                rvalue: Rvalue::Ite {
                    cond: Operand::Local(is_k),
                    then: value,
                    els: Operand::Local(*elem),
                },
            });
        }
    }

    /// Lowers a block. Its tail expression, if any, is the block's value.
    fn lower_block_value(&mut self, block: &syn::Block) -> syn::Result<Option<Operand>> {
        self.push_scope();
        let outer_line = self.line;
        let mut value = None;
        let last = block.stmts.len().saturating_sub(1);
        for (i, stmt) in block.stmts.iter().enumerate() {
            self.line = line_of(stmt.span());
            match stmt {
                Stmt::Local(local) => self.lower_let(local)?,
                Stmt::Expr(expr, None) if i == last => value = self.lower_expr(expr)?,
                Stmt::Expr(expr, _) => {
                    self.lower_expr(expr)?;
                }
                Stmt::Macro(stmt_mac) => self.lower_macro(&stmt_mac.mac)?,
                Stmt::Item(item) => return unsupported(item, "items inside function bodies"),
            }
        }
        self.line = outer_line;
        self.pop_scope();
        Ok(value)
    }

    fn lower_let(&mut self, local: &syn::Local) -> syn::Result<()> {
        let (pat, declared) = match &local.pat {
            Pat::Type(pat_ty) => (&*pat_ty.pat, Some(&*pat_ty.ty)),
            other => (other, None),
        };
        let array = match declared {
            Some(ty) => parse_array_ty(ty)?,
            None => None,
        };
        let ty = match (declared, array) {
            (Some(ty), None) => Some(parse_ty(ty)?),
            _ => None,
        };
        let Some(init) = &local.init else {
            return unsupported(local, "`let` without an initializer");
        };
        if init.diverge.is_some() {
            return unsupported(local, "`let ... else`");
        }
        if let Some(elems) = self.lower_array_elems(&init.expr, array.map(|(_, n)| n))? {
            return self.bind_array_let(pat, elems, array.map(|(elem, _)| elem));
        }
        if array.is_some() {
            return unsupported(
                &init.expr,
                "an initializer that is not an array of the declared length",
            );
        }
        let value = self.lower_value(&init.expr)?;
        match pat {
            Pat::Wild(_) => {}
            Pat::Ident(ident) if is_plain_ident(ident) => {
                let name = ident.ident.to_string();
                let id = self.new_local(name.clone(), ty, LocalKind::User);
                self.emit(Statement::Assign {
                    dst: id,
                    rvalue: Rvalue::Use(value),
                });
                self.bind(name, id);
            }
            other => return unsupported(other, "this `let` pattern"),
        }
        Ok(())
    }

    /// Binds the elements of an array `let` as the array `pat`.
    fn bind_array_let(
        &mut self,
        pat: &Pat,
        elems: Vec<Operand>,
        elem_ty: Option<Ty>,
    ) -> syn::Result<()> {
        match pat {
            Pat::Wild(_) => Ok(()),
            Pat::Ident(ident) if is_plain_ident(ident) => {
                let name = ident.ident.to_string();
                let mut ids = Vec::with_capacity(elems.len());
                for (k, value) in elems.into_iter().enumerate() {
                    let id = self.new_local(format!("{name}[{k}]"), elem_ty, LocalKind::User);
                    self.emit(Statement::Assign {
                        dst: id,
                        rvalue: Rvalue::Use(value),
                    });
                    ids.push(id);
                }
                self.bind_array(name, ids);
                Ok(())
            }
            other => unsupported(other, "this `let` pattern"),
        }
    }

    /// The element operands of an array-valued expression: an array literal,
    /// `[e; N]`, or a local array. `Ok(None)` when `expr` is not array-valued.
    /// `want` is the length the context requires, if any. The elements are
    /// evaluated here, in order.
    fn lower_array_elems(
        &mut self,
        expr: &Expr,
        want: Option<usize>,
    ) -> syn::Result<Option<Vec<Operand>>> {
        let elems = match expr {
            Expr::Paren(paren) => return self.lower_array_elems(&paren.expr, want),
            Expr::Group(group) => return self.lower_array_elems(&group.expr, want),
            Expr::Array(array) => array
                .elems
                .iter()
                .map(|elem| self.lower_value(elem))
                .collect::<syn::Result<Vec<_>>>()?,
            Expr::Repeat(repeat) => {
                let len = array_len(&repeat.len)?;
                let value = self.lower_value(&repeat.expr)?;
                vec![value; len]
            }
            Expr::Path(path) => {
                let Some(Slot::Array(ids)) = local_name(path).and_then(|n| self.lookup_entry(&n))
                else {
                    return Ok(None);
                };
                ids.into_iter().map(Operand::Local).collect()
            }
            _ => return Ok(None),
        };
        if elems.is_empty() {
            return Err(err(expr, "zero-length arrays are not supported"));
        }
        if elems.len() > MAX_ARRAY_LEN {
            return Err(err(
                expr,
                format!("arrays longer than {MAX_ARRAY_LEN} elements are not supported"),
            ));
        }
        if let Some(want) = want {
            if elems.len() != want {
                return Err(err(
                    expr,
                    format!("expected an array of length {want}, found {}", elems.len()),
                ));
            }
        }
        Ok(Some(elems))
    }

    /// Lowers an expression that must produce a value.
    fn lower_value(&mut self, expr: &Expr) -> syn::Result<Operand> {
        self.lower_expr(expr)?
            .ok_or_else(|| err(expr, "this expression has no value"))
    }

    /// Lowers an expression. Returns `None` for unit-valued expressions.
    fn lower_expr(&mut self, expr: &Expr) -> syn::Result<Option<Operand>> {
        match expr {
            Expr::Lit(lit) => match &lit.lit {
                Lit::Int(int) => {
                    let value = int.base10_parse::<u128>().map_err(|_| {
                        err(
                            int,
                            "only decimal integer literals that fit in u128 are supported",
                        )
                    })?;
                    let ty = match int.suffix() {
                        "" => None,
                        suffix => Some(
                            IntTy::from_name(suffix)
                                .ok_or_else(|| err(int, "unsupported literal suffix"))?,
                        ),
                    };
                    Ok(Some(Operand::Const(Constant::Int { value, ty })))
                }
                Lit::Bool(boolean) => Ok(Some(Operand::Const(Constant::Bool(boolean.value)))),
                other => unsupported(other, "literals other than integers and `bool`"),
            },
            Expr::Paren(paren) => self.lower_expr(&paren.expr),
            Expr::Group(group) => self.lower_expr(&group.expr),
            Expr::Path(path) => match local_name(path) {
                Some(name) => match self.lookup_entry(&name) {
                    Some(Slot::Scalar(id)) => Ok(Some(Operand::Local(id))),
                    Some(Slot::Array(_)) => unsupported(
                        path,
                        "an array used as a value (only indexing, `.len()`, and `let` or assignment from an array are supported)",
                    ),
                    None => Err(err(
                        path,
                        format!(
                            "unknown name `{name}`: constants and paths are not supported in the MVP subset"
                        ),
                    )),
                },
                None => unsupported(path, "paths other than local variables"),
            },
            Expr::Unary(unary) => {
                let op = match unary.op {
                    syn::UnOp::Neg(_) => UnOp::Neg,
                    syn::UnOp::Not(_) => UnOp::Not,
                    syn::UnOp::Deref(_) => return unsupported(&unary.op, "dereferencing"),
                    _ => return unsupported(&unary.op, "this unary operator"),
                };
                let arg = self.lower_value(&unary.expr)?;
                Ok(Some(Operand::Local(
                    self.assign_temp(Rvalue::Unary { op, arg }, None),
                )))
            }
            Expr::Binary(bin) => self.lower_binary(bin),
            Expr::Assign(assign) => {
                self.lower_assign(assign)?;
                Ok(None)
            }
            Expr::If(if_expr) => self.lower_if(if_expr),
            Expr::Block(block) => {
                if block.label.is_some() {
                    return unsupported(block, "labeled blocks");
                }
                self.lower_block_value(&block.block)
            }
            Expr::While(while_expr) => {
                if while_expr.label.is_some() {
                    return unsupported(while_expr, "labeled loops");
                }
                self.lower_while(while_expr)
            }
            Expr::ForLoop(for_expr) => self.lower_for(for_expr),
            Expr::Return(ret) => {
                let value = match &ret.expr {
                    Some(expr) => self.lower_expr(expr)?,
                    None => None,
                };
                self.finish_return(value)?;
                self.switch_to_dead_block();
                Ok(None)
            }
            Expr::Call(call) => self.lower_call(call),
            Expr::MethodCall(method) => self.lower_method(method),
            Expr::Macro(mac) => {
                self.lower_macro(&mac.mac)?;
                Ok(None)
            }
            Expr::Loop(loop_expr) => self.lower_loop(loop_expr),
            Expr::Match(match_expr) => self.lower_match(match_expr),
            Expr::Break(brk) => self.lower_break(brk),
            Expr::Continue(cont) => self.lower_continue(cont),
            Expr::Let(_) => unsupported(expr, "`if let` and `while let`"),
            Expr::Cast(cast) => self.lower_cast(cast),
            Expr::Index(index) => self.lower_index(index).map(Some),
            Expr::Array(_) | Expr::Repeat(_) => {
                unsupported(expr, "an array expression outside `let` and assignment")
            }
            Expr::Field(_) => unsupported(expr, "field access"),
            Expr::Closure(_) => unsupported(expr, "closures"),
            Expr::Range(_) => unsupported(expr, "ranges outside `for` loops"),
            _ => unsupported(expr, "this expression form"),
        }
    }

    /// `a[i]` as a value.
    fn lower_index(&mut self, index: &syn::ExprIndex) -> syn::Result<Operand> {
        let elems = self.array_base(&index.expr)?;
        let i = self.lower_value(&index.index)?;
        Ok(self.read_elem(&elems, i, &index_text(index)))
    }

    /// `place = value`. A whole-array assignment copies each element.
    fn lower_assign(&mut self, assign: &syn::ExprAssign) -> syn::Result<()> {
        if let Expr::Index(index) = &*assign.left {
            let value = self.lower_value(&assign.right)?;
            let elems = self.array_base(&index.expr)?;
            let i = self.lower_value(&index.index)?;
            let text = index_text(index);
            self.write_elem(&elems, i, value, &text);
            return Ok(());
        }
        if let Expr::Path(path) = &*assign.left {
            if let Some(Slot::Array(dst)) = local_name(path).and_then(|n| self.lookup_entry(&n)) {
                let Some(src) = self.lower_array_elems(&assign.right, Some(dst.len()))? else {
                    return unsupported(
                        &assign.right,
                        "an assignment to an array from a non-array",
                    );
                };
                // Copy the source first, so that `a = [a[1], a[0]]` reads the old values.
                let temps: Vec<LocalId> = src
                    .into_iter()
                    .map(|value| self.assign_temp(Rvalue::Use(value), None))
                    .collect();
                for (dst, tmp) in dst.into_iter().zip(temps) {
                    self.emit(Statement::Assign {
                        dst,
                        rvalue: Rvalue::Use(Operand::Local(tmp)),
                    });
                }
                return Ok(());
            }
        }
        let dst = self.lower_place(&assign.left)?;
        let value = self.lower_value(&assign.right)?;
        self.emit(Statement::Assign {
            dst,
            rvalue: Rvalue::Use(value),
        });
        Ok(())
    }

    fn lower_place(&self, expr: &Expr) -> syn::Result<LocalId> {
        if let Expr::Path(path) = expr {
            if let Some(id) = local_name(path).and_then(|name| self.lookup(&name)) {
                return Ok(id);
            }
        }
        unsupported(expr, "assignment to this place (only local variables)")
    }

    fn lower_binary(&mut self, bin: &syn::ExprBinary) -> syn::Result<Option<Operand>> {
        if let (Expr::Index(index), Some(bin_op)) = (&*bin.left, compound_binop(&bin.op)) {
            // `a[i] op= v` reads the element, applies `op`, and writes it back.
            let elems = self.array_base(&index.expr)?;
            let i = self.lower_value(&index.index)?;
            let rhs = self.lower_value(&bin.right)?;
            let text = index_text(index);
            let current = self.read_elem(&elems, i, &text);
            let updated = self.assign_temp(
                Rvalue::Binary {
                    op: bin_op,
                    lhs: current,
                    rhs,
                },
                None,
            );
            self.write_elem(&elems, i, Operand::Local(updated), &text);
            return Ok(None);
        }
        match &bin.op {
            SynBinOp::And(_) => self.lower_short_circuit(bin, true),
            SynBinOp::Or(_) => self.lower_short_circuit(bin, false),
            op => {
                if let Some(bin_op) = plain_binop(op) {
                    let lhs = self.lower_value(&bin.left)?;
                    let rhs = self.lower_value(&bin.right)?;
                    let ty = bin_op.is_comparison().then_some(Ty::Bool);
                    let rvalue = Rvalue::Binary {
                        op: bin_op,
                        lhs,
                        rhs,
                    };
                    Ok(Some(Operand::Local(self.assign_temp(rvalue, ty))))
                } else if let Some(bin_op) = compound_binop(op) {
                    let dst = self.lower_place(&bin.left)?;
                    let rhs = self.lower_value(&bin.right)?;
                    let rvalue = Rvalue::Binary {
                        op: bin_op,
                        lhs: Operand::Local(dst),
                        rhs,
                    };
                    self.emit(Statement::Assign { dst, rvalue });
                    Ok(None)
                } else {
                    unsupported(op, "this operator")
                }
            }
        }
    }

    /// `a && b` (when `is_and`) or `a || b`, lowered to control flow so that
    /// `b` runs only when needed.
    fn lower_short_circuit(
        &mut self,
        bin: &syn::ExprBinary,
        is_and: bool,
    ) -> syn::Result<Option<Operand>> {
        let lhs = self.lower_value(&bin.left)?;
        let result = self.temp(Some(Ty::Bool));
        self.emit(Statement::Assign {
            dst: result,
            rvalue: Rvalue::Use(lhs),
        });
        let rhs_bb = self.new_block();
        let join = self.new_block();
        let (then_bb, else_bb) = if is_and {
            (rhs_bb, join)
        } else {
            (join, rhs_bb)
        };
        self.terminate(Terminator::Branch {
            cond: Operand::Local(result),
            then_bb,
            else_bb,
        });
        self.switch_to(rhs_bb);
        let rhs = self.lower_value(&bin.right)?;
        self.emit(Statement::Assign {
            dst: result,
            rvalue: Rvalue::Use(rhs),
        });
        self.goto(join);
        self.switch_to(join);
        Ok(Some(Operand::Local(result)))
    }

    fn lower_if(&mut self, if_expr: &syn::ExprIf) -> syn::Result<Option<Operand>> {
        let cond = self.lower_value(&if_expr.cond)?;
        let then_bb = self.new_block();
        let else_bb = self.new_block();
        let join = self.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then_bb,
            else_bb,
        });
        let result = self.temp(None);
        let mut has_value = false;

        self.switch_to(then_bb);
        if let Some(value) = self.lower_block_value(&if_expr.then_branch)? {
            self.emit(Statement::Assign {
                dst: result,
                rvalue: Rvalue::Use(value),
            });
            has_value = true;
        }
        self.goto(join);

        self.switch_to(else_bb);
        if let Some((_, else_expr)) = &if_expr.else_branch {
            if let Some(value) = self.lower_expr(else_expr)? {
                self.emit(Statement::Assign {
                    dst: result,
                    rvalue: Rvalue::Use(value),
                });
                has_value = true;
            }
        }
        self.goto(join);

        self.switch_to(join);
        // A branch that returns has no value. The other branch's type applies.
        Ok((if_expr.else_branch.is_some() && has_value).then_some(Operand::Local(result)))
    }

    /// `expr as T`. Only integer and `bool` targets pass `parse_ty`.
    fn lower_cast(&mut self, cast: &syn::ExprCast) -> syn::Result<Option<Operand>> {
        let to = parse_ty(&cast.ty)?;
        let arg = self.lower_value(&cast.expr)?;
        Ok(Some(Operand::Local(
            self.assign_temp(Rvalue::Cast { arg, to }, Some(to)),
        )))
    }

    /// `break` jumps to the innermost loop's exit and marks that it was used.
    fn lower_break(&mut self, brk: &syn::ExprBreak) -> syn::Result<Option<Operand>> {
        if brk.label.is_some() {
            return unsupported(brk, "labeled `break`");
        }
        if brk.expr.is_some() {
            return unsupported(brk, "`break` with a value");
        }
        let exit = match self.loops.last_mut() {
            Some(ctx) => {
                ctx.broke = true;
                ctx.exit
            }
            None => return Err(err(brk, "`break` outside of a loop")),
        };
        self.goto(exit);
        self.switch_to_dead_block();
        Ok(None)
    }

    /// `continue` jumps to the innermost loop's continue target.
    fn lower_continue(&mut self, cont: &syn::ExprContinue) -> syn::Result<Option<Operand>> {
        if cont.label.is_some() {
            return unsupported(cont, "labeled `continue`");
        }
        let target = match self.loops.last() {
            Some(ctx) => ctx.continue_bb,
            None => return Err(err(cont, "`continue` outside of a loop")),
        };
        self.goto(target);
        self.switch_to_dead_block();
        Ok(None)
    }

    /// Lowers a loop body with `ctx` as the innermost loop. Returns the context
    /// as it stood at the end, so the caller can see whether `break` was used.
    fn lower_loop_body(&mut self, ctx: LoopCtx, body: &syn::Block) -> syn::Result<LoopCtx> {
        self.loops.push(ctx);
        let lowered = self.lower_block_value(body);
        let ctx = self.loops.pop().expect("the loop context was pushed above");
        lowered.map(|_| ctx)
    }

    fn lower_while(&mut self, while_expr: &syn::ExprWhile) -> syn::Result<Option<Operand>> {
        if while_expr.label.is_some() {
            return unsupported(while_expr, "labeled loops");
        }
        let (invariants, loop_body) = split_invariants(&while_expr.body)?;
        let header = self.new_block();
        self.goto(header);
        self.switch_to(header);
        self.assert_invariants(&invariants)?;
        let cond = self.lower_value(&while_expr.cond)?;
        let body = self.new_block();
        let exit = self.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then_bb: body,
            else_bb: exit,
        });

        self.switch_to(body);
        let ctx = LoopCtx {
            continue_bb: header,
            exit,
            broke: false,
        };
        self.lower_loop_body(ctx, &loop_body)?;
        self.goto(header);
        self.loop_entry_block(header, &invariants)?;

        self.switch_to(exit);
        Ok(None)
    }

    /// `loop { .. }`. Only unit-valued loops are supported, so `break` takes
    /// no value.
    fn lower_loop(&mut self, loop_expr: &syn::ExprLoop) -> syn::Result<Option<Operand>> {
        if loop_expr.label.is_some() {
            return unsupported(loop_expr, "labeled loops");
        }
        let (invariants, loop_body) = split_invariants(&loop_expr.body)?;
        let header = self.new_block();
        let exit = self.new_block();
        self.goto(header);
        self.switch_to(header);
        self.assert_invariants(&invariants)?;
        let ctx = LoopCtx {
            continue_bb: header,
            exit,
            broke: false,
        };
        let ctx = self.lower_loop_body(ctx, &loop_body)?;
        self.goto(header);
        self.loop_entry_block(header, &invariants)?;

        if ctx.broke {
            self.switch_to(exit);
        } else {
            // Without a `break`, nothing reaches the code after the loop.
            self.switch_to_dead_block();
        }
        Ok(None)
    }

    /// `match` on integers and `bool`. Each arm tests its alternatives in
    /// order. The first match runs the arm's guard, and then its body. A
    /// failed test falls through to the next arm. Rust's exhaustiveness check
    /// makes the fallthrough past the last arm unreachable.
    fn lower_match(&mut self, match_expr: &syn::ExprMatch) -> syn::Result<Option<Operand>> {
        let scrut_value = self.lower_value(&match_expr.expr)?;
        let scrut = self.temp(None);
        self.emit(Statement::Assign {
            dst: scrut,
            rvalue: Rvalue::Use(scrut_value),
        });
        let result = self.temp(None);
        let join = self.new_block();
        let mut has_value = false;

        for arm in &match_expr.arms {
            // A top-level binding matches anything. An `|` pattern lists its
            // alternatives. Any other pattern is a single alternative.
            let (alts, binding): (Vec<&Pat>, Option<String>) = match &arm.pat {
                Pat::Or(or) => (or.cases.iter().collect(), None),
                Pat::Ident(ident) => {
                    check_binding_ident(ident)?;
                    (Vec::new(), Some(ident.ident.to_string()))
                }
                other => (vec![other], None),
            };

            let guard_bb = self.new_block();
            let mut always = alts.is_empty();
            for alt in alts {
                match self.lower_pat_test(alt, scrut)? {
                    None => {
                        always = true;
                        break;
                    }
                    Some(cond) => {
                        let next = self.new_block();
                        self.terminate(Terminator::Branch {
                            cond,
                            then_bb: guard_bb,
                            else_bb: next,
                        });
                        self.switch_to(next);
                    }
                }
            }
            if always {
                // The path that reached here matches. Later alternatives are
                // unreachable, so the arm's failure block is a dead block.
                self.goto(guard_bb);
                let dead = self.new_block();
                self.switch_to(dead);
            }
            let fail = self.cur;

            self.switch_to(guard_bb);
            let body_bb = self.new_block();
            self.push_scope();
            if let Some(name) = binding {
                let var = self.new_local(name.clone(), None, LocalKind::User);
                self.emit(Statement::Assign {
                    dst: var,
                    rvalue: Rvalue::Use(Operand::Local(scrut)),
                });
                self.bind(name, var);
            }
            match &arm.guard {
                Some((_, guard)) => {
                    let cond = self.lower_value(guard)?;
                    self.terminate(Terminator::Branch {
                        cond,
                        then_bb: body_bb,
                        else_bb: fail,
                    });
                }
                None => self.goto(body_bb),
            }

            self.switch_to(body_bb);
            if let Some(value) = self.lower_expr(&arm.body)? {
                self.emit(Statement::Assign {
                    dst: result,
                    rvalue: Rvalue::Use(value),
                });
                has_value = true;
            }
            self.pop_scope();
            self.goto(join);

            self.switch_to(fail);
        }

        // Rust's exhaustiveness check rules out a value that matches no arm.
        self.terminate(Terminator::Unreachable);
        self.switch_to(join);
        Ok(has_value.then_some(Operand::Local(result)))
    }

    /// The test for one `match` alternative against the scrutinee `scrut`.
    /// Returns `None` when the alternative always matches (a wildcard).
    fn lower_pat_test(&mut self, pat: &Pat, scrut: LocalId) -> syn::Result<Option<Operand>> {
        match pat {
            Pat::Wild(_) => Ok(None),
            Pat::Lit(lit) => {
                let value = self.lower_pattern_literal(lit)?;
                Ok(Some(Operand::Local(self.assign_temp(
                    Rvalue::Binary {
                        op: BinOp::Eq,
                        lhs: Operand::Local(scrut),
                        rhs: value,
                    },
                    Some(Ty::Bool),
                ))))
            }
            Pat::Ident(ident) => {
                // A binding is only allowed as a whole arm pattern.
                if is_plain_ident(ident) {
                    unsupported(ident, "bindings inside `|` patterns")
                } else {
                    unsupported(ident, "this pattern")
                }
            }
            other => unsupported(
                other,
                "this pattern (only literals, `_`, and `|` are supported)",
            ),
        }
    }

    /// A literal in a pattern: an integer (possibly negative) or a `bool`.
    /// The sign is a separate negation, as in expressions.
    fn lower_pattern_literal(&mut self, lit: &syn::ExprLit) -> syn::Result<Operand> {
        match &lit.lit {
            Lit::Int(int) => {
                let text = int.to_string();
                if let Some(magnitude) = text.strip_prefix('-') {
                    let positive = syn::ExprLit {
                        attrs: Vec::new(),
                        lit: Lit::Int(syn::LitInt::new(magnitude, int.span())),
                    };
                    let arg = self.lower_value(&Expr::Lit(positive))?;
                    return Ok(Operand::Local(
                        self.assign_temp(Rvalue::Unary { op: UnOp::Neg, arg }, None),
                    ));
                }
                self.lower_value(&Expr::Lit(lit.clone()))
            }
            Lit::Bool(_) => self.lower_value(&Expr::Lit(lit.clone())),
            other => unsupported(other, "literals other than integers and `bool`"),
        }
    }

    /// `for x in a..b` and `for x in a..=b`. The end bound is evaluated once,
    /// and a hidden counter drives the loop. The inclusive form checks for the
    /// last value before incrementing, so `..=MAX` does not overflow.
    fn lower_for(&mut self, for_expr: &syn::ExprForLoop) -> syn::Result<Option<Operand>> {
        let Expr::Range(range) = &*for_expr.expr else {
            return unsupported(
                &*for_expr.expr,
                "`for` over anything other than an integer range",
            );
        };
        let (Some(start), Some(end)) = (&range.start, &range.end) else {
            return unsupported(range, "open-ended ranges");
        };
        let binding = match &*for_expr.pat {
            Pat::Ident(ident) if is_plain_ident(ident) => Some(ident.ident.to_string()),
            Pat::Wild(_) => None,
            other => return unsupported(other, "this `for` pattern"),
        };
        let closed = matches!(range.limits, syn::RangeLimits::Closed(_));

        let start_value = self.lower_value(start)?;
        let end_value = self.lower_value(end)?;
        let end_tmp = self.temp(None);
        self.emit(Statement::Assign {
            dst: end_tmp,
            rvalue: Rvalue::Use(end_value),
        });
        let counter = self.temp(None);
        self.emit(Statement::Assign {
            dst: counter,
            rvalue: Rvalue::Use(start_value),
        });

        let header = self.new_block();
        self.goto(header);
        self.switch_to(header);
        let cmp = if closed { BinOp::Le } else { BinOp::Lt };
        let cond = self.assign_temp(
            Rvalue::Binary {
                op: cmp,
                lhs: Operand::Local(counter),
                rhs: Operand::Local(end_tmp),
            },
            Some(Ty::Bool),
        );
        let body = self.new_block();
        let latch = self.new_block();
        let exit = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Operand::Local(cond),
            then_bb: body,
            else_bb: exit,
        });

        self.switch_to(body);
        self.push_scope();
        if let Some(name) = binding {
            let var = self.new_local(name.clone(), None, LocalKind::User);
            self.emit(Statement::Assign {
                dst: var,
                rvalue: Rvalue::Use(Operand::Local(counter)),
            });
            self.bind(name, var);
        }
        let ctx = LoopCtx {
            continue_bb: latch,
            exit,
            broke: false,
        };
        self.lower_loop_body(ctx, &for_expr.body)?;
        self.pop_scope();
        self.goto(latch);

        self.switch_to(latch);
        if closed {
            let at_last = self.assign_temp(
                Rvalue::Binary {
                    op: BinOp::Eq,
                    lhs: Operand::Local(counter),
                    rhs: Operand::Local(end_tmp),
                },
                Some(Ty::Bool),
            );
            let incr = self.new_block();
            self.terminate(Terminator::Branch {
                cond: Operand::Local(at_last),
                then_bb: exit,
                else_bb: incr,
            });
            self.switch_to(incr);
        }
        self.emit(Statement::Assign {
            dst: counter,
            rvalue: Rvalue::Binary {
                op: BinOp::Add,
                lhs: Operand::Local(counter),
                rhs: Operand::Const(Constant::Int { value: 1, ty: None }),
            },
        });
        self.goto(header);
        self.loop_entry_block(header, &[])?;

        self.switch_to(exit);
        Ok(None)
    }

    fn lower_call(&mut self, call: &syn::ExprCall) -> syn::Result<Option<Operand>> {
        let Expr::Path(path) = &*call.func else {
            return unsupported(call, "calls through non-path callees");
        };
        let Some(func) = path_name(path) else {
            return unsupported(call, "calls through qualified or generic paths");
        };
        if self.lookup_entry(&func).is_some() {
            return unsupported(call, "calling a local variable");
        }
        // `Self::name` inside an associated function names the function's own type.
        let func = match (func.strip_prefix("Self::"), &self.self_type) {
            (Some(rest), Some(ty)) => format!("{ty}::{rest}"),
            _ => func,
        };
        if func == "old" {
            let [arg] = call.args.iter().collect::<Vec<_>>()[..] else {
                return Err(err(call, "`old` takes one argument"));
            };
            let key = arg.to_token_stream().to_string();
            return match self.old_snapshots.iter().find(|(known, _)| *known == key) {
                Some((_, copy)) => Ok(Some(Operand::Local(*copy))),
                None => Err(err(call, "`old(..)` is only allowed in `ensures`")),
            };
        }
        let args = call
            .args
            .iter()
            .map(|arg| self.lower_value(arg))
            .collect::<syn::Result<Vec<_>>>()?;
        if let Some(contract) = self.contracts.get(&func).cloned() {
            return self.lower_contract_call(call, &func, args, &contract);
        }
        Ok(Some(Operand::Local(
            self.assign_temp(Rvalue::Call { func, args }, None),
        )))
    }

    /// A call through the callee's contract (modular verification).
    ///
    /// The callee's parameters are bound to fresh copies of the arguments. Its
    /// `requires` clauses are asserted here. Its result is a fresh value, and
    /// its `ensures` clauses are assumed about it. Only the callee's parameters,
    /// `result` and `old(param)` are visible while the clauses are lowered. A
    /// caller's own variables cannot capture them.
    fn lower_contract_call(
        &mut self,
        call: &syn::ExprCall,
        func: &str,
        args: Vec<Operand>,
        contract: &FnContract,
    ) -> syn::Result<Option<Operand>> {
        if args.len() != contract.params.len() {
            return Err(err(
                call,
                format!(
                    "`{func}` takes {} argument(s), but {} were given",
                    contract.params.len(),
                    args.len()
                ),
            ));
        }
        if !self.assumed_callees.iter().any(|known| known == func) {
            self.assumed_callees.push(func.to_owned());
        }
        let saved_scopes = std::mem::replace(&mut self.scopes, vec![Vec::new()]);
        let saved_old = std::mem::take(&mut self.old_snapshots);
        self.push_scope();
        for ((name, ty), arg) in contract.params.iter().zip(args) {
            let copy = self.new_local(name.clone(), Some(*ty), LocalKind::User);
            self.emit(Statement::Assign {
                dst: copy,
                rvalue: Rvalue::Use(arg),
            });
            self.bind(name.clone(), copy);
            self.old_snapshots.push((name.clone(), copy));
        }
        let result = match contract.ret_ty {
            Some(ty) => {
                let value = self.new_local("result".to_owned(), Some(ty), LocalKind::User);
                self.emit(Statement::Assign {
                    dst: value,
                    rvalue: Rvalue::Havoc,
                });
                self.bind("result".to_owned(), value);
                Some(value)
            }
            None => None,
        };
        let outcome = self.assume_contract(func, contract);
        self.pop_scope();
        self.scopes = saved_scopes;
        self.old_snapshots = saved_old;
        outcome?;
        Ok(result.map(Operand::Local))
    }

    /// Asserts the `requires` clauses of `contract` and assumes its `ensures`
    /// clauses, in the scope that [`Self::lower_contract_call`] has set up.
    fn assume_contract(&mut self, func: &str, contract: &FnContract) -> syn::Result<()> {
        for req in &contract.requires {
            let cond = self.lower_value(req)?;
            self.emit(Statement::Assert {
                cond,
                text: format!(
                    "precondition of `{func}` may fail: {}",
                    req.to_token_stream()
                ),
            });
        }
        for ens in &contract.ensures {
            self.assume(ens)?;
        }
        Ok(())
    }

    fn lower_method(&mut self, method: &syn::ExprMethodCall) -> syn::Result<Option<Operand>> {
        let name = method.method.to_string();
        if name == "len" && method.args.is_empty() && method.turbofish.is_none() {
            if let Ok(elems) = self.array_base(&method.receiver) {
                return Ok(Some(usize_const(elems.len())));
            }
        }
        let arity = match name.as_str() {
            "abs" => 0,
            "min" | "max" | "wrapping_add" | "wrapping_sub" | "wrapping_mul" => 1,
            _ => return unsupported(&method.method, format!("the method `{name}`")),
        };
        if method.turbofish.is_some() || method.args.len() != arity {
            return unsupported(method, "this form of method call");
        }
        let recv = self.lower_value(&method.receiver)?;
        let args = method
            .args
            .iter()
            .map(|arg| self.lower_value(arg))
            .collect::<syn::Result<Vec<_>>>()?;
        Ok(Some(Operand::Local(
            self.assign_temp(Rvalue::Method { name, recv, args }, None),
        )))
    }

    /// `assert!` and `debug_assert!` (debug semantics), and `invariant!` in a
    /// loop body. Other macros are rejected.
    fn lower_macro(&mut self, mac: &syn::Macro) -> syn::Result<()> {
        let name = mac
            .path
            .segments
            .last()
            .map(|seg| seg.ident.to_string())
            .unwrap_or_default();
        match name.as_str() {
            "assert" | "debug_assert" => {
                let args = mac.parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)?;
                let mut args = args.into_iter();
                let Some(cond_expr) = args.next() else {
                    return Err(err(mac, "`assert!` needs a condition"));
                };
                let rest: Vec<Expr> = args.collect();
                if !message_is_literal(&rest) {
                    return unsupported(mac, "`assert!` messages with format arguments");
                }
                let cond = self.lower_value(&cond_expr)?;
                self.emit(Statement::Assert {
                    cond,
                    text: cond_expr.to_token_stream().to_string(),
                });
                Ok(())
            }
            "invariant" => {
                // Top-level invariants are removed from the body before it is
                // lowered (see `split_invariants`), so one that gets here is
                // nested inside the loop body.
                if self.loops.is_empty() {
                    Err(err(mac, "`invariant!` is only allowed inside a loop body"))
                } else {
                    Err(err(
                        mac,
                        "`invariant!` must be a top-level statement of the loop body",
                    ))
                }
            }
            "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" => {
                let args = mac.parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)?;
                if args.len() < 2 {
                    return Err(err(mac, format!("`{name}!` needs two arguments")));
                }
                let mut args = args.into_iter();
                let (Some(lhs_expr), Some(rhs_expr)) = (args.next(), args.next()) else {
                    unreachable!("two arguments were checked above")
                };
                let rest: Vec<Expr> = args.collect();
                if !message_is_literal(&rest) {
                    return unsupported(mac, format!("`{name}!` messages with format arguments"));
                }
                let op = if name.ends_with("eq") {
                    BinOp::Eq
                } else {
                    BinOp::Ne
                };
                let lhs = self.lower_value(&lhs_expr)?;
                let rhs = self.lower_value(&rhs_expr)?;
                let cond = self.assign_temp(Rvalue::Binary { op, lhs, rhs }, Some(Ty::Bool));
                self.emit(Statement::Assert {
                    cond: Operand::Local(cond),
                    text: format!(
                        "{} {} {}",
                        lhs_expr.to_token_stream(),
                        op.symbol(),
                        rhs_expr.to_token_stream()
                    ),
                });
                Ok(())
            }
            "panic" | "unreachable" => {
                // Format arguments are evaluated, so they are lowered for their
                // overflow checks. A string literal is the message and is skipped.
                let args = mac.parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)?;
                for arg in &args {
                    if !matches!(arg, Expr::Lit(lit) if matches!(lit.lit, Lit::Str(_))) {
                        self.lower_value(arg)?;
                    }
                }
                self.emit(Statement::Assert {
                    cond: Operand::Const(Constant::Bool(false)),
                    text: format!("{name}!()"),
                });
                self.terminate(Terminator::Panic);
                self.switch_to_dead_block();
                Ok(())
            }
            other => unsupported(mac, format!("the `{other}!` macro")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower(src: &str) -> syn::Result<Body> {
        let item: syn::ItemFn = syn::parse_str(src).expect("test source parses");
        lower_fn(&item)
    }

    fn lower_ok(src: &str) -> Body {
        lower(src).unwrap_or_else(|err| panic!("unexpected error: {err}"))
    }

    fn rejection(src: &str) -> String {
        match lower(src) {
            Ok(_) => panic!("expected `{src}` to be rejected"),
            Err(err) => err.to_string(),
        }
    }

    fn has_binop(body: &Body, wanted: BinOp) -> bool {
        body.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(
                stmt,
                Statement::Assign {
                    rvalue: Rvalue::Binary { op, .. },
                    ..
                } if *op == wanted
            )
        })
    }

    #[test]
    fn max_lowers_to_a_diamond() {
        let body = lower_ok("fn max(x: i32, y: i32) -> i32 { if x > y { x } else { y } }");
        assert_eq!(body.blocks.len(), 4);
        assert_eq!(body.params.len(), 2);
        assert_eq!(body.ret_ty, Some(Ty::Int(IntTy::I32)));
        assert!(matches!(body.blocks[0].term, Terminator::Branch { .. }));
        assert_eq!(body.successors(BlockId(1)), vec![BlockId(3)]);
        assert_eq!(body.successors(BlockId(2)), vec![BlockId(3)]);
        assert!(matches!(
            body.blocks[3].term,
            Terminator::Return(Some(Operand::Local(_)))
        ));
    }

    #[test]
    fn abs_uses_unary_negation() {
        let body = lower_ok("fn abs(x: i32) -> i32 { if x < 0 { -x } else { x } }");
        let negated = body.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(
                stmt,
                Statement::Assign {
                    rvalue: Rvalue::Unary { op: UnOp::Neg, .. },
                    ..
                }
            )
        });
        assert!(negated);
    }

    #[test]
    fn logical_and_is_short_circuit() {
        let body = lower_ok("fn both(a: bool, b: bool) -> bool { a && b }");
        assert_eq!(body.blocks.len(), 3);
        assert_eq!(
            body.blocks[0].term,
            Terminator::Branch {
                cond: Operand::Local(LocalId(2)),
                then_bb: BlockId(1),
                else_bb: BlockId(2),
            }
        );
        assert_eq!(body.successors(BlockId(1)), vec![BlockId(2)]);
    }

    #[test]
    fn while_loop_has_back_edge() {
        let body = lower_ok(
            "fn sum_to(n: u32) -> u32 { let mut s = 0; let mut i = 0; while i < n { s += i; i += 1; } s }",
        );
        // entry, header, body, exit, and the inductive-step entry (last)
        assert_eq!(body.blocks.len(), 5);
        assert!(matches!(
            body.blocks[1].term,
            Terminator::Branch {
                then_bb: BlockId(2),
                else_bb: BlockId(3),
                ..
            }
        ));
        assert_eq!(body.blocks[2].term, Terminator::Goto(BlockId(1)));
        assert!(has_binop(&body, BinOp::Add));
    }

    #[test]
    fn exclusive_range_loop_uses_less_than() {
        let body =
            lower_ok("fn total(n: u32) -> u32 { let mut c = 0; for i in 0..n { c += i; } c }");
        assert!(has_binop(&body, BinOp::Lt));
        assert!(!has_binop(&body, BinOp::Eq));
        assert!(body.locals.iter().any(|local| local.name == "i"));
    }

    #[test]
    fn inclusive_range_loop_checks_the_last_value_before_incrementing() {
        let body =
            lower_ok("fn count(n: u8) -> u32 { let mut c = 0; for _ in 0..=n { c += 1; } c }");
        assert!(has_binop(&body, BinOp::Le));
        assert!(has_binop(&body, BinOp::Eq));
    }

    #[test]
    fn assert_records_source_text() {
        let body = lower_ok("fn pos(x: i32) -> i32 { assert!(x != 0); x }");
        // The condition's temporary is assigned before the assert itself.
        assert!(body.blocks[0].stmts.iter().any(|stmt| matches!(
            stmt,
            Statement::Assert { text, .. } if text.contains('x')
        )));
    }

    #[test]
    fn invariant_attaches_to_loop_header() {
        let body = lower_ok(
            "fn count_up(n: i32) -> i32 { let mut i = 0; while i < n { invariant!(i >= 0); i += 1; } i }",
        );
        assert!(body.loop_entry.is_some());
        assert!(
            body.blocks[1].stmts.iter().any(|stmt| matches!(
                stmt,
                Statement::Assert { text, .. } if text == "invariant i >= 0"
            )),
            "the header checks the invariant"
        );
    }

    #[test]
    fn dot_dump_lists_labelled_edges() {
        let body = lower_ok("fn max(x: i32, y: i32) -> i32 { if x > y { x } else { y } }");
        let dot = body.to_dot();
        assert!(dot.starts_with("digraph \"max\" {"));
        assert!(dot.contains("bb0 -> bb1 [label=\"true\"];"));
        assert!(dot.contains("bb0 -> bb2 [label=\"false\"];"));
        assert!(dot.contains("bb1 -> bb3;"));
    }

    #[test]
    fn example_corpus_lowers() {
        for src in [
            "fn min(x: i32, y: i32) -> i32 { if x < y { x } else { y } }",
            "fn clamp(x: i32, lo: i32, hi: i32) -> i32 { if x < lo { lo } else if x > hi { hi } else { x } }",
            "fn gcd(mut a: u32, mut b: u32) -> u32 { while b != 0 { let t = b; b = a % b; a = t; } a }",
            "fn wrap_add(a: u8, b: u8) -> u8 { a.wrapping_add(b) }",
            "fn magnitude(x: i64) -> i64 { x.abs().max(0) }",
        ] {
            lower_ok(src);
        }
    }

    #[test]
    fn loop_with_break_exits_to_its_own_block() {
        let body = lower_ok("fn f(mut n: u32) -> u32 { loop { if n == 0 { break; } n -= 1; } n }");
        // The `break` is a Goto into the block that returns `n`.
        let breaks_to_return = body.blocks.iter().any(|block| match block.term {
            Terminator::Goto(target) => {
                matches!(body.blocks[target.0].term, Terminator::Return(Some(_)))
            }
            _ => false,
        });
        assert!(breaks_to_return);
    }

    #[test]
    fn continue_in_for_loop_targets_the_latch() {
        let body = lower_ok(
            "fn f(n: u32) -> u32 { let mut c = 0; for i in 0..n { if i == 2 { continue; } c += 1; } c }",
        );
        // The block that increments the hidden counter is the latch. A
        // `continue` must jump to it, not to the header.
        let is_increment = |stmt: &Statement| {
            matches!(
                stmt,
                Statement::Assign {
                    rvalue: Rvalue::Binary {
                        op: BinOp::Add,
                        rhs: Operand::Const(Constant::Int { value: 1, .. }),
                        ..
                    },
                    ..
                }
            )
        };
        let latch = body
            .blocks
            .iter()
            .position(|block| {
                block.stmts.iter().any(is_increment) && matches!(block.term, Terminator::Goto(_))
            })
            .expect("the counter increment is in a block");
        // The `if i == 2` then-block holds only the `continue`, so it jumps
        // straight to the latch, bypassing the `if`'s join block.
        let continue_jumps_to_latch = body.blocks.iter().any(|block| match block.term {
            Terminator::Branch { then_bb, .. } => {
                body.blocks[then_bb.0].term == Terminator::Goto(BlockId(latch))
            }
            _ => false,
        });
        assert!(continue_jumps_to_latch);
    }

    #[test]
    fn match_lowers_to_a_test_chain() {
        let body = lower_ok("fn f(x: i32) -> i32 { match x { 0 => 1, -1 | 1 => 2, n => n } }");
        assert!(has_binop(&body, BinOp::Eq));
        // `-1` is a negation of the literal `1`, not a negative constant.
        let negates = body.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(
                stmt,
                Statement::Assign {
                    rvalue: Rvalue::Unary { op: UnOp::Neg, .. },
                    ..
                }
            )
        });
        assert!(negates);
        assert!(
            body.blocks
                .iter()
                .any(|block| block.term == Terminator::Unreachable)
        );
        assert!(body.locals.iter().any(|local| local.name == "n"));
    }

    #[test]
    fn match_guard_branches_to_body_or_next_arm() {
        let body = lower_ok("fn f(x: u8) -> u8 { match x { n if n > 3 => n, _ => 0 } }");
        assert!(
            body.blocks
                .iter()
                .any(|block| matches!(block.term, Terminator::Branch { .. }))
        );
    }

    #[test]
    fn panic_and_failed_assert_eq_are_asserts() {
        let body = lower_ok("fn f(x: i32) -> i32 { assert_eq!(x, 1); panic!(\"boom\"); }");
        let asserts: Vec<&String> = body
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter_map(|stmt| match stmt {
                Statement::Assert { text, .. } => Some(text),
                Statement::Assign { .. } => None,
            })
            .collect();
        assert_eq!(asserts.len(), 2);
        assert!(asserts[0].contains("=="));
        assert!(body.blocks.iter().any(|b| b.term == Terminator::Panic));
    }

    #[test]
    fn rejects_break_outside_loop_and_if_let() {
        assert!(rejection("fn f() { break; }").contains("outside of a loop"));
        assert!(rejection("fn f() { continue; }").contains("outside of a loop"));
        assert!(
            rejection("fn f(x: i32) -> i32 { if let 1 = x { 1 } else { 2 } }").contains("`if let`")
        );
    }

    #[test]
    fn rejects_unsupported_match_patterns() {
        assert!(
            rejection("fn f(x: i32) -> i32 { match x { 1..=5 => 1, _ => 0 } }")
                .contains("this pattern")
        );
        assert!(
            rejection("fn f(x: i32) -> i32 { match x { MAX => 1, _ => 0 } }")
                .contains("constant patterns")
        );
    }

    #[test]
    fn rejects_break_with_value() {
        assert!(rejection("fn f() -> u32 { loop { break 1; } }").contains("`break` with a value"));
    }

    #[test]
    fn rejects_unsupported_types_and_receivers() {
        assert!(rejection("fn f(s: String) -> i32 { 0 }").contains("this type"));
        assert!(rejection("fn f(self) -> i32 { 0 }").contains("`self`"));
        assert!(rejection("fn f<T>(x: i32) -> i32 { x }").contains("generic functions"));
    }

    #[test]
    fn casts_lower_to_a_typed_cast() {
        let body = lower_ok("fn f(x: u8) -> u32 { x as u32 }");
        let cast = body
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .find_map(|stmt| match stmt {
                Statement::Assign {
                    rvalue: Rvalue::Cast { to, .. },
                    ..
                } => Some(*to),
                _ => None,
            });
        assert_eq!(cast, Some(Ty::Int(IntTy::U32)));
    }

    #[test]
    fn rejects_unknown_methods_and_non_scalar_casts() {
        assert!(rejection("fn f(x: u8) -> u32 { x as String }").contains("this type"));
        assert!(rejection("fn f(x: i32) -> i32 { x.pow(2) }").contains("`pow`"));
    }

    #[test]
    fn requires_excludes_the_failing_path() {
        let body = lower_ok("#[requires(x > 0)] fn f(x: i32) -> i32 { x }");
        let infeasible = body
            .blocks
            .iter()
            .filter(|block| block.term == Terminator::Infeasible)
            .count();
        assert_eq!(infeasible, 1);
    }

    #[test]
    fn ensures_is_asserted_at_every_return_point() {
        let body =
            lower_ok("#[ensures(result > 0)] fn f(x: i32) -> i32 { if x > 0 { return x; } 1 }");
        let postconditions = body
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| matches!(stmt, Statement::Assert { text, .. } if text.starts_with("ensures")))
            .count();
        // One assertion at the early `return`, one at the tail.
        assert_eq!(postconditions, 2);
    }

    #[test]
    fn ensures_cannot_name_an_unknown_result_in_unit_functions() {
        let item: syn::ItemFn =
            syn::parse_str("#[ensures(result > 0)] fn f() {}").expect("test source parses");
        assert!(lower_fn(&item).is_err());
    }

    #[test]
    fn contracted_fns_finds_annotated_functions_in_modules() {
        let file: syn::File = syn::parse_str(
            "#[requires(x > 0)] fn a(x: i32) -> i32 { x }
             fn b() {}
             mod m { #[ensures(result > 0)] pub fn c() -> i32 { 1 } }",
        )
        .expect("test source parses");
        let names: Vec<String> = contracted_fns(&file.items)
            .iter()
            .map(|func| func.sig.ident.to_string())
            .collect();
        assert_eq!(names, ["a", "c"]);
    }
}
