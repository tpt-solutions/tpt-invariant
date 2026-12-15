//! Property test for IR lowering (todo.md, Phase 10).
//!
//! Random function bodies, built from the statement forms the lowering
//! handles, are lowered. Two properties must hold:
//!
//! - lowering never panics. It either succeeds or returns an error;
//! - a body that lowers is well formed: every jump targets an existing block,
//!   every local referenced exists, and the inductive-step entry, when present,
//!   names existing blocks.
//!
//! Programs that do not compile in Rust (for example, a use of an undeclared
//! variable) are allowed to fail lowering. The property only constrains what
//! lowering does with them.

#![allow(clippy::cast_possible_truncation)] // Random draws are narrowed on purpose.

use tpt_invariant_core::cfg::{Body, Operand, Rvalue, Statement, Terminator};
use tpt_invariant_core::lower::lower_fn;

/// A fixed xorshift64 stream.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len() as u64) as usize]
    }

    fn expr(&mut self) -> String {
        match self.below(6) {
            0 => "x".to_owned(),
            1 => "y".to_owned(),
            2 => self.below(200).to_string(),
            3 => format!("({} + {})", self.expr(), self.expr()),
            4 => format!("({} & {})", self.expr(), self.expr()),
            _ => format!("({} % {})", self.expr(), self.pick(&["3", "7", "x"])),
        }
    }

    fn cond(&mut self) -> String {
        let op = self.pick(&["<", "<=", "==", "!=", ">"]);
        format!("{} {op} {}", self.expr(), self.expr())
    }

    /// A block of statements. `depth` bounds nesting, and `in_loop` says
    /// whether `break` and `continue` are legal here.
    fn stmts(&mut self, depth: u32, in_loop: bool) -> String {
        let count = 1 + self.below(3);
        let mut out = String::new();
        for _ in 0..count {
            out.push_str(&self.stmt(depth, in_loop));
            out.push(' ');
        }
        out
    }

    fn stmt(&mut self, depth: u32, in_loop: bool) -> String {
        let nested = depth > 0;
        let choice = self.below(if nested { 9 } else { 5 });
        match choice {
            0 => format!("acc = {};", self.expr()),
            1 => format!("assert!({});", self.cond()),
            2 => format!("let t{depth}: u8 = {};", self.expr()),
            3 if in_loop => "if x > y { break; }".to_owned(),
            3 => format!("acc += {};", self.below(3)),
            4 => format!("acc = acc.wrapping_add({});", self.expr()),
            5 => format!(
                "if {} {{ {} }} else {{ {} }}",
                self.cond(),
                self.stmts(depth - 1, in_loop),
                self.stmts(depth - 1, in_loop)
            ),
            6 => format!(
                "while {} {{ invariant!({}); {} }}",
                self.cond(),
                self.cond(),
                self.stmts(depth - 1, true)
            ),
            7 => format!("loop {{ {} break; }}", self.stmts(depth - 1, true)),
            _ => format!(
                "for i in 0..{} {{ {} }}",
                self.below(10),
                self.stmts(depth - 1, true)
            ),
        }
    }

    fn function(&mut self) -> String {
        format!(
            "fn f(x: u8, y: u8) -> u8 {{ let mut acc: u8 = 0; {} acc }}",
            self.stmts(2, false)
        )
    }
}

/// Describes the first way a lowered body is malformed, if any.
fn malformed(body: &Body) -> Option<String> {
    let blocks = body.blocks.len();
    let locals = body.locals.len();
    for (index, block) in body.blocks.iter().enumerate() {
        for target in body.successors(tpt_invariant_core::cfg::BlockId(index)) {
            if target.0 >= blocks {
                return Some(format!("block {index} jumps to missing block {}", target.0));
            }
        }
        for stmt in &block.stmts {
            let used = match stmt {
                Statement::Assign { dst, rvalue } => {
                    let mut ids = vec![dst.0];
                    match rvalue {
                        Rvalue::Use(op)
                        | Rvalue::Unary { arg: op, .. }
                        | Rvalue::Cast { arg: op, .. } => {
                            ids.extend(local_of(op));
                        }
                        Rvalue::Binary { lhs, rhs, .. } => {
                            ids.extend(local_of(lhs));
                            ids.extend(local_of(rhs));
                        }
                        Rvalue::Method { recv, args, .. } => {
                            ids.extend(local_of(recv));
                            ids.extend(args.iter().filter_map(local_of));
                        }
                        Rvalue::Call { args, .. } => ids.extend(args.iter().filter_map(local_of)),
                        Rvalue::Havoc => {}
                        Rvalue::Ite { cond, then, els } => {
                            ids.extend(local_of(cond));
                            ids.extend(local_of(then));
                            ids.extend(local_of(els));
                        }
                    }
                    ids
                }
                Statement::Assert { cond, .. } => local_of(cond).into_iter().collect(),
            };
            if let Some(bad) = used.into_iter().find(|id| *id >= locals) {
                return Some(format!("block {index} uses missing local {bad}"));
            }
        }
        if let Terminator::Branch { cond, .. } = &block.term {
            if let Some(bad) = local_of(cond).filter(|id| *id >= locals) {
                return Some(format!("block {index} branches on missing local {bad}"));
            }
        }
    }
    if let Some(entry) = body.loop_entry {
        if entry.header.0 >= blocks || entry.entry.0 >= blocks {
            return Some("the loop entry names a missing block".to_owned());
        }
    }
    None
}

fn local_of(op: &Operand) -> Option<usize> {
    match op {
        Operand::Local(id) => Some(id.0),
        Operand::Const(_) => None,
    }
}

/// How many random bodies to lower.
const PROGRAMS: usize = 500;

#[test]
fn lowering_never_panics_and_lowered_bodies_are_well_formed() {
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    let mut lowered = 0;
    let mut rejected = 0;
    for _ in 0..PROGRAMS {
        let src = rng.function();
        let Ok(item) = syn::parse_str::<syn::ItemFn>(&src) else {
            rejected += 1;
            continue;
        };
        match lower_fn(&item) {
            Ok(body) => {
                lowered += 1;
                if let Some(problem) = malformed(&body) {
                    panic!("malformed CFG ({problem}) for: {src}");
                }
            }
            Err(_) => rejected += 1,
        }
    }
    eprintln!("lowering: {lowered} lowered, {rejected} rejected");
    assert!(
        lowered > PROGRAMS / 4,
        "too few programs lowered to test much"
    );
}
