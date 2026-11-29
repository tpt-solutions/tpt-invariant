# tpt-invariant-core

The verification engine behind **tpt-invariant**. It takes Rust functions, lowers
them to a control-flow-graph IR, explores their paths symbolically, and decides
the resulting verification conditions with a solver.

Most users do not depend on this crate directly. Use the
[`tpt-invariant`](https://crates.io/crates/tpt-invariant) facade for contracts,
and the [`tpt-invariant-cli`](https://crates.io/crates/tpt-invariant-cli) for
`cargo invariant check`. Depend on `tpt-invariant-core` when you want to embed
the engine in your own tool, for example a different front end or a CI check
that drives the verifier programmatically.

> **Status: pre-alpha, in progress.** Lowering and bounded symbolic execution
> work for the MVP subset. Modular verification (callee contracts), the
> unbounded k-induction tier, and the `tpt-solver` backend are still being built.
> The public API will change before 1.0.

## Contents

- [Pipeline](#pipeline)
- [Modules](#modules)
- [Quick example](#quick-example)
- [Supported subset](#supported-subset)
- [Verdicts](#verdicts)
- [Solver backends](#solver-backends)
- [Cargo features](#cargo-features)
- [Limits](#limits)
- [Status](#status)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [Contributing](#contributing)
- [License](#license)

## Pipeline

1. **Contract ingestion.** The contract attributes are checked for syntax by
   [`tpt-invariant-macros`](https://crates.io/crates/tpt-invariant-macros).
2. **IR extraction.** [`lower`] turns `syn` function items into the [`cfg`]
   control-flow graph.
3. **Symbolic execution and VC generation.** [`symbolic`] walks the CFG path by
   path. Each assertion, arithmetic operation, division, shift and unreachable
   point becomes a verification condition (VC).
4. **Solving.** [`solver`] translates each VC into a neutral bit-vector query and
   hands it to a backend. [`verify`] maps the outcomes onto a verdict.

Module-level documentation in each file (`cargo doc --open`) describes the
details.

## Modules

| Module | Role |
|--------|------|
| `cfg` | The control-flow-graph IR: `Body`, basic blocks, statements and terminators. |
| `lower` | Lowers `syn` free functions to `cfg` for the MVP subset, with span-accurate "not supported" errors. Also finds the functions that carry contracts. |
| `source` | Loads a crate's module tree from its root file, following `mod` declarations with Rust 2018 path rules. |
| `symbolic` | Bounded symbolic execution and VC generation, with debug-mode arithmetic semantics. |
| `solver` | The `Solver` trait, the neutral `Query` / `BvExpr` / `Formula` language, and the `Enumerate` backend. |
| `verify` | `verify_body`: generates VCs, decides them, and returns a `Verdict`. |
| `backend_tpt` | The `tpt-solver` backend. Compiled only with the `tpt-solver` feature. |

## Quick example

```rust,ignore
use tpt_invariant_core::lower::{contracted_fns, lower_fn};
use tpt_invariant_core::solver::Enumerate;
use tpt_invariant_core::source::load_crate;
use tpt_invariant_core::symbolic::Options;
use tpt_invariant_core::verify::{Verdict, verify_body};

let file = load_crate(std::path::Path::new("path/to/my-crate/src/lib.rs"))?;
let opts = Options { bound: 50, max_paths: 10_000 };

for func in contracted_fns(&file.items) {
    let body = lower_fn(func)?;
    let mut solver = Enumerate { max_bits: 20 };
    match verify_body(&body, &mut solver, &opts) {
        Verdict::Proven => println!("{}: proven", func.sig.ident),
        Verdict::VerifiedBounded { bound } => {
            println!("{}: verified up to k={bound}", func.sig.ident)
        }
        Verdict::Counterexample { vc, witness } => {
            println!("{}: counterexample: {vc} with {witness:?}", func.sig.ident)
        }
        other => println!("{}: {other:?}", func.sig.ident),
    }
}
```

The example is marked `ignore` because it needs a real crate on disk. The CLI
in `tpt-invariant-cli` is the complete reference for this flow.

## Supported subset

The verifier handles a deliberately small subset of Rust (the "MVP subset").
Anything outside it is reported as *unsupported*, with the span of the offending
construct, rather than being guessed at.

Supported:

- integer types up to 64 bits, and `bool`;
- `let` with an identifier or `_` pattern and an optional type; assignment and
  compound assignment to locals;
- `if` / `else` (including `else if`), short-circuit `&&` and `||`;
- `while`, `loop`, `for` over `a..b` and `a..=b`, unlabeled `break` and `continue`, and `return`;
- `match` on integers and `bool`, with literal, `|`, `_` and binding patterns, and guards;
- calls of free functions (lowered, but see [Limits](#limits));
- the methods `abs`, `min`, `max`, `wrapping_add`, `wrapping_sub` and `wrapping_mul`;
- `assert!`, `assert_eq!`, `assert_ne!` (and `debug_` forms), `panic!`, `unreachable!`;
- `as` casts between integers and `bool`;
- `invariant!(..)` inside a loop body.

Not supported (reported as unsupported): heap types, arrays, slices, structs and
enums, references, closures, and integers wider than 64 bits.

## Verdicts

[`verify_body`] returns a [`Verdict`]:

| Verdict | Meaning |
|---------|---------|
| `Proven` | Every path was explored and every VC holds. |
| `VerifiedBounded { bound }` | Every explored VC holds, but a loop reached the bound, so the result covers only that many iterations. This is also the fallback when the unbounded tier is unavailable. |
| `Counterexample { vc, witness }` | Some VC has a model. `witness` gives parameter values that make it fail. |
| `Unsupported(reason)` | The function is outside the supported subset. |
| `Unknown(reason)` | The backend gave no answer. |

A `Counterexample` is always a real failure of the code under the stated
arithmetic semantics. A bounded result is not a proof for inputs that need more
iterations than the bound.

## Solver backends

The engine talks to solvers through the `Solver` trait. Two backends exist:

- **`Enumerate`** (always available). It decides each query by exhaustive
  enumeration, so it is exact. It returns `Unknown` above a bit budget
  (`max_bits`), so it suits small functions only. The CLI uses it with a budget
  of 20 total input bits by default.
- **`TptSolver`** (feature `tpt-solver`). It lowers a query to the bit-vector
  language of [`tpt-solver`](https://github.com/tpt-solutions/tpt-solver) and
  decides it there. Two safeguards apply:
  - `ite` and sign or zero extension become fresh variables with defining
    constraints, so the lowered query is equisatisfiable with the original;
  - every answer is re-checked by the independent `tpt-solver-check` kernel
    before it is used. A rejected answer becomes `Unknown`.

The `tpt-solver` backend is still limited. Its bit-vector engine does not yet
support multiplication, division, arithmetic shift, `mux`, sign extension or
Boolean structure, so it cannot decide every query the engine produces.

## Cargo features

| Feature | Default | Effect |
|---------|---------|--------|
| `tpt-solver` | off | Enables `backend_tpt` and pulls in `tpt-solver-core` and `tpt-solver-check` from a pinned git revision. The workspace builds without it. |

## Limits

- **Bounded, not complete.** Loops are unrolled to `Options::bound`. Without the
  k-induction tier, loops are verified only up to that depth.
- **No modular verification yet.** `requires`, `ensures` and `old()` are parsed
  but not checked, and calls to other functions are not yet abstracted by their
  contracts.
- **Debug arithmetic.** Overflow is a verification failure, as in a debug build.
- **Every module is loaded.** `source` loads code behind `#[cfg(..)]` too, so the
  verifier may check code the build would not compile. `#[path]` attributes are
  rejected.
- **Non-linear arithmetic** between variables is bounded or reported as unsupported.
- **Memory, concurrency and FFI** are out of scope.

## Status

| Area | State |
|------|-------|
| CFG IR and `syn` lowering for the MVP subset | Done, with a DOT dump for debugging. |
| Crate module loading | Done. |
| Bounded symbolic execution and VC generation | Done. |
| `Enumerate` backend | Done. |
| `TptSolver` backend | Optional; limited by `tpt-solver`'s current bit-vector coverage. |
| Modular verification (`requires`, `ensures`, `old()`, callee contracts) | Not started. |
| k-induction (unbounded tier) | Not started. |

The roadmap is in `todo.md`, and the design is in `spec.txt`, both in the
repository.

## Minimum supported Rust version

The MSRV is **1.85**, checked in CI.

## Contributing

Contributions are handled through issues only. Please open an issue to report a
bug, ask a question or propose a change, rather than a pull request. See
[CONTRIBUTING.md](https://github.com/tpt-solutions/tpt-invariant/blob/master/CONTRIBUTING.md).

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/tpt-solutions/tpt-invariant/blob/master/LICENSE-APACHE))
- MIT license ([LICENSE-MIT](https://github.com/tpt-solutions/tpt-invariant/blob/master/LICENSE-MIT))

at your option.
