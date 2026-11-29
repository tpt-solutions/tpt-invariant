# tpt-invariant

User-facing facade for **tpt-invariant**, a lightweight, zero-FFI, native Rust
verifier for logical correctness: arithmetic, bounds, state transitions and
user-defined contracts.

This crate is what you add to your project. It re-exports the contract macros
so that your code reads `tpt_invariant::contracts::{requires, ensures,
invariant}`. Verification itself runs from the `cargo invariant` subcommand,
which lives in the [`tpt-invariant-cli`](https://crates.io/crates/tpt-invariant-cli)
crate.

> **Status: pre-alpha.** The contract macros are usable today. The
> verification engine is in progress, and the CLI's unbounded (`--prove`)
> tier is not implemented yet. See [Status](#status).

## Contents

- [Installation](#installation)
- [Quick start](#quick-start)
- [Contract reference](#contract-reference)
- [Running verification](#running-verification)
- [What is and is not verified](#what-is-and-is-not-verified)
- [Status](#status)
- [Crate family](#crate-family)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [License](#license)

## Installation

```toml
[dependencies]
tpt-invariant = "0.1"
```

To run the verifier as a Cargo subcommand:

```sh
cargo install tpt-invariant-cli
cargo invariant check
```

The facade has one dependency, `tpt-invariant-macros`. The verification engine
(`tpt-invariant-core`) is not pulled in by the library, so your application's
build stays small.

## Quick start

```rust
use tpt_invariant::contracts::{ensures, invariant, requires};

#[requires(x > 0 && y > 0)]
#[ensures(result >= x && result >= y)]
fn max(x: i32, y: i32) -> i32 {
    if x > y { x } else { y }
}

#[requires(n >= 0)]
#[ensures(result == n)]
fn count(n: i64) -> i64 {
    let mut i = 0;
    while i < n {
        invariant!(i <= n);
        i += 1;
    }
    i
}
```

Contracts have **no runtime effect**. The attributes check their argument's
syntax at compile time and then re-emit the function unchanged, so a normal
`cargo build` or `cargo test` behaves exactly as it would without them.

## Contract reference

| Form | Where it goes | Meaning |
|------|---------------|---------|
| `#[requires(e)]` | function | Precondition. It may read the function's parameters only. |
| `#[ensures(e)]` | function | Postcondition. It may use `result` (the return value) and `old(p)` (a parameter's value on entry). |
| `invariant!(e)` | statement inside a `while`, `for` or `loop` body | Loop invariant. Expands to `()`. |

Inside a contract you may write:

- integer and boolean literals, plain variable names, and parentheses;
- unary `!` and `-`;
- arithmetic `+ - * / %`, bitwise `& | ^ << >>`, comparison
  `== != < <= > >=`, and logical `&& ||`;
- `result`, in `ensures` only;
- `old(p)`, in `ensures` only, with a single plain-variable argument (not nested).

Anything else is rejected at compile time with a diagnostic that points at the
offending sub-expression. This covers method calls, indexing, field access,
other function calls, assignments, `as` casts and similar constructs. The
rejection is deliberate: the contract language is kept small so that every
contract can be translated for the verifier.

Malformed contracts are reported with span-accurate compile errors. If a
contract attribute is applied to something other than a function (for example
a struct), the error says so, and the item is still emitted so that you don't
get a cascade of "cannot find" errors at call sites.

## Running verification

The facade does not check anything by itself. Run the verifier with:

```text
cargo invariant check                    # bounded, up to 50
cargo invariant check --bound 100        # custom bound
cargo invariant check --prove            # bounded k=10, then the unbounded tier
cargo invariant check --prove --strict   # fail if the unbounded gate trips
```

Exit codes:

| Code | Meaning |
|------|---------|
| `0` | Verified: no counterexample was found. |
| `1` | Counterexample found. The witness values that break a contract are printed. |
| `2` | Strict-mode gate tripped, or a construct is outside the supported subset. |
| `3` | Internal error. |

The default bound of 50 is the depth to which loops are unrolled. A loop that
needs more iterations is truncated, and the result is reported as bounded, not
as proven.

The planned design is a bounded pass first, then k-induction under a timeout
gate. If the gate trips, the tool reports the bounded result instead of
hanging. The k-induction tier is not implemented yet, so `--prove` currently
reports a bounded result and says that the unbounded result was not established.

## What is and is not verified

Supported today, in the verifier's MVP subset:

- integer parameters and locals (up to 64 bits) and `bool`;
- `let`, assignment and compound assignment, `if` / `else`, `while`, `loop`,
  `for` over `a..b` and `a..=b`, `break`, `continue`, `return`, and `match`
  on integers and `bool`;
- short-circuit `&&` and `||`, and `as` casts between integers and `bool`;
- the methods `abs`, `min`, `max`, `wrapping_add`, `wrapping_sub` and
  `wrapping_mul`;
- `assert!`, `assert_eq!`, `assert_ne!` (and their `debug_` forms), `panic!`
  and `unreachable!`.

Arithmetic uses **debug semantics**: an overflow is a verification failure.
`wrapping_*` operations are modelled exactly.

tpt-invariant does **not** handle:

- **memory safety or undefined behaviour.** The Rust compiler and borrow
  checker already guarantee these.
- **concurrency or thread safety.** Use the compiler's guarantees, or tools
  such as Loom.
- **non-linear arithmetic between variables** (`x * y`). Such cases are bounded
  or reported as unsupported.
- **FFI and system calls.** These are treated as black boxes that return any
  valid value.

## Status

| Area | State |
|------|-------|
| Contract macros (`requires`, `ensures`, `invariant!`) | Implemented, with syntax checks and tests (including compile-fail UI tests). |
| `cargo invariant` argument parsing and exit codes | Implemented. |
| Lowering of free functions to the CFG IR | Implemented for the MVP subset. |
| Bounded symbolic execution and verification | Implemented. Solver backend: exhaustive enumeration by default. |
| `tpt-solver` backend | Optional (feature `tpt-solver`). Depends on a pinned git revision of `tpt-solver`. |
| `requires` / `ensures` checking and `old()` | Parsed but not yet verified. |
| Callee contracts (modular verification) | Not implemented. Calls to other functions are rejected. |
| Unbounded k-induction (`--prove`) | Not implemented. |

The roadmap is in `todo.md` in the repository, and the design is in `spec.txt`.

## Crate family

| Crate | Purpose |
|-------|---------|
| `tpt-invariant` (this crate) | Facade. Re-exports the contract macros as `tpt_invariant::contracts`. |
| [`tpt-invariant-macros`](https://crates.io/crates/tpt-invariant-macros) | The proc macros `#[requires]`, `#[ensures]` and `invariant!`. |
| [`tpt-invariant-core`](https://crates.io/crates/tpt-invariant-core) | The verification engine: CFG IR, lowering, symbolic execution and solver integration. |
| [`tpt-invariant-cli`](https://crates.io/crates/tpt-invariant-cli) | The `cargo-invariant` binary (`cargo invariant check`). |

## Minimum supported Rust version

The MSRV is **1.85** (the first stable release with edition 2024). It is
checked in CI.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/tpt-solutions/tpt-invariant/blob/master/LICENSE-APACHE))
- MIT license ([LICENSE-MIT](https://github.com/tpt-solutions/tpt-invariant/blob/master/LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this work by you, as defined in the Apache-2.0 license, shall
be dual licensed as above, without any additional terms or conditions.

Copyright (c) 2026 TPT Solutions.
