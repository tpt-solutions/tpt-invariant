# tpt-invariant-macros

Procedural macros for **tpt-invariant**: the contract attributes `#[requires]`
and `#[ensures]`, and the loop-invariant macro `invariant!`.

This is a `proc-macro` crate, so it exports only macros. Most users should depend
on the [`tpt-invariant`](https://crates.io/crates/tpt-invariant) facade instead,
which re-exports these macros as `tpt_invariant::contracts`. Depend on this crate
directly only if you need the macros without the facade.

> **Status: pre-alpha.** The grammar is implemented and tested, including
> compile-fail tests. The macros do not verify anything by themselves; the
> verifier is run with `cargo invariant check` from
> [`tpt-invariant-cli`](https://crates.io/crates/tpt-invariant-cli).

## Contents

- [Installation](#installation)
- [The macros](#the-macros)
- [Contract grammar](#contract-grammar)
- [Errors](#errors)
- [Zero cost](#zero-cost)
- [Scope of this crate](#scope-of-this-crate)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [Contributing](#contributing)
- [License](#license)

## Installation

Use the facade (recommended):

```toml
[dependencies]
tpt-invariant = "0.1"
```

```rust
use tpt_invariant::contracts::{ensures, invariant, requires};
```

Or depend on the macros directly:

```toml
[dependencies]
tpt-invariant-macros = "0.1"
```

```rust
use tpt_invariant_macros::{ensures, invariant, requires};
```

## The macros

### `#[requires(e)]`

A precondition on a function. The expression may read the function's parameters
only.

```rust
use tpt_invariant::contracts::requires;

#[requires(x > 0 && y > 0)]
fn sum(x: i32, y: i32) -> i32 {
    x + y
}
```

### `#[ensures(e)]`

A postcondition on a function. The expression may use:

- `result`, the value returned by the function;
- `old(p)`, the value of parameter `p` on entry, where the argument is a single
  plain variable name (not nested).

```rust
use tpt_invariant::contracts::ensures;

#[ensures(result >= x && result >= y)]
fn max(x: i32, y: i32) -> i32 {
    if x > y { x } else { y }
}
```

### `invariant!(e)`

A loop invariant. Use it as a statement inside the body of a `while`, `for` or
`loop`. It expands to `()`.

```rust
use tpt_invariant::contracts::invariant;

fn count(n: i64) -> i64 {
    let mut i = 0;
    while i < n {
        invariant!(i <= n);
        i += 1;
    }
    i
}
```

## Contract grammar

| Form | Where | Meaning |
|------|-------|---------|
| `#[requires(e)]` | functions | Precondition. May read parameters only. |
| `#[ensures(e)]` | functions | Postcondition. May use `result` and `old(p)`. |
| `invariant!(e)` | loop bodies | Loop invariant. Expands to `()`. |

An expression may contain:

- integer and boolean literals, and plain variable names;
- unary `!` and `-`, and parentheses;
- binary arithmetic `+ - * / %`, bitwise `& | ^ << >>`, comparison
  `== != < <= > >=`, and logical `&& ||`;
- `result`, in `ensures` only;
- `old(p)`, in `ensures` only, with one plain-variable argument.

The following are rejected at compile time, each with a diagnostic that points
at the offending sub-expression:

- method calls (for example `x.abs()`);
- indexing (`a[i]`) and field access (`s.f`);
- calls to other functions;
- assignments;
- `as` casts;
- `result` in `requires`, and `old(..)` in `requires` or `invariant!`;
- contract attributes on anything other than a function (for example a struct).

The grammar is deliberately small. The verifier must be able to translate every
accepted contract, so anything it cannot model is refused here, at the point
where the mistake is made.

## Errors

Errors are reported with `syn`-based spans, so the compiler points at the exact
part of the contract that is wrong.

When a contract attribute is malformed, the macro emits the diagnostic **and**
re-emits the annotated function. This avoids a cascade of "cannot find function"
errors at every call site, so you see the contract error on its own.

## Zero cost

The contract attributes validate their argument and then return the annotated
function unchanged. They add no code, so normal builds, release builds and tests
are unaffected. The contracts exist for the verifier, not for the runtime.

## Scope of this crate

This crate checks only the **syntax** of the grammar above. Name resolution,
typing and lowering to the verifier's intermediate representation belong to
[`tpt-invariant-core`](https://crates.io/crates/tpt-invariant-core). The typed
contract AST is defined in the core crate, because a `proc-macro` crate cannot
export ordinary items.

## Minimum supported Rust version

The MSRV is **1.85**, checked in CI.

## Contributing

Contributions are handled through issues only. Please open an issue to report a
bug or propose a change, rather than a pull request. See
[CONTRIBUTING.md](https://github.com/tpt-solutions/tpt-invariant/blob/master/CONTRIBUTING.md).

Compile-error tests live in `tests/ui`. Their `.stderr` files depend on the
compiler version, so name the toolchain when reporting a mismatch.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](https://github.com/tpt-solutions/tpt-invariant/blob/master/LICENSE-APACHE))
- MIT license ([LICENSE-MIT](https://github.com/tpt-solutions/tpt-invariant/blob/master/LICENSE-MIT))

at your option.
