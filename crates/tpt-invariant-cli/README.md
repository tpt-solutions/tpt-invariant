# tpt-invariant-cli

`cargo invariant`: the command-line front end for **tpt-invariant**, a
lightweight, zero-FFI, native Rust verifier for logical correctness. It checks
the contracts (`#[requires]`, `#[ensures]`, `invariant!`) in your crate and
reports proofs, bounded results and counterexamples.

The package installs a single binary, `cargo-invariant`. Cargo finds it on your
`PATH` and runs it as a subcommand.

> **Status: pre-alpha.** `cargo invariant check` runs the bounded verifier on the
> MVP subset of Rust. The unbounded tier (`--prove`) is not implemented yet, so
> the tool reports a bounded result when it cannot establish one. See
> [Status](#status).

## Contents

- [Installation](#installation)
- [Quick start](#quick-start)
- [Usage](#usage)
- [Options](#options)
- [Output](#output)
- [Exit codes](#exit-codes)
- [Backends and features](#backends-and-features)
- [What is checked](#what-is-checked)
- [Status](#status)
- [Crate family](#crate-family)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [Contributing](#contributing)
- [License](#license)

## Installation

```sh
cargo install tpt-invariant-cli
```

This installs `cargo-invariant`. Check that Cargo can see it:

```sh
cargo invariant --version
```

The install is a single small binary with no C++ or Z3 dependency.

## Quick start

Add the facade to the crate you want to verify:

```toml
[dependencies]
tpt-invariant = "0.1"
```

Annotate your functions:

```rust
use tpt_invariant::contracts::{ensures, requires};

#[requires(x > 0 && y > 0)]
#[ensures(result >= x && result >= y)]
pub fn max(x: i32, y: i32) -> i32 {
    if x > y { x } else { y }
}
```

Then, from the crate's directory:

```sh
cargo invariant check
```

The tool reads `src/lib.rs`, or `src/main.rs` if there is no library. It loads
the whole module tree, lowers every function that carries a contract, and
verifies each one.

## Usage

```text
cargo invariant check [OPTIONS]
```

Examples:

```sh
cargo invariant check                    # bounded verification, up to 50 iterations
cargo invariant check --bound 100        # deeper bounded verification
cargo invariant check --prove            # quick pass at k=10, then the unbounded tier
cargo invariant check --prove --strict   # treat an unbounded gate trip as a failure
cargo invariant check --function max     # check one function only
cargo invariant check --timeout 5        # wall-clock gate for the unbounded tier, in seconds
```

## Options

| Option | Default | Meaning |
|--------|---------|---------|
| `--bound <N>` | `50` | Bounded-verification depth: the number of times each block may be visited on a path. Must be at least 1. |
| `--prove` | off | Run a quick bounded pass at `k = 10`, then attempt k-induction under the timeout gate. |
| `--strict` | off | With `--prove`: fail (exit `2`) if the unbounded gate trips, instead of degrading to a bounded result. |
| `--timeout <SECS>` | `2` | Wall-clock gate for the inductive step, in seconds. Must be at least 1. |
| `--function <NAME>` | all | Check only the function with this name. |
| `-p, --package <SPEC>` | current | Package to check. Selecting a package with `-p` is not implemented yet. |
| `--format <FORMAT>` | `text` | Output format: `text` or `json`. |

Run `cargo invariant check --help` for the full list.

## Output

Each contracted function gets one line:

```text
fn max: proven
fn count: bounded verification up to k=50; a loop reached the bound
fn sub: counterexample: <vc>
    x = 0
    y = 1
fn fetch: unsupported: <reason>
```

A counterexample lists the parameter values that break the contract. A
`bounded` result says how deep the verifier looked. With `--prove`, the note
states that the unbounded result was not established.

## Exit codes

| Code | Meaning |
|------|---------|
| `0` | Verified: no counterexample was found. Includes bounded results, unless `--strict` is set. |
| `1` | Counterexample found. A counterexample wins over any other result. |
| `2` | Strict-mode gate tripped, a bounded result under `--strict`, an unsupported function, or an unknown answer. |
| `3` | Internal error. |

These codes are what you need for CI. Use `--strict` when a bounded result
should fail the build.

## Backends and features

| Feature | Default | Effect |
|---------|---------|--------|
| `tpt-solver` | off | Uses the [`tpt-solver`](https://github.com/tpt-solutions/tpt-solver) backend instead of enumeration. Needs a build of the pinned `tpt-solver` revision. |

By default the verifier uses **exhaustive enumeration**. It is exact, but only
decides functions with a small number of input bits (20 total by default). Any
larger query is reported as unknown. The `tpt-solver` feature is the route to
larger functions, once that backend covers the queries the engine produces.

The `tpt-solver` feature depends on a git revision of `tpt-solver`, so it is
built from a source checkout of this repository rather than from crates.io:

```sh
cargo install --path crates/tpt-invariant-cli --features tpt-solver
```

## What is checked

The verifier handles the MVP subset of Rust. In short:

- integer types up to 64 bits, and `bool`;
- locals, `if`, `while`, `loop`, `for` over ranges, `match` on integers and
  `bool`, `break`, `continue`, `return`;
- `assert!`, `assert_eq!`, `assert_ne!`, `panic!`, `unreachable!`;
- `abs`, `min`, `max`, `wrapping_*` methods, and `as` casts between integers and `bool`.

Arithmetic uses **debug semantics**. An overflow is a verification failure, so
the same code that passes in release can fail here.

Functions outside the subset are reported as `unsupported`, with the location of
the construct. They are not silently skipped.

Not handled, by design: memory safety and undefined behaviour (the compiler does
this), concurrency, FFI and system calls (treated as black boxes), and non-linear
arithmetic between variables (`x * y`, bounded or reported as unsupported).

## Status

| Area | State |
|------|-------|
| `cargo invariant check` argument parsing and exit codes | Done. |
| Bounded verification on the MVP subset | Done. |
| Counterexample witnesses | Done. |
| `--prove` (quick pass at k=10) | Runs the bounded pass. |
| `--prove` unbounded tier (k-induction) | Not implemented. Reports the bounded result and says so. |
| `--strict` behaviour | Implemented on top of the bounded result. |
| `-p` / `--package` selection | Not implemented. |
| `requires` / `ensures` checking and callee contracts | Not implemented yet. See [`tpt-invariant-core`](https://crates.io/crates/tpt-invariant-core). |

## Crate family

| Crate | Purpose |
|-------|---------|
| [`tpt-invariant`](https://crates.io/crates/tpt-invariant) | Facade. The contract macros as `tpt_invariant::contracts`. |
| [`tpt-invariant-macros`](https://crates.io/crates/tpt-invariant-macros) | The proc macros `#[requires]`, `#[ensures]` and `invariant!`. |
| [`tpt-invariant-core`](https://crates.io/crates/tpt-invariant-core) | The verification engine. |
| `tpt-invariant-cli` (this crate) | The `cargo-invariant` binary. |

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
