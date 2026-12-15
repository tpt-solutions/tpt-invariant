# tpt-invariant

[![CI](https://github.com/tpt-solutions/tpt-invariant/actions/workflows/ci.yml/badge.svg)](https://github.com/tpt-solutions/tpt-invariant/actions/workflows/ci.yml)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)
[![MSRV 1.85](https://img.shields.io/badge/MSRV-1.85-orange.svg)](#minimum-supported-rust-version)

A lightweight, zero-FFI, native Rust verifier for logical correctness:
arithmetic, bounds, state transitions and user-defined contracts.

> **Status: pre-alpha.** The contract macros work, and `cargo invariant check`
> runs bounded verification, a k-induction step (`--prove`), and modular checks
> of calls through contracts, on a small subset of Rust.
> Nothing is published to crates.io yet, so install from a source checkout for
> now. See [Status](#status).

## Contents

- [Vision](#vision)
- [Contracts](#contracts)
- [Installation](#installation)
- [Running verification](#running-verification)
- [Running in CI](#running-in-ci)
- [What is and is not verified](#what-is-and-is-not-verified)
- [Status](#status)
- [Workspace layout](#workspace-layout)
- [Building and testing](#building-and-testing)
- [Contributing](#contributing)
- [Documentation](#documentation)
- [Minimum supported Rust version](#minimum-supported-rust-version)
- [License](#license)

## Vision

- **Fast to install.** The CLI is a single small binary. There is no C++ or Z3
  dependency in the default build.
- **Rust-native.** Rust's borrow checker and type system already guarantee
  memory and thread safety, so tpt-invariant checks only logical correctness.
- **Gated unbounded.** Bounded checking is fast but incomplete. Unbounded
  checking is complete but can be slow. The tool runs a bounded pass first, then
  tries k-induction under a timeout gate. If the gate trips, it reports a
  bounded result instead of hanging.

## Contracts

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

- `#[requires(e)]`: precondition over the parameters.
- `#[ensures(e)]`: postcondition. It may use `result` and `old(param)`.
- `invariant!(e)`: loop invariant, used inside a loop body. It expands to `()`.

Contracts have no runtime effect. Malformed contracts produce compile errors
that point at the offending part of the expression.

## Installation

The crates are not on crates.io yet. Build the CLI from a checkout:

```sh
git clone https://github.com/tpt-solutions/tpt-invariant.git
cd tpt-invariant
cargo install --path crates/tpt-invariant-cli
```

Once published, this will be `cargo install tpt-invariant-cli`.

In your project, add the facade:

```toml
[dependencies]
tpt-invariant = "0.1"   # once published; until then, use a path or git dependency
```

## Running verification

```text
cargo invariant check                    # bounded, up to 50
cargo invariant check --bound 100        # custom bound
cargo invariant check --prove            # bounded at k=10, then k-induction for loops with invariants
cargo invariant check --prove --strict   # fail (exit 2) if the unbounded gate trips
cargo invariant check --function max     # one function only
cargo invariant check -p my-crate        # one package of a workspace
cargo invariant check --timeout 10       # seconds allowed for each solver query (default 2)
cargo invariant check --format json      # machine-readable output
cargo invariant check --format sarif     # SARIF 2.1.0 for GitHub code scanning
cargo invariant check -p my-crate --reproducers src/invariant_reproducers.rs
                                         # a test per counterexample; see below
cargo invariant check --color never      # plain text (auto colours a terminal unless NO_COLOR is set)
cargo invariant watch --prove            # check now, then again on each change to a source file
cargo invariant check --suggest          # a requires bound that would prove each counterexample
cargo invariant check --proof-summary proof.json   # what was run, and each function's result
```

`check` reads `src/lib.rs` (or `src/main.rs`), lowers each function with a
contract, and reports one verdict per function:

```text
fn max: proven
fn count: bounded verification up to k=50; a loop reached the bound
fn sub: counterexample: <vc>
    x = 0
    y = 1
fn fetch: unsupported: <reason>
```

Exit codes:

| Code | Meaning |
|------|---------|
| `0` | Verified, with no counterexample. Bounded results count as verified unless `--strict` is set. |
| `1` | Counterexample found. It takes priority over other results. |
| `2` | Strict-mode gate tripped, a bounded result under `--strict`, an unsupported function, or an unknown answer. |
| `3` | Internal error. |

By default the solver backend is exhaustive enumeration, which is exact but
only decides functions with few input bits (20 by default). The optional
`tpt-solver` feature selects the [`tpt-solver`](https://github.com/tpt-solutions/tpt-solver)
backend for larger queries. It is built from this repository, not from crates.io:

```sh
cargo install --path crates/tpt-invariant-cli --features tpt-solver
```

## Running in CI

This repository is also a composite GitHub Action. It builds `cargo-invariant`
from the same checkout as the action ref, so the verifier version always matches
the ref you pin:

```yaml
- uses: actions/checkout@v4
- uses: tpt-solutions/tpt-invariant@master   # pin a tag or commit once one exists
  with:
    args: --prove --strict                   # default: --prove
    features: ""                             # or tpt-solver for the solver backend
    working-directory: .                     # the package or workspace to check
```

A counterexample or a strict-mode failure fails the step, using the exit codes above.

### Proof summary

`--proof-summary <PATH>` writes a JSON record of the run for a review or an
audit: the tool version, the backend (`enumerate` or `tpt-solver`), the bound and
timeout, and for each function its status, its VC count and the callees it
assumes. It records no absolute paths or timestamps. Two runs of the same code
with the same options give the same summary, except where a query hits
the timeout.

### Suggested bounds

`--suggest` finds, for each counterexample, an upper bound on one integer
parameter under which the function is proven, and prints it as a `requires`
attribute:

```text
fn add_ten: counterexample: assertion `ensures result < 100` may fail (at src/lib.rs:21)
    x = 90
    suggestion: add #[requires(x < 90)] to prove it
```

Each suggestion is checked: the verifier re-runs with the bound added, and only a
proof is suggested. The search covers parameters up to 32 bits and one bound at
a time. A function that needs a bound on two parameters, or a lower bound, gets
no suggestion. Suggestions cost extra verification runs, which is why the flag
is opt-in.

### Reproducer tests

`--reproducers <PATH>` writes a Rust test module with one test per
counterexample. Each test calls the function with the witness values and fails
while the counterexample stands, so it is a regression test: it passes once the
code is fixed. Overflow, division by zero and failed assertions become "the call
does not panic". Violated `ensures` clauses become "the ensures clause holds for
the result". Loop invariants and functions that are not at the crate root, or
take non-integer parameters, are listed as skipped in the file.

To use it, include the module under `#[cfg(test)]` at the crate root:

```rust
// src/lib.rs
#[cfg(test)]
mod invariant_reproducers;
```

To show findings in GitHub code scanning, write the SARIF report to a file and
upload it. The upload step runs even when the check fails:

```yaml
- uses: actions/checkout@v4
- uses: tpt-solutions/tpt-invariant@master
  with:
    sarif-file: ${{ github.workspace }}/invariant.sarif
- uses: github/codeql-action/upload-sarif@v3
  if: always() && hashFiles('invariant.sarif') != ''
  with:
    sarif_file: invariant.sarif
```

SARIF file paths are relative to the directory the check runs in. Leave
`working-directory` at the repository root, or the annotations will not match
the files in the repository.

## What is and is not verified

Supported today, in the verifier's MVP subset:

- integers up to 64 bits, and `bool`;
- `let`, assignment and compound assignment, `if` / `else`, `while`, `loop`,
  `for` over `a..b` and `a..=b`, `break`, `continue`, `return`, and `match` on
  integers and `bool`;
- short-circuit `&&` and `||`, and `as` casts between integers and `bool`;
- `abs`, `min`, `max`, `wrapping_add`, `wrapping_sub` and `wrapping_mul`;
- `assert!`, `assert_eq!`, `assert_ne!` (and `debug_` forms), `panic!` and `unreachable!`.
- fixed-size arrays (`[T; N]`, up to 256 elements): literals, indexing with a
  bounds check on every access, element writes, `len()`. Slices and `Vec` are not
  supported yet.

Arithmetic uses **debug semantics**: an overflow is a verification failure.
`wrapping_*` operations are modelled exactly.

tpt-invariant does **not** handle:

- memory safety or undefined behaviour (the Rust compiler does this);
- concurrency or thread safety (the compiler and tools such as Loom do this);
- non-linear arithmetic between variables (`x * y`). These are bounded or
  reported as unsupported;
- FFI and system calls. These are treated as black boxes that return any valid value.

## Status

| Area | State |
|------|-------|
| Contract macros (`requires`, `ensures`, `invariant!`) with syntax checks | Done, with compile-pass and compile-fail tests. |
| `cargo invariant check` options, output and exit codes | Done. |
| Lowering of free functions to the CFG IR | Done for the MVP subset. |
| Bounded symbolic execution and verification | Done. Default solver: enumeration. |
| `tpt-solver` backend | Optional. Limited by the bit-vector coverage of `tpt-solver`; depends on a pinned git revision. |
| Counterexample witnesses | Done. |
| `requires` / `ensures` checking and `old()` | Done. |
| Callee contracts (modular verification) | Done for calls to contracted functions in the same crate. Other calls are rejected. |
| k-induction (`--prove` unbounded tier) | Done for a single, non-nested loop with invariants. Other loops stay bounded. |
| `-p` / `--package` selection and workspace members | Done. |
| Publishing to crates.io | Not yet. Crate names, metadata and READMEs are ready; `tpt-invariant-core` needs its git dependency resolved first. |

The roadmap is in [`todo.md`](todo.md), and the design is in [`spec.txt`](spec.txt).

## Workspace layout

| Crate | Purpose |
|-------|---------|
| [`tpt-invariant`](crates/tpt-invariant/) | User-facing facade. Re-exports the macros as `tpt_invariant::contracts`. |
| [`tpt-invariant-macros`](crates/tpt-invariant-macros/) | Proc macros `#[requires]`, `#[ensures]`, `invariant!`. |
| [`tpt-invariant-core`](crates/tpt-invariant-core/) | Verification engine: IR, lowering, symbolic execution, solver integration. |
| [`tpt-invariant-cli`](crates/tpt-invariant-cli/) | The `cargo-invariant` binary (`cargo invariant check`). |

Each crate has its own README and CHANGELOG.

## Building and testing

```sh
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
cargo deny check licenses
```

To check the optional backend, add `--features tpt-solver` to a build of the CLI
or the core crate. That needs network access to the pinned `tpt-solver` git revision.

## Contributing

Contributions are handled through issues only. Please open an issue to report a
bug, ask a question or propose a change, rather than a pull request. The
roadmap is in `todo.md` and the design is in `spec.txt`. See
[CONTRIBUTING.md](CONTRIBUTING.md) for details.

Please report any `.stderr` mismatch in the compile-fail tests with the
toolchain you used, since those files depend on the compiler version.

## Documentation

- Crate READMEs: [facade](crates/tpt-invariant/README.md),
  [macros](crates/tpt-invariant-macros/README.md),
  [core](crates/tpt-invariant-core/README.md),
  [CLI](crates/tpt-invariant-cli/README.md).
- Contract language reference: [docs/contracts.md](docs/contracts.md).
- Verification tiers, verdicts and exit codes: [docs/tiers.md](docs/tiers.md).
- Changelog for the workspace: [CHANGELOG.md](CHANGELOG.md).
- API docs: `cargo doc --workspace --no-deps --open`.

## Minimum supported Rust version

The MSRV is **1.85** (the first stable release with edition 2024). It is
enforced in CI.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this work by you, as defined in the Apache-2.0 license, shall
be dual licensed as above, without any additional terms or conditions.

Dependencies must be licensed under MIT, BSD, ISC, Unlicense, or
`MIT OR Apache-2.0`. Apache-2.0-only dependencies are not allowed; `cargo deny`
enforces this.

Copyright (c) 2026 TPT Solutions.
