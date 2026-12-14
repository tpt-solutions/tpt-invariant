# Changelog

All notable changes to the `tpt-invariant-cli` crate are documented here.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
The project uses [Semantic Versioning](https://semver.org/). Before 1.0.0, minor
versions may contain breaking changes.

## [Unreleased]

### Added
- `cargo-invariant` binary, run as `cargo invariant check`.
- Options `--bound`, `--prove`, `--strict`, `--timeout`, `--function`, `-p` /
  `--package` and `--format` (`text` or `json`).
- Documented exit codes: `0` verified, `1` counterexample, `2` strict-gate trip or
  unsupported, `3` internal error.
- Bounded verification of contracted functions in the crate, with counterexample
  witnesses in text and JSON output.
- Optional `tpt-solver` feature, which selects the `tpt-solver` backend. The
  default backend is exhaustive enumeration.
- `--format sarif`: SARIF 2.1.0 output for GitHub code scanning. Findings carry
  their rule, level, witness and, for counterexamples, the failing line.
- `cargo invariant watch`: runs `check` now, then again each time a `.rs` file
  under the crate's source directories changes. Takes the same options as `check`.
  Polls the files every half second, so it needs no extra dependency.
- `--proof-summary <PATH>`: a JSON record of the run (tool version, backend,
  options, and each function's status, VC count and assumed callees).
- `--suggest`: for each counterexample, the largest upper bound on one integer
  parameter that makes the function proven, as a `#[requires(...)]` attribute.
  Each suggestion is verified before it is printed.
- `--reproducers <PATH>`: writes a test module with one test per counterexample
  (for a crate-root function with integer or `bool` parameters). Each test fails
  while the counterexample stands.
- Crate-level README and this changelog.

### Notes
- `--prove` runs the bounded pass at k=10 but the k-induction tier is not
  implemented, so the unbounded result is never established.
- `-p` / `--package` is accepted but not implemented yet.
- The `tpt-solver` feature depends on a git revision, which crates.io does not
  accept. It must be resolved before this crate is published.
