# Changelog

All notable changes to this project are documented here.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
The project uses [Semantic Versioning](https://semver.org/). Before 1.0.0, minor
versions may contain breaking changes.

## [Unreleased]

### Added
- Fixed-size arrays of integers and `bool` (`[T; N]`, up to 256 elements):
  literals, `[e; N]`, indexing and element writes with a bounds check on each
  access, `a.len()`, and whole-array `let` and assignment. Arrays are scalarised
  in the lowering, with one new IR rvalue, `Rvalue::Ite`. The example corpus is
  `crates/tpt-invariant/examples/arrays.rs`.
- CFG IR (`tpt-invariant-core::cfg`) and `syn` lowering of free functions for the
  MVP subset (`tpt-invariant-core::lower`), with a DOT dump and span-accurate
  "not supported in the MVP subset" errors.
- Workspace with four crates: `tpt-invariant` (facade), `tpt-invariant-macros`,
  `tpt-invariant-core` (skeleton), and `tpt-invariant-cli` (`cargo-invariant`).
- Contract macros `#[requires]`, `#[ensures]` and `invariant!`, with a syntactic
  grammar check and span-accurate compile errors. The contracts are erased at
  build time.
- `cargo invariant check` argument parsing (`--prove`, `--strict`, `--bound`,
  `--timeout`, `-p`, `--function`, `--format`) with the documented exit codes.
- Modular verification: a call to a contracted function in the same crate is
  checked through its `requires` (asserted) and `ensures` (assumed about a fresh
  result). A proven caller that relies on an unproven callee is reported as
  unsupported.
- Bounded verification of contracted functions, with counterexample witnesses,
  `requires`/`ensures`/`old()`, and `invariant!` checks at loop headers.
- Tier 2: a k-induction step under `--prove` for a single non-nested loop,
  with invariants and the `--timeout` gate. A failing step stays bounded.
- Workspace support: `-p` selects a package, and all workspace members are checked
  by default, using `cargo metadata`.
- Examples in `crates/tpt-invariant/examples/` (a verified corpus and a known-bug
  corpus), CLI integration and golden-output tests, and docs in `docs/`.

### Fixed
- Exploration no longer grows without limit. Every leaf counts against the path
  budget, and a term over 1,000 nodes cuts its path. Both give a bounded result.
  Before this, a loop whose values feed into each other could exhaust memory.
- Licensing: `MIT OR Apache-2.0`, `deny.toml` license policy, MSRV 1.85.
- CI workflow (fmt, clippy, test, cargo-deny on Linux, Windows and macOS; MSRV check).
