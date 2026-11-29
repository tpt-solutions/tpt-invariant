# Changelog

All notable changes to the `tpt-invariant-core` crate are documented here.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
The project uses [Semantic Versioning](https://semver.org/). Before 1.0.0, minor
versions may contain breaking changes.

## [Unreleased]

### Added
- CFG intermediate representation (`cfg`): basic blocks over the MVP subset of
  integers and `bool`, with a DOT dump for debugging.
- `syn` lowering of free functions to the CFG (`lower`), with span-accurate
  "not supported in the MVP subset" errors and discovery of contracted functions.
- Crate module loader (`source`) that follows `mod` declarations with Rust 2018
  path rules.
- Bounded symbolic execution and verification-condition generation (`symbolic`),
  with debug-mode arithmetic semantics.
- Solver abstraction and neutral bit-vector query language (`solver`), with the
  exhaustive `Enumerate` backend.
- Verdicts for a function (`verify`): `Proven`, `VerifiedBounded`,
  `Counterexample`, `Unsupported` and `Unknown`.
- Optional `tpt-solver` backend (`backend_tpt`, feature `tpt-solver`), with
  answers re-checked by `tpt-solver-check`.

### Notes
- Modular verification (`requires`, `ensures`, `old()`, callee contracts) and the
  k-induction tier are not implemented yet.
- The `tpt-solver` dependency is a git revision, which crates.io does not accept.
  It must be resolved before this crate is published.
