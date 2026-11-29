# Changelog

All notable changes to the `tpt-invariant` crate are documented here.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
The project uses [Semantic Versioning](https://semver.org/). Before 1.0.0, minor
versions may contain breaking changes.

## [Unreleased]

### Added
- Facade crate that re-exports the contract macros as `tpt_invariant::contracts`
  (`requires`, `ensures`, `invariant`).
- Crate-level documentation with an example contract.

### Changed
- `readme` now points at this crate's own `README.md` instead of the workspace root.
- `keywords` now lists `static-analysis` in place of `smt`, since the facade does
  not invoke a solver itself.
