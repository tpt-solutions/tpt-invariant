# Changelog

All notable changes to the `tpt-invariant-macros` crate are documented here.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
The project uses [Semantic Versioning](https://semver.org/). Before 1.0.0, minor
versions may contain breaking changes.

## [Unreleased]

### Added
- `#[requires(e)]` and `#[ensures(e)]` function attributes, with `result` and
  `old(p)` in postconditions.
- `invariant!(e)` loop-invariant macro, which expands to `()`.
- Syntactic grammar check with span-accurate compile errors. Method calls,
  indexing, field access, function calls, assignments and `as` casts are rejected.
- A malformed contract still re-emits its function, so call sites do not
  produce a cascade of errors.
- Compile-pass and compile-fail (`trybuild`) tests, including the loop-invariant
  case and the `result` / `old` placement rules.
- Crate-level README and this changelog.
