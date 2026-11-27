# Contributing to tpt-invariant

Thanks for your interest in tpt-invariant. Contributions are handled through
issues only: please do not open pull requests. Open an issue to report a bug,
ask a question, or propose a change.

## Before you open an issue

- For anything beyond a small fix, describe the problem and the approach you
  have in mind so we can agree on it first. The roadmap is in `todo.md` and the
  design is in `spec.txt`.
- The project's scope is deliberate. Memory safety, concurrency and FFI are out
  of scope (see `spec.txt`, section 6).

## Development

```sh
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all
cargo deny check licenses
```

- The minimum supported Rust version is 1.85. Do not use newer language or
  library features without raising it in `Cargo.toml` and `clippy.toml`.
- Compile-error tests live in `crates/tpt-invariant-macros/tests/ui`. Their
  `.stderr` files are compiler-version sensitive. When reporting a problem with
  them, say which toolchain you used.
- New dependencies must be licensed under MIT, BSD, ISC, Unlicense or
  `MIT OR Apache-2.0`. Run `cargo deny check licenses` before suggesting one.

## License

The project is licensed under `MIT OR Apache-2.0`. Any contribution you submit
through an issue is understood to be licensed under the same terms, without
additional conditions.
