//! Fixed-size arrays: indexing with bounds checks, element writes and `len()`.
//! `cargo invariant check` on this crate must prove `second` and `length`,
//! and report `at` and `scribble` as counterexamples, each with a witness
//! that fails when run. The tests that check this corpus are in
//! `crates/tpt-invariant-cli/tests/cli.rs`.

#![allow(clippy::must_use_candidate)] // Demo functions are called from `main` for their output.

use tpt_invariant::contracts::{ensures, requires};

/// Proven: the index is required to be in bounds.
#[requires(i < 4)]
#[ensures(result <= 9)]
pub fn second(a: [u8; 4], i: usize) -> u8 {
    let v = a[i];
    if v > 9 { 9 } else { v }
}

/// Proven: `len` is the array length.
#[requires(true)]
#[ensures(result == 3)]
pub fn length(a: [u8; 3]) -> usize {
    a.len()
}

/// Index out of bounds when `i >= 3`.
#[requires(true)]
pub fn at(a: [u8; 3], i: usize) -> u8 {
    a[i]
}

/// The element write is fine, but `200 + 100` overflows `u8`.
#[requires(true)]
pub fn scribble(i: usize) -> u8 {
    let mut a = [0u8; 4];
    a[i] = 200;
    a[i] + 100
}

/// The corpus is checked by `cargo invariant check`, not run. This `main`
/// only keeps `cargo test --workspace` building the example.
fn main() {
    println!("run `cargo invariant check` in this crate to see the results");
}
