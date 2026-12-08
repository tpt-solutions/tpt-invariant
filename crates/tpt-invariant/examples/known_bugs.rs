//! Functions with real bugs. `cargo invariant check` must report each one as a
//! counterexample, with a witness that fails when the code runs. Functions are
//! checked only when they carry a contract, so `requires(true)` opts a function
//! in. The tests that check this corpus are in
//! `crates/tpt-invariant-cli/tests/cli.rs`.

#![allow(clippy::must_use_candidate)] // Demo functions are called from `main` for their output.

use tpt_invariant::contracts::{ensures, invariant, requires};

/// Overflows at `u8::MAX`.
#[requires(true)]
pub fn increment(x: u8) -> u8 {
    x + 1
}

/// The postcondition fails for `x` in `90..100`.
#[requires(x < 100)]
#[ensures(result < 100)]
pub fn add_ten(x: u8) -> u8 {
    x + 10
}

/// Divides by zero when `b == 0`.
#[requires(true)]
pub fn quotient(a: i8, b: i8) -> i8 {
    a / b
}

/// The invariant is false from the tenth iteration on.
#[requires(true)]
pub fn stops_early() -> u8 {
    let mut i: u8 = 0;
    while i < 20 {
        invariant!(i < 10);
        i += 1;
    }
    i
}

/// The corpus is checked by `cargo invariant check`, not run. This `main`
/// only keeps `cargo test --workspace` building the example.
fn main() {
    println!("run `cargo invariant check` in this crate to see the counterexamples");
}
