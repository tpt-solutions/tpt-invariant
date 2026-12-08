//! Contracted functions that `cargo invariant check` verifies.
//!
//! Run the demo with `cargo run -p tpt-invariant --example contracts`, and
//! verify the contracts with `cargo invariant check` from this crate's
//! directory. The contracts have no runtime effect. The contract language is
//! described in `docs/contracts.md`, and the verdicts are in `docs/tiers.md`.

#![allow(clippy::must_use_candidate)] // Demo functions are called from `main` for their output.

use tpt_invariant::contracts::{ensures, invariant, requires};

/// The larger of two values.
#[ensures(result >= a && result >= b)]
#[ensures(result == a || result == b)]
pub fn max(a: u8, b: u8) -> u8 {
    if a > b { a } else { b }
}

/// The absolute value. `i8::MIN` has no positive counterpart, so it is excluded.
#[requires(x > -128)]
#[ensures(result >= 0)]
pub fn abs(x: i8) -> i8 {
    if x < 0 { -x } else { x }
}

/// Caps `x` at `hi`.
#[ensures(result <= hi)]
#[ensures(x > hi || result == x)]
pub fn cap(x: u8, hi: u8) -> u8 {
    if x > hi { hi } else { x }
}

/// Doubles `x`, then caps the result at 200. The call to `cap` is checked
/// through its contract: its `ensures` clause gives the bound.
#[requires(x < 100)]
#[ensures(result <= 200)]
pub fn double_capped(x: u8) -> u8 {
    cap(x * 2, 200)
}

/// Counts up to `n`. The invariant holds on every arrival at the loop header,
/// and it is what lets `--prove` check the loop for every `n`.
#[ensures(result == n)]
pub fn count_up(n: u8) -> u8 {
    let mut i: u8 = 0;
    while i < n {
        invariant!(i <= n);
        i += 1;
    }
    i
}

/// Euclid's algorithm. Nothing in the contract depends on the loop result, so
/// it is checked for safety only: no overflow and no division by zero.
/// `requires(true)` opts it into checking.
#[requires(true)]
pub fn gcd(mut a: u8, mut b: u8) -> u8 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

/// Runs each contracted function on a few inputs.
fn main() {
    println!("max(3, 7) = {}", max(3, 7));
    println!("abs(-5) = {}", abs(-5));
    println!("cap(200, 100) = {}", cap(200, 100));
    println!("double_capped(60) = {}", double_capped(60));
    println!("count_up(9) = {}", count_up(9));
    println!("gcd(84, 36) = {}", gcd(84, 36));
}
