//! Binary search over all `u8` values, with a loop invariant that makes it
//! provable for every target.
//!
//! The default backend cannot decide the three-variable queries here, and the
//! default run reports `bounded`. Verify it with the solver backend:
//!
//! ```text
//! cargo invariant check --prove --features tpt-solver
//! ```
//!
//! That proof takes about 80 seconds. It is kept out of the default corpus
//! for that reason.

#![allow(clippy::must_use_candidate)] // Demo functions are called from `main` for their output.

use tpt_invariant::contracts::{ensures, invariant, requires};

/// Returns `target`, found by bisection.
#[requires(true)]
#[ensures(result == target)]
pub fn search(target: u8) -> u8 {
    let mut lo: u8 = 0;
    let mut hi: u8 = 255;
    while lo < hi {
        invariant!(lo <= target && target <= hi);
        let mid = lo + (hi - lo) / 2;
        if mid < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

fn main() {
    println!("search(42) = {}", search(42));
}
