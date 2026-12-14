//! Binary search over all `u8` values, with a loop invariant that makes it
//! provable for every target.
//!
//! The default backend cannot decide the three-variable queries here, and the
//! default run reports `bounded`. The proof needs the solver backend
//! (`--features tpt-solver`, with `--prove`, about 15 seconds at the default
//! per-query limit).
//!
//! `cargo invariant check` walks only the package's library and binary
//! targets, not `examples/`, so it does not check this file. To check it, copy
//! the functions into a `src/main.rs` of a scratch package and run
//! `cargo invariant check --prove --features tpt-solver` there. The example is
//! kept out of the default corpus for that reason.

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
