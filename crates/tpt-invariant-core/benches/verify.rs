//! Timing of the default pipeline: lowering, VC generation, and the
//! enumeration backend, on small contracted functions. Run with
//! `cargo bench -p tpt-invariant-core`.

#![allow(missing_docs)]

use criterion::{Criterion, black_box, criterion_group, criterion_main};
use tpt_invariant_core::lower::lower_fn;
use tpt_invariant_core::solver::Enumerate;
use tpt_invariant_core::symbolic::Options;
use tpt_invariant_core::verify::verify_body;

const MAX: &str = "
    #[ensures(result >= a && result >= b)]
    fn max(a: u8, b: u8) -> u8 { if a > b { a } else { b } }";

const CAP: &str = "
    #[ensures(result <= hi)]
    #[ensures(x > hi || result == x)]
    fn cap(x: u8, hi: u8) -> u8 { if x > hi { hi } else { x } }";

const COUNT_UP: &str = "
    fn count_up(n: u8) -> u8 {
        let mut i: u8 = 0;
        while i < n {
            invariant!(i <= n);
            i += 1;
        }
        i
    }";

fn bench_verify(c: &mut Criterion) {
    let cases = [("max", MAX), ("cap", CAP), ("count_up", COUNT_UP)];
    for (name, src) in cases {
        let item: syn::ItemFn = syn::parse_str(src).expect("benchmark source parses");
        let body = lower_fn(&item).expect("benchmark source lowers");
        c.bench_function(&format!("verify/{name}"), |b| {
            b.iter(|| {
                let mut solver = Enumerate { max_bits: 16 };
                black_box(verify_body(
                    black_box(&body),
                    &mut solver,
                    &Options::default(),
                ))
            });
        });
    }
}

criterion_group!(benches, bench_verify);
criterion_main!(benches);
