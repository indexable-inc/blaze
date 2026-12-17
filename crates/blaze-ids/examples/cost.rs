//! What [`ContentId::of_each`] and [`ContentId::of_array`] cost beside [`ContentId::of`] one input
//! at a time, at the input lengths blaze hashes most (16, 64, 256 and 1024 bytes): nanoseconds
//! an input, best of a few rounds, and the ratio. Every ID is checked equal to `of`'s first.
//!
//! A measurement tool, not a test. Run:
//! `cargo run --release -p blaze-ids --example cost`

#![forbid(unsafe_code)]

use std::{hint::black_box, time::Instant};

use blaze_ids::ContentId;

const DOMAIN: &str = "blaze v2 cost example 1";

/// Inputs a round hashes.
const COUNT: usize = 3 * 1365;

/// Rounds a measurement takes the best of.
const ROUNDS: usize = 9;

/// The best wall time of `ROUNDS` runs of `run`, in nanoseconds an input.
fn best(mut run: impl FnMut()) -> f64 {
    let mut best = f64::MAX;
    for _ in 0..ROUNDS {
        let start = Instant::now();
        run();
        best = best.min(start.elapsed().as_nanos() as f64 / COUNT as f64);
    }
    assert!(best > 0.0, "measurement below clock resolution");
    best
}

fn main() {
    println!("{:>6} {:>12} {:>12} {:>8} {:>14} {:>8}", "bytes", "of ns", "of_each ns", "ratio", "of_array<3> ns", "ratio");
    for len in [16usize, 64, 256, 1024] {
        let bytes: Vec<u8> = (0u8..251).cycle().take(len * COUNT).collect();
        let inputs: Vec<&[u8]> = bytes.chunks(len).collect();
        let alone: Vec<ContentId> = inputs.iter().map(|it| ContentId::of(DOMAIN, it)).collect();
        let mut out = vec![ContentId::default(); COUNT];
        ContentId::of_each(DOMAIN, &inputs, &mut out).expect("one slot an input");
        assert_eq!(out, alone, "of_each at {len} B");
        for (group, expected) in inputs.as_chunks::<3>().0.iter().zip(alone.as_chunks::<3>().0) {
            assert_eq!(ContentId::of_array(DOMAIN, *group), *expected, "of_array at {len} B");
        }

        let of = best(|| {
            for (slot, input) in out.iter_mut().zip(&inputs) {
                *slot = ContentId::of(DOMAIN, black_box(input));
            }
            black_box(&out);
        });
        let each = best(|| {
            ContentId::of_each(DOMAIN, black_box(&inputs), &mut out).expect("one slot an input");
            black_box(&out);
        });
        let array = best(|| {
            for (slots, group) in out.as_chunks_mut::<3>().0.iter_mut().zip(inputs.as_chunks::<3>().0) {
                *slots = ContentId::of_array(DOMAIN, *group);
            }
            black_box(&out);
        });
        println!("{len:>6} {of:>12.1} {each:>12.1} {:>8.2} {array:>14.1} {:>8.2}", of / each, of / array);
    }
}
