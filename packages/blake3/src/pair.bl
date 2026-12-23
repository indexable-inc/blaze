//! Two compressions in general registers, alternating Gs between the two states, so the core has eight independent chains a half-round where one
//! compression has four. [`crate::Pair::Interleaved`]'s form of a batch two wide (two chunks,
//! two parents), against two lanes of `core::simd` ([`crate::Pair::Lanes`]): two lanes fill half
//! a NEON register and pay two instructions a rotation by 12 or 7 (`shl`, `usra`), where a
//! general register rotates in one (`ror`) on more units (on the owner's M5 Max a block a lane
//! took 58.9 ns at two lanes, 56.2 ns alone in general registers: coordinator, 2026-11-20).
//!
//! The scalar twin is [`crate::compress`] run twice; `tests` holds each lane to it.

use crate::{initial_state, scalar_g, word_rounds};

type Word = (u32, u32);

#[inline(always)]
fn interleave(left: &[u32; 16], right: &[u32; 16]) -> [Word; 16] {
    let mut words = [(0, 0); 16];
    for (word, (&l, &r)) in words.iter_mut().zip(left.iter().zip(right)) {
        *word = (l, r);
    }
    words
}

#[inline(always)]
fn pair_g([a, b, c, d]: [Word; 4], x: Word, y: Word) -> [Word; 4] {
    let [la, lb, lc, ld] = scalar_g([a.0, b.0, c.0, d.0], x.0, y.0);
    let [ra, rb, rc, rd] = scalar_g([a.1, b.1, c.1, d.1], x.1, y.1);
    [(la, ra), (lb, rb), (lc, rc), (ld, rd)]
}

#[inline(always)]
pub(crate) fn compress(
    cv: [&[u32; 8]; 2],
    message: [&[u32; 16]; 2],
    counter: [u64; 2],
    block_len: u32,
    flags: u32,
) -> [[u32; 8]; 2] {
    let [left, right] = cv;
    let [left_block, right_block] = message;
    let [left_counter, right_counter] = counter;
    let state = interleave(
        &initial_state(left, left_counter, block_len, flags),
        &initial_state(right, right_counter, block_len, flags),
    );
    let [
        (s0, t0), (s1, t1), (s2, t2), (s3, t3), (s4, t4), (s5, t5), (s6, t6), (s7, t7),
        (s8, t8), (s9, t9), (s10, t10), (s11, t11), (s12, t12), (s13, t13), (s14, t14), (s15, t15),
    ] = word_rounds(state, interleave(left_block, right_block), pair_g);
    [
        [s0 ^ s8, s1 ^ s9, s2 ^ s10, s3 ^ s11, s4 ^ s12, s5 ^ s13, s6 ^ s14, s7 ^ s15],
        [t0 ^ t8, t1 ^ t9, t2 ^ t10, t3 ^ t11, t4 ^ t12, t5 ^ t13, t6 ^ t14, t7 ^ t15],
    ]
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Config, Tape, check};

    use crate::{CHUNK_END, CHUNK_START, KEYED_HASH, PARENT, first_8};

    /// Each side of the pair is the scalar compression of its own block: drawn chaining values,
    /// messages, counters across the 32-bit edge, every block length and flag set a tree uses.
    #[test]
    fn each_side_is_the_scalar_compression() {
        check(Config::cases(2_000), |tape: &Tape| {
            let words = |label: &'static str| -> [u32; 16] {
                let mut row = [0; 16];
                for word in &mut row {
                    *word = tape.next_u32(label);
                }
                row
            };
            let cv: [[u32; 8]; 2] = [first_8(&words("cv")), first_8(&words("cv"))];
            let message = [words("message"), words("message")];
            let near_edge = || -> u64 {
                if tape.coin("any counter") {
                    tape.next_u64("counter")
                } else {
                    (1u64 << 32) - 2 + tape.below(4, "counter at the 32-bit edge")
                }
            };
            let counter = [near_edge(), near_edge()];
            let block_len = u32::try_from(tape.range(0..65, "block length")).expect("at most 64");
            let flags = *tape
                .pick(&[0, CHUNK_START, CHUNK_END, CHUNK_START | CHUNK_END, PARENT, KEYED_HASH | PARENT], "flags")
                .expect("six flag sets");
            let got = super::compress([&cv[0], &cv[1]], [&message[0], &message[1]], counter, block_len, flags);
            for p in 0..2 {
                let want = first_8(&crate::compress(&cv[p], &message[p], counter[p], block_len, flags));
                assert_eq!(got[p], want, "side {p} of the pair");
            }
        });
    }
}
