//! Two compressions in general registers, alternating Gs between the two states, so the core has eight independent chains a half-round where one
//! compression has four. [`crate::Pair::Interleaved`]'s form of a batch two wide (two chunks,
//! two parents), against two lanes of `core::simd` ([`crate::Pair::Lanes`]): two lanes fill half
//! a NEON register and pay two instructions a rotation by 12 or 7 (`shl`, `usra`), where a
//! general register rotates in one (`ror`) on more units (on the owner's M5 Max a block a lane
//! took 58.9 ns at two lanes, 56.2 ns alone in general registers: coordinator, 2026-11-20).
//!
//! The scalar twin is [`crate::compress`] run twice; `tests` holds each lane to it.

use blaze_int::Int;

use crate::IV;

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
    let [i0, i1, i2, i3, ..] = IV;
    let [mut s0, mut s1, mut s2, mut s3, mut s4, mut s5, mut s6, mut s7] = *left;
    let mut s8 = i0;
    let mut s9 = i1;
    let mut s10 = i2;
    let mut s11 = i3;
    let mut s12 = left_counter.truncate_to::<u32>();
    let mut s13 = left_counter.wrapping_shr(32).truncate_to::<u32>();
    let mut s14 = block_len;
    let mut s15 = flags;
    let [
        mut m0, mut m1, mut m2, mut m3, mut m4, mut m5, mut m6, mut m7,
        mut m8, mut m9, mut m10, mut m11, mut m12, mut m13, mut m14, mut m15,
    ] = *left_block;
    let [mut t0, mut t1, mut t2, mut t3, mut t4, mut t5, mut t6, mut t7] = *right;
    let mut t8 = i0;
    let mut t9 = i1;
    let mut t10 = i2;
    let mut t11 = i3;
    let mut t12 = right_counter.truncate_to::<u32>();
    let mut t13 = right_counter.wrapping_shr(32).truncate_to::<u32>();
    let mut t14 = block_len;
    let mut t15 = flags;
    let [
        mut n0, mut n1, mut n2, mut n3, mut n4, mut n5, mut n6, mut n7,
        mut n8, mut n9, mut n10, mut n11, mut n12, mut n13, mut n14, mut n15,
    ] = *right_block;
    word_rounds!(scalar_g,
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15],
        [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15];
        [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15],
        [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15]
    );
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
