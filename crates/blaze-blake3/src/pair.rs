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

/// Two independent compressions' state, `[pair][word]`.
type States = [[u32; 16]; 2];

#[inline(always)]
pub(crate) fn compress(
    cv: [&[u32; 8]; 2],
    message: [&[u32; 16]; 2],
    counter: [u64; 2],
    block_len: u32,
    flags: u32,
) -> [[u32; 8]; 2] {
    let state = |p: usize| -> [u32; 16] {
        [
            cv[p][0],
            cv[p][1],
            cv[p][2],
            cv[p][3],
            cv[p][4],
            cv[p][5],
            cv[p][6],
            cv[p][7],
            IV[0],
            IV[1],
            IV[2],
            IV[3],
            // The counter's low word, then its high word: dropping the other half is the point.
            counter[p].truncate_to::<u32>(),
            (counter[p] >> 32).truncate_to::<u32>(),
            block_len,
            flags,
        ]
    };
    let mut s: States = [state(0), state(1)];
    macro_rules! pair_mix {
        ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
            scalar_g!(s[0], $a, $b, $c, $d, message[0][$x], message[0][$y]);
            scalar_g!(s[1], $a, $b, $c, $d, message[1][$x], message[1][$y]);
        };
    }
    seven_rounds!(pair_mix);
    [feed_forward!(s[0]), feed_forward!(s[1])]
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
