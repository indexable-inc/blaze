//! BLAKE3's compression over `N` independent lanes, transposed. On AArch64
//! the bootstrap compiler can leave vector operations out of line, so unpack
//! each lane once and run the same scalar kernel as for a single block.
//! Other targets keep one vector per word across the seven rounds.
//!
//! What uses it: [`crate::Hasher`]'s whole chunks side by side, [`crate::hash_many`]'s
//! independent short inputs, and `blaze_ids`' (`ContentId::of_many`).

use core::simd::Simd;

use crate::{BLOCK_LEN, IV};

/// `x` rotated right by `by` in each lane: a shift and a shift-insert on NEON (`ushr`, `sli`),
/// `vprord` on AVX-512.
#[inline(always)]
pub(crate) fn rotate<const N: usize>(x: Simd<u32, N>, by: u32) -> Simd<u32, N> {
    (x >> Simd::<u32, N>::splat(by)) | (x << Simd::<u32, N>::splat(32 - by))
}

/// BLAKE3's compression of one block in each of `N` lanes: each lane its own chaining value,
/// message, counter (`counter_low`, `counter_high`: the low and high words of the 64-bit
/// counter) and block length, all under one `flags`. Gives each lane's next chaining value, the
/// first 32 bytes of the output when `flags` has [`ROOT`](crate::ROOT).
#[inline(always)]
pub fn compress<const N: usize>(
    cv: &[[u32; N]; 8],
    message: &[[u32; N]; 16],
    counter_low: [u32; N],
    counter_high: [u32; N],
    block_len: [u32; N],
    flags: u32,
) -> [[u32; N]; 8] {
    compress_each::<N>(cv, message, counter_low, counter_high, block_len, [flags; N])
}

/// [`compress`] with flags of each lane's own: a lane starting its chunk beside one ending its
/// own, as [`crate::hash_many`] runs them.
#[inline(always)]
pub fn compress_each<const N: usize>(
    cv: &[[u32; N]; 8],
    message: &[[u32; N]; 16],
    counter_low: [u32; N],
    counter_high: [u32; N],
    block_len: [u32; N],
    flags: [u32; N],
) -> [[u32; N]; 8] {
    if cfg!(target_arch = "aarch64") {
        let keys = scalar_transpose::<8, N>(cv);
        let blocks = scalar_transpose::<16, N>(message);
        let mut digests = [[0u32; 8]; N];
        let counters = counter_low.iter().zip(&counter_high);
        let params = block_len.iter().zip(&flags);
        let inputs = keys.iter().zip(&blocks);
        let lanes = inputs.zip(counters).zip(params.zip(digests.iter_mut()));
        for (((key, block), (low, high)), ((len, mode), digest)) in lanes {
            let counter = u64::from(*low) | (u64::from(*high) << 32);
            *digest = crate::first_8(&crate::compress(key, block, counter, *len, *mode));
        }
        return scalar_transpose::<N, 8>(&digests);
    }
    let next = compress_in_registers::<N>(
        vectors::<N, 8>(cv),
        &vectors::<N, 16>(message),
        Simd::from_array(counter_low),
        Simd::from_array(counter_high),
        Simd::from_array(block_len),
        Simd::from_array(flags),
    );
    arrays::<N>(&next)
}

#[inline(always)]
pub(crate) fn vectors<const N: usize, const W: usize>(words: &[[u32; N]; W]) -> [Simd<u32, N>; W] {
    let mut out = [Simd::<u32, N>::splat(0); W];
    for (dst, src) in out.iter_mut().zip(words) {
        *dst = Simd::from_array(*src);
    }
    out
}

#[inline(always)]
pub(crate) fn arrays<const N: usize>(cv: &[Simd<u32, N>; 8]) -> [[u32; N]; 8] {
    let mut out = [[0u32; N]; 8];
    for (dst, src) in out.iter_mut().zip(cv) {
        *dst = src.to_array();
    }
    out
}

/// [`compress_each`] on vectors, the form a loop over a chunk's blocks keeps its chaining value
/// in: taken and given by value, so nothing goes through memory between blocks. The array forms
/// put each block's chaining value on the stack and back (eight `stp q` and eight `ldp q` a
/// block at four lanes), and a `[64; L]` block length was built by a `memset_pattern16` call
/// each block (the coordinator's 2026-11-20 build of `examples/cost`, `chunks_lanes::<4>`).
#[inline(always)]
pub(crate) fn compress_in_registers<const N: usize>(
    cv: [Simd<u32, N>; 8],
    m: &[Simd<u32, N>; 16],
    counter_low: Simd<u32, N>,
    counter_high: Simd<u32, N>,
    block_len: Simd<u32, N>,
    flags: Simd<u32, N>,
) -> [Simd<u32, N>; 8] {
    let mut v: [Simd<u32, N>; 16] = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        Simd::<u32, N>::splat(IV[0]),
        Simd::<u32, N>::splat(IV[1]),
        Simd::<u32, N>::splat(IV[2]),
        Simd::<u32, N>::splat(IV[3]),
        counter_low,
        counter_high,
        block_len,
        flags,
    ];
    macro_rules! lane_mix {
        ($a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {{
            v[$a] = v[$a] + v[$b] + m[$x];
            v[$d] = rotate::<N>(v[$d] ^ v[$a], 16);
            v[$c] = v[$c] + v[$d];
            v[$b] = rotate::<N>(v[$b] ^ v[$c], 12);
            v[$a] = v[$a] + v[$b] + m[$y];
            v[$d] = rotate::<N>(v[$d] ^ v[$a], 8);
            v[$c] = v[$c] + v[$d];
            v[$b] = rotate::<N>(v[$b] ^ v[$c], 7);
        }};
    }
    seven_rounds!(lane_mix);
    feed_forward!(v)
}

/// Read up to one block in little-endian words, padding only the final partial word.
#[inline(always)]
pub fn padded_words(bytes: &[u8]) -> [u32; 16] {
    assert!(bytes.len() <= BLOCK_LEN, "a last block of {} bytes", bytes.len());
    if let Some(block) = bytes.first_chunk::<BLOCK_LEN>() {
        return block_words(block);
    }
    let mut words = [0u32; 16];
    let (whole, rest) = bytes.as_chunks::<4>();
    for (chunk, word) in whole.iter().zip(words.iter_mut()) {
        *word = u32::from_le_bytes(*chunk);
    }
    if let Some(word) = words.get_mut(whole.len()) {
        let mut tail = [0u8; 4];
        for (byte, src) in tail.iter_mut().zip(rest) {
            *byte = *src;
        }
        *word = u32::from_le_bytes(tail);
    }
    words
}

/// A block's sixteen little-endian words.
#[inline(always)]
pub fn block_words(block: &[u8; BLOCK_LEN]) -> [u32; 16] {
    [
        u32::from_le_bytes([block[0], block[1], block[2], block[3]]),
        u32::from_le_bytes([block[4], block[5], block[6], block[7]]),
        u32::from_le_bytes([block[8], block[9], block[10], block[11]]),
        u32::from_le_bytes([block[12], block[13], block[14], block[15]]),
        u32::from_le_bytes([block[16], block[17], block[18], block[19]]),
        u32::from_le_bytes([block[20], block[21], block[22], block[23]]),
        u32::from_le_bytes([block[24], block[25], block[26], block[27]]),
        u32::from_le_bytes([block[28], block[29], block[30], block[31]]),
        u32::from_le_bytes([block[32], block[33], block[34], block[35]]),
        u32::from_le_bytes([block[36], block[37], block[38], block[39]]),
        u32::from_le_bytes([block[40], block[41], block[42], block[43]]),
        u32::from_le_bytes([block[44], block[45], block[46], block[47]]),
        u32::from_le_bytes([block[48], block[49], block[50], block[51]]),
        u32::from_le_bytes([block[52], block[53], block[54], block[55]]),
        u32::from_le_bytes([block[56], block[57], block[58], block[59]]),
        u32::from_le_bytes([block[60], block[61], block[62], block[63]]),
    ]
}

/// Walk equal-length rows in lockstep. Every cursor starts with C words,
/// and every output row consumes one word from every cursor.
#[inline(always)]
fn scalar_transpose<const R: usize, const C: usize>(rows: &[[u32; C]; R]) -> [[u32; R]; C] {
    let mut cursors: [&[u32]; R] = [&[]; R];
    for (cursor, row) in cursors.iter_mut().zip(rows) {
        *cursor = row;
    }
    let mut out = [[0u32; R]; C];
    for column in &mut out {
        for (slot, cursor) in column.iter_mut().zip(cursors.iter_mut()) {
            if let Some((word, rest)) = (*cursor).split_first() {
                *slot = *word;
                *cursor = rest;
            }
        }
    }
    out
}

/// Each lane's sixteen message words as sixteen columns of `S` lanes.
#[inline(always)]
pub fn columns<const S: usize>(rows: &[[u32; 16]; S]) -> [[u32; S]; 16] {
    const { assert!(S.is_power_of_two() && S <= 16) };
    if cfg!(target_arch = "aarch64") {
        return scalar_transpose::<S, 16>(rows);
    }
    let mut out = [[0u32; S]; 16];
    let (tiles, _) = out.as_chunks_mut::<S>();
    for (at, tile) in tiles.iter_mut().enumerate() {
        let mut input = [Simd::<u32, S>::splat(0); S];
        for (lane, row) in input.iter_mut().zip(rows) {
            let (groups, _) = row.as_chunks::<S>();
            if let Some(group) = groups.get(at) {
                *lane = Simd::from_array(*group);
            }
        }
        for (dst, column) in tile.iter_mut().zip(transpose::<S>(input).iter()) {
            *dst = column.to_array();
        }
    }
    out
}

/// Read a square of `S` little-endian words per lane at a time, transposing
/// directly into the register layout consumed by [`compress_in_registers`].
#[inline(always)]
pub(crate) fn message_columns<const S: usize>(blocks: &[&[u8; BLOCK_LEN]; S]) -> [Simd<u32, S>; 16] {
    const { assert!(S.is_power_of_two() && S <= 16) };
    let mut out = [Simd::<u32, S>::splat(0); 16];
    let (tiles, _) = out.as_chunks_mut::<S>();
    for (at, tile) in tiles.iter_mut().enumerate() {
        let mut input = [Simd::<u32, S>::splat(0); S];
        for (lane, block) in input.iter_mut().zip(blocks) {
            let (chunks, _) = (*block).as_chunks::<4>();
            let mut words = [0u32; S];
            for (word, bytes) in words.iter_mut().zip(chunks.iter().skip(at * S)) {
                *word = u32::from_le_bytes(*bytes);
            }
            *lane = Simd::from_array(words);
        }
        *tile = transpose::<S>(input);
    }
    out
}

/// Eight words of `S` lanes as each lane's eight words. For sixteen lanes,
/// pad the lower half of the square and keep only the first eight output words.
#[inline(always)]
pub fn rows_of<const S: usize>(columns: &[[u32; S]; 8]) -> [[u32; 8]; S] {
    const { assert!(S.is_power_of_two() && S <= 16) };
    if cfg!(target_arch = "aarch64") {
        return scalar_transpose::<8, S>(columns);
    }
    let mut out = [[0u32; 8]; S];
    for (at, group) in columns.chunks(S).enumerate() {
        let mut input = [Simd::<u32, S>::splat(0); S];
        for (row, column) in input.iter_mut().zip(group) {
            *row = Simd::from_array(*column);
        }
        for (dst, row) in out.iter_mut().zip(transpose::<S>(input).iter()) {
            for (word, value) in dst.iter_mut().skip(at * S).zip(row.as_array()) {
                *word = *value;
            }
        }
    }
    out
}

/// An `S` by `S` transpose: interleaving row `i` with row `i + S / 2` into rows `2i` and `2i + 1`
/// rotates each element's address (row bits, then column bits) left by one bit, so
/// `log2(S)` rounds swap rows and columns. Each interleave is two shuffles (`vpermt2d` on
/// AVX-512, `zip1`/`zip2` on NEON).
#[inline(always)]
fn transpose<const S: usize>(mut v: [Simd<u32, S>; S]) -> [Simd<u32, S>; S] {
    for _ in 0..S.trailing_zeros() {
        let mut next = v;
        let (pairs, _) = next.as_chunks_mut::<2>();
        let halves = v.iter().zip(v.iter().skip(S / 2));
        for (pair, (left, right)) in pairs.iter_mut().zip(halves) {
            let (lo, hi) = (*left).interleave(*right);
            *pair = [lo, hi];
        }
        v = next;
    }
    v
}

#[cfg(test)]
mod tests {
    use core::simd::Simd;

    use blaze_sim::{Config, Tape, check};

    use super::{block_words, columns, message_columns, rows_of, scalar_transpose};
    use crate::BLOCK_LEN;

    /// `S` drawn blocks read by [`message_columns`] are the columns of their scalar words
    /// ([`block_words`], then [`columns`]): the twin, at every width the crate runs.
    fn at<const S: usize>(tape: &Tape) {
        let mut blocks = [[0; BLOCK_LEN]; S];
        let mut words = [[0; 16]; S];
        for lane in 0..S {
            tape.fill(&mut blocks[lane], "block");
            words[lane] = block_words(&blocks[lane]);
        }
        let mut refs = [&blocks[0]; S];
        for lane in 1..S {
            refs[lane] = &blocks[lane];
        }
        let got = message_columns(&refs);
        let want = scalar_transpose(&words);
        assert_eq!(columns(&words), want);
        let mut first = [[0u32; S]; 8];
        for (slot, column) in first.iter_mut().zip(&want) {
            *slot = *column;
        }
        assert_eq!(rows_of(&first), scalar_transpose(&first));
        for word in 0..16 {
            assert_eq!(got[word], Simd::from_array(want[word]), "{S} lanes at word {word}");
        }
    }

    #[test]
    fn message_columns_are_the_columns_of_block_words() {
        check(Config::cases(500), |tape: &Tape| {
            at::<1>(tape);
            at::<2>(tape);
            at::<4>(tape);
            at::<8>(tape);
            at::<16>(tape);
        });
    }
}
