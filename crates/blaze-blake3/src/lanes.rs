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
    (x >> Simd::<u32, N>::splat(by)) | (x << Simd::<u32, N>::splat(32u32.wrapping_sub(by)))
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
            let counter = u64::from(*low) | u64::from(*high).wrapping_shl(32);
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
    let [mut s0, mut s1, mut s2, mut s3, mut s4, mut s5, mut s6, mut s7] = cv;
    let [i0, i1, i2, i3, ..] = IV;
    let mut s8 = Simd::<u32, N>::splat(i0);
    let mut s9 = Simd::<u32, N>::splat(i1);
    let mut s10 = Simd::<u32, N>::splat(i2);
    let mut s11 = Simd::<u32, N>::splat(i3);
    let mut s12 = counter_low;
    let mut s13 = counter_high;
    let mut s14 = block_len;
    let mut s15 = flags;
    let [
        mut m0, mut m1, mut m2, mut m3, mut m4, mut m5, mut m6, mut m7,
        mut m8, mut m9, mut m10, mut m11, mut m12, mut m13, mut m14, mut m15,
    ] = *m;
    macro_rules! lane_mix {
        ($a:ident, $b:ident, $c:ident, $d:ident, $x:ident, $y:ident) => {{
            $a = $a + $b + $x;
            $d = rotate::<N>($d ^ $a, 16);
            $c = $c + $d;
            $b = rotate::<N>($b ^ $c, 12);
            $a = $a + $b + $y;
            $d = rotate::<N>($d ^ $a, 8);
            $c = $c + $d;
            $b = rotate::<N>($b ^ $c, 7);
        }};
    }
    word_rounds!(lane_mix,
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15],
        [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15]
    );
    [s0 ^ s8, s1 ^ s9, s2 ^ s10, s3 ^ s11, s4 ^ s12, s5 ^ s13, s6 ^ s14, s7 ^ s15]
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
    let [
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,
        b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47,
        b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63,
    ] = *block;
    [
        u32::from_le_bytes([b0, b1, b2, b3]),
        u32::from_le_bytes([b4, b5, b6, b7]),
        u32::from_le_bytes([b8, b9, b10, b11]),
        u32::from_le_bytes([b12, b13, b14, b15]),
        u32::from_le_bytes([b16, b17, b18, b19]),
        u32::from_le_bytes([b20, b21, b22, b23]),
        u32::from_le_bytes([b24, b25, b26, b27]),
        u32::from_le_bytes([b28, b29, b30, b31]),
        u32::from_le_bytes([b32, b33, b34, b35]),
        u32::from_le_bytes([b36, b37, b38, b39]),
        u32::from_le_bytes([b40, b41, b42, b43]),
        u32::from_le_bytes([b44, b45, b46, b47]),
        u32::from_le_bytes([b48, b49, b50, b51]),
        u32::from_le_bytes([b52, b53, b54, b55]),
        u32::from_le_bytes([b56, b57, b58, b59]),
        u32::from_le_bytes([b60, b61, b62, b63]),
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
