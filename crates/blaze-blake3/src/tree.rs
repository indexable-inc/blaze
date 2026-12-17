//! The wide tree: an input of two or more chunks hashed as the largest power-of-two subtrees,
//! straight from the caller's bytes, with the chunks of a subtree side by side in SIMD lanes and
//! then each level's parents side by side too, up to two chaining values (the BLAKE3 paper,
//! section 5.1.2 "Multithreading", and the official crate's `compress_subtree_wide`, whose
//! shape this follows in our own form). The two are the children of the subtree's top node,
//! which is left uncompressed because it may be the root: [`subtree_to_parent`] returns them
//! for the hasher's stack or for the one-shot root.
//!
//! Lanes a batch takes: the narrowest power of two that holds it, at most the engine's
//! [`Degree`] (three chunks at four lanes, the fourth lane hashing zeros and its
//! result dropped); one alone is compressed by the engine's [`crate::Single`]. Parents go the
//! same way, a pair a lane. Recursion depth is the tree's height over the degree, at most 54
//! levels for a 2^64 byte input, each frame two degrees of chaining values (1 KiB at sixteen
//! lanes).

use core::simd::Simd;

use blaze_int::{Cast, Int};

use crate::engine::{Degree, Engine, Isa, Pair};
use crate::{
    BLOCK_LEN, CHUNK_END, CHUNK_LEN, CHUNK_START, ChunkState, MOST_LANES, PARENT, first_8, lanes, pair, single,
    single_in_place,
};

/// The most chaining values a frame holds: two subtrees' worth at the widest degree.
const MOST_CVS: usize = 2 * MOST_LANES;

/// The length of the left subtree of an input of `len` bytes (more than a chunk): the largest
/// power-of-two number of whole chunks that leaves at least one byte to its right (the BLAKE3
/// paper, section 2.1: the left subtree is complete and as large as it can be).
pub(crate) fn left_len(len: usize) -> usize {
    let whole = len.saturating_sub(1) / CHUNK_LEN;
    largest_power_of_two_at_most(whole) * CHUNK_LEN
}

/// The largest power of two at most `n` (at least 1).
pub(crate) fn largest_power_of_two_at_most(n: usize) -> usize {
    (n / 2 + 1).next_power_of_two()
}

/// The two children of the top node of the subtree `input` (more than a chunk), its chunks
/// numbered from `counter`: every chunk and every parent below them compressed, side by side
/// as the engine says.
pub(crate) fn subtree_to_parent(e: Engine, key: &[u32; 8], flags: u32, input: &[u8], counter: u64) -> [[u32; 8]; 2] {
    match e.degree {
        Degree::One => to_parent::<1>(e, key, flags, input, counter),
        Degree::Two => to_parent::<2>(e, key, flags, input, counter),
        Degree::Four => to_parent::<4>(e, key, flags, input, counter),
        Degree::Eight => to_parent::<8>(e, key, flags, input, counter),
        Degree::Sixteen => to_parent::<16>(e, key, flags, input, counter),
    }
}

fn to_parent<const N: usize>(e: Engine, key: &[u32; 8], flags: u32, input: &[u8], counter: u64) -> [[u32; 8]; 2] {
    let mut cvs = [[0u32; 8]; MOST_CVS];
    let mut count = subtree::<N>(e, key, flags, input, counter, &mut cvs, crate::MAX_DEPTH);
    if count == 2 {
        let [left, right, ..] = cvs;
        if flags != 0 {
            crate::scrub(&mut cvs, [0; 8]);
        }
        return [left, right];
    }
    // More than two: whole levels of parents side by side until two are left.
    let mut scratch = [[0u32; 8]; MOST_CVS];
    let mut level = &mut cvs;
    let mut next = &mut scratch;
    while count > 2 {
        let (children, _) = level.split_at(count.min(level.len()));
        count = parents::<N>(e, key, flags, children, next);
        core::mem::swap(&mut level, &mut next);
    }
    let [left, right, ..] = *level;
    if flags != 0 {
        crate::scrub(level, [0; 8]);
        crate::scrub(next, [0; 8]);
    }
    [left, right]
}

/// The chaining values of `input`'s subtree, its chunks numbered from `counter`, written to
/// `out` (room for `max(N, 2)`): `N` of them where the input has `N` chunks or more (fewer for
/// a short one), and at least two where it has more than one chunk, so the subtree's top node
/// is never compressed here.
fn subtree<const N: usize>(
    e: Engine,
    key: &[u32; 8],
    flags: u32,
    input: &[u8],
    counter: u64,
    out: &mut [[u32; 8]],
    depth: usize,
) -> usize {
    // Each split takes both sides from at most 2^depth chunks to at most
    // 2^(depth - 1). At depth zero at most one chunk remains.
    if depth == 0 || input.len() <= N * CHUNK_LEN {
        return chunks::<N>(e, key, flags, input, counter, out);
    }
    let split = left_len(input.len());
    let (left, right) = input.split_at(split.min(input.len()));
    let right_counter = counter + (split / CHUNK_LEN).widen_to::<u64>();
    let mut children = [[0u32; 8]; MOST_CVS];
    // One a side at one lane and the leaves (a left of one chunk), so two come back up.
    let width = if left.len() == CHUNK_LEN { 1 } else { N.max(2) };
    let (left_out, right_out) = children.split_at_mut(width.min(MOST_CVS));
    let left_count = subtree::<N>(e, key, flags, left, counter, left_out, depth - 1);
    let right_count = subtree::<N>(e, key, flags, right, right_counter, right_out, depth - 1);
    let count = if left_count == 1 {
        for (slot, child) in out.iter_mut().zip(children.iter().take(2)) {
            *slot = *child;
        }
        2
    } else {
        let (level, _) = children.split_at((left_count + right_count).min(MOST_CVS));
        parents::<N>(e, key, flags, level, out)
    };
    if flags != 0 {
        crate::scrub(&mut children, [0; 8]);
    }
    count
}

/// Borrow complete groups for a SIMD batch without copying input or keyed chaining values.
/// The caller bounds the number of groups by the engine's lane count.
fn batch<'a, T, const W: usize>(input: &'a [T], slots: &mut [&'a [T; W]]) -> &'a [T] {
    let groups = input.chunks_exact(W);
    let rest = groups.remainder();
    for (slot, group) in slots.iter_mut().zip(groups) {
        if let Ok(array) = <&[T; W]>::try_from(group) {
            *slot = array;
        }
    }
    rest
}

/// The chaining values of `input`'s chunks (one to `N`, the last maybe partial), numbered from
/// `counter`, into `out`: the whole ones side by side, a partial last one alone. Never the
/// root: the caller has more than one chunk in all.
fn chunks<const N: usize>(e: Engine, key: &[u32; 8], flags: u32, input: &[u8], counter: u64, out: &mut [[u32; 8]]) -> usize {
    let mut refs = [&[0u8; CHUNK_LEN]; N];
    let (whole, _) = refs.split_at_mut((input.len() / CHUNK_LEN).min(N));
    let rest = batch(input, whole);
    let (slots, tail) = out.split_at_mut(whole.len().min(out.len()));
    side_by_side_chunks::<N>(e, key, flags, whole, counter, slots);
    if rest.is_empty() {
        return whole.len();
    }
    let mut chunk = ChunkState::new(key, counter + whole.len().widen_to::<u64>(), flags);
    chunk.update(e, rest);
    if let Some(slot) = tail.first_mut() {
        *slot = chunk.output(e).chaining_value();
    }
    if flags != 0 {
        crate::scrub(&mut chunk.cv, 0);
        crate::scrub(&mut chunk.block, 0);
    }
    whole.len() + 1
}

/// The chaining values of whole chunks numbered from `counter`, into `out` (one a chunk).
pub(crate) fn side_by_side_chunks<const N: usize>(
    e: Engine,
    key: &[u32; 8],
    flags: u32,
    whole: &[&[u8; CHUNK_LEN]],
    counter: u64,
    out: &mut [[u32; 8]],
) {
    // On AArch64 keep the batch width for the tree, but feed each chunk straight
    // to the scalar kernel without first transposing all sixteen blocks.
    let pair = whole.len() == 2 && e.pair == Pair::Interleaved;
    if N == 1 || whole.len() <= 1 || (cfg!(target_arch = "aarch64") && !pair) {
        for (at, (chunk, slot)) in whole.iter().zip(out.iter_mut()).enumerate() {
            *slot = chunk_cv(e, key, flags, chunk, counter + at.widen_to::<u64>());
        }
        return;
    }
    match whole {
        [left, right] if pair => chunks_pair(key, flags, [*left, *right], counter, out),
        [_, _] => chunks_lanes::<2>(e.isa, key, flags, whole, counter, out),
        chunks if chunks.len() <= 4 => chunks_lanes::<4>(e.isa, key, flags, chunks, counter, out),
        chunks if chunks.len() <= 8 => chunks_lanes::<8>(e.isa, key, flags, chunks, counter, out),
        chunks => chunks_lanes::<16>(e.isa, key, flags, chunks, counter, out),
    }
}

/// Every slice emitted by chunks_exact has precisely the array's width.
#[inline(always)]
fn blocks(chunk: &[u8; CHUNK_LEN]) -> impl Iterator<Item = &[u8; BLOCK_LEN]> {
    chunk.chunks_exact(BLOCK_LEN).flat_map(|bytes| <&[u8; BLOCK_LEN]>::try_from(bytes))
}

/// One whole chunk's chaining value, its sixteen blocks compressed where they lie by
/// the engine's [`crate::Single`].
pub(crate) fn chunk_cv(e: Engine, key: &[u32; 8], flags: u32, chunk: &[u8; CHUNK_LEN], counter: u64) -> [u32; 8] {
    let mut cv = *key;
    for (at, block) in blocks(chunk).enumerate() {
        let mut block_flags = flags;
        if at == 0 {
            block_flags |= CHUNK_START;
        }
        if at == CHUNK_LEN / BLOCK_LEN - 1 {
            block_flags |= CHUNK_END;
        }
        single_in_place(e, &mut cv, block, counter, block_flags);
    }
    cv
}

/// The parents of `children` taken in pairs, side by side, into `out`; an odd last child is
/// carried up as it is. Gives how many were written.
fn parents<const N: usize>(e: Engine, key: &[u32; 8], flags: u32, children: &[[u32; 8]], out: &mut [[u32; 8]]) -> usize {
    let count = children.len() / 2;
    // At one lane a frame holds two children a side (the leaves give two), so two pairs.
    let mut refs = [&[[0u32; 8]; 2]; MOST_LANES];
    let (pairs, _) = refs.split_at_mut(count.min(MOST_LANES));
    let odd = batch(children, pairs);
    let (slots, tail) = out.split_at_mut(count.min(out.len()));
    let interleaved = count == 2 && e.pair == Pair::Interleaved;
    if N == 1 || count == 1 || (cfg!(target_arch = "aarch64") && !interleaved) {
        let full = const { Cast::<usize, u32>::narrow_or_stop(BLOCK_LEN) };
        for (pair, slot) in pairs.iter().zip(slots.iter_mut()) {
            *slot = first_8(&single(e, key, &parent_block(pair), 0, full, flags | PARENT));
        }
    } else {
        match &*pairs {
            [left, right] if interleaved => parents_pair(key, flags, [*left, *right], slots),
            [_, _] => parents_lanes::<2>(e.isa, key, flags, pairs, slots),
            group if group.len() <= 4 => parents_lanes::<4>(e.isa, key, flags, group, slots),
            group if group.len() <= 8 => parents_lanes::<8>(e.isa, key, flags, group, slots),
            group => parents_lanes::<16>(e.isa, key, flags, group, slots),
        }
    }
    if let ([last], Some(slot)) = (odd, tail.first_mut()) {
        *slot = *last;
        return count + 1;
    }
    count
}

/// A parent's block: its left child's eight words, then its right child's.
#[inline(always)]
pub(crate) fn parent_block([left, right]: &[[u32; 8]; 2]) -> [u32; 16] {
    let [l0, l1, l2, l3, l4, l5, l6, l7] = *left;
    let [r0, r1, r2, r3, r4, r5, r6, r7] = *right;
    [l0, l1, l2, l3, l4, l5, l6, l7, r0, r1, r2, r3, r4, r5, r6, r7]
}

/// [`chunks_of`] at `L` lanes on the instructions `isa` proves.
fn chunks_lanes<const L: usize>(isa: Isa, key: &[u32; 8], flags: u32, whole: &[&[u8; CHUNK_LEN]], counter: u64, out: &mut [[u32; 8]]) {
    #[cfg(target_arch = "x86_64")]
    {
        crate::x86::chunks::<L>(isa, key, flags, whole, counter, out)
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _baseline: Isa = isa;
        chunks_of::<L>(key, flags, whole, counter, out)
    }
}

/// [`parents_of`] at `L` lanes on the instructions `isa` proves.
fn parents_lanes<const L: usize>(isa: Isa, key: &[u32; 8], flags: u32, pairs: &[&[[u32; 8]; 2]], out: &mut [[u32; 8]]) {
    #[cfg(target_arch = "x86_64")]
    {
        crate::x86::parents::<L>(isa, key, flags, pairs, out)
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _baseline: Isa = isa;
        parents_of::<L>(key, flags, pairs, out)
    }
}

#[inline(always)]
fn splat_key<const L: usize>(key: &[u32; 8]) -> [Simd<u32, L>; 8] {
    let mut cv = [Simd::<u32, L>::splat(0); 8];
    for (slot, &word) in cv.iter_mut().zip(key) {
        *slot = Simd::<u32, L>::splat(word);
    }
    cv
}

/// The chaining values of one to `L` whole chunks at `L` lanes, a chunk a lane: a lane past
/// the chunks hashes zeros and nothing reads its result. Always inlined, so it is
/// vectorized for the features of the function it is inlined into.
#[inline(always)]
pub(crate) fn chunks_of<const L: usize>(key: &[u32; 8], flags: u32, whole: &[&[u8; CHUNK_LEN]], counter: u64, out: &mut [[u32; 8]]) {
    let real = whole.len();
    let full = Simd::<u32, L>::splat(const { Cast::<usize, u32>::narrow_or_stop(BLOCK_LEN) });
    // The chaining value, counters and block length as vectors for the whole chunk: nothing
    // goes through memory between blocks (`lanes::compress_in_registers`).
    let mut cv = splat_key::<L>(key);
    // Each lane's counter, split into its low and high words: dropping the other half is the
    // point. Inactive lanes retain zero and cannot advance the counter.
    let mut low = [0u32; L];
    let mut high = [0u32; L];
    // Every real counter fits: the stream length is bounded in bytes and
    // each chunk accounts for CHUNK_LEN bytes.
    for ((lo, hi), count) in low.iter_mut().zip(high.iter_mut()).take(real).zip(counter..=u64::MAX) {
        *lo = count.truncate_to::<u32>();
        *hi = (count >> 32).truncate_to::<u32>();
    }
    let counter_low = Simd::<u32, L>::from_array(low);
    let counter_high = Simd::<u32, L>::from_array(high);
    // Transpose references once, so no block selection or byte slicing is needed
    // between compressions. Inactive lanes point to a single static zero block.
    const BLOCKS: usize = CHUNK_LEN / BLOCK_LEN;
    let mut by_block = [[&[0u8; BLOCK_LEN]; L]; BLOCKS];
    for (lane, chunk) in whole.iter().enumerate() {
        for (inputs, bytes) in by_block.iter_mut().zip(blocks(chunk)) {
            if let Some(slot) = inputs.get_mut(lane) {
                *slot = bytes;
            }
        }
    }
    for (block, inputs) in by_block.iter().enumerate() {
        let message = lanes::message_columns::<L>(inputs);
        let mut block_flags = flags;
        if block == 0 {
            block_flags |= CHUNK_START;
        }
        if block == BLOCKS - 1 {
            block_flags |= CHUNK_END;
        }
        let mask = Simd::<u32, L>::splat(block_flags);
        cv = lanes::compress_in_registers::<L>(cv, &message, counter_low, counter_high, full, mask);
    }
    let mut rows = lanes::rows_of::<L>(&lanes::arrays::<L>(&cv));
    for (slot, row) in out.iter_mut().zip(&rows) {
        *slot = *row;
    }
    if flags != 0 {
        crate::scrub(&mut rows, [0; 8]);
        crate::scrub(&mut cv, Simd::<u32, L>::splat(0));
    }
}

/// The chaining values of two whole chunks numbered from `counter`, by [`pair::compress`]: the
/// two chunks' blocks compressed step for step in general registers ([`Pair::Interleaved`]).
fn chunks_pair(key: &[u32; 8], flags: u32, [left, right]: [&[u8; CHUNK_LEN]; 2], counter: u64, out: &mut [[u32; 8]]) {
    let full = const { Cast::<usize, u32>::narrow_or_stop(BLOCK_LEN) };
    let (left, _) = left.as_chunks::<BLOCK_LEN>();
    let (right, _) = right.as_chunks::<BLOCK_LEN>();
    let mut cv = [*key, *key];
    for (at, (l, r)) in blocks(left).zip(blocks(right)).enumerate() {
        let mut block_flags = flags;
        if at == 0 {
            block_flags |= CHUNK_START;
        }
        if at == CHUNK_LEN / BLOCK_LEN - 1 {
            block_flags |= CHUNK_END;
        }
        let mut message = [lanes::block_words(l), lanes::block_words(r)];
        cv = pair::compress(cv.each_ref(), message.each_ref(), [counter, counter + 1], full, block_flags);
        if flags != 0 {
            crate::scrub(&mut message, [0; 16]);
        }
    }
    for (slot, row) in out.iter_mut().zip(&cv) {
        *slot = *row;
    }
    if flags != 0 {
        crate::scrub(&mut cv, [0; 8]);
    }
}

/// The chaining values of two parents, by [`pair::compress`] ([`Pair::Interleaved`]).
fn parents_pair(key: &[u32; 8], flags: u32, [left, right]: [&[[u32; 8]; 2]; 2], out: &mut [[u32; 8]]) {
    let full = const { Cast::<usize, u32>::narrow_or_stop(BLOCK_LEN) };
    let mut message = [parent_block(left), parent_block(right)];
    // Parents always count 0 (the BLAKE3 paper, section 2.5).
    let mut cv = pair::compress([key, key], message.each_ref(), [0, 0], full, flags | PARENT);
    for (slot, row) in out.iter_mut().zip(&cv) {
        *slot = *row;
    }
    if flags != 0 {
        crate::scrub(&mut cv, [0; 8]);
        crate::scrub(&mut message, [0; 16]);
    }
}

/// The chaining values of one to `L` parents at `L` lanes, a pair of children a lane: a lane
/// past the parents compresses zeros and nothing reads its result. Always
/// inlined, as [`chunks_of`].
#[inline(always)]
pub(crate) fn parents_of<const L: usize>(key: &[u32; 8], flags: u32, pairs: &[&[[u32; 8]; 2]], out: &mut [[u32; 8]]) {
    let full = const { Cast::<usize, u32>::narrow_or_stop(BLOCK_LEN) };
    let mut rows = [[0u32; 16]; L];
    for (row, pair) in rows.iter_mut().zip(pairs) {
        *row = parent_block(pair);
    }
    let mut message = lanes::vectors::<L, 16>(&lanes::columns::<L>(&rows));
    // Parents always count 0 (the BLAKE3 paper, section 2.5). Splats, not `[x; L]` arrays,
    // which LLVM built by a `memset_pattern16` call (`lanes::compress_in_registers`).
    let zero = Simd::<u32, L>::splat(0);
    let mut cv = lanes::compress_in_registers::<L>(
        splat_key::<L>(key),
        &message,
        zero,
        zero,
        Simd::<u32, L>::splat(full),
        Simd::<u32, L>::splat(flags | PARENT),
    );
    let mut results = lanes::rows_of::<L>(&lanes::arrays::<L>(&cv));
    for (slot, row) in out.iter_mut().zip(&results) {
        *slot = *row;
    }
    if flags != 0 {
        crate::scrub(&mut rows, [0; 16]);
        crate::scrub(&mut message, zero);
        crate::scrub(&mut cv, zero);
        crate::scrub(&mut results, [0; 8]);
    }
}
