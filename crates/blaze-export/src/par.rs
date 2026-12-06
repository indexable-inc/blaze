//! Parallel execution and sub-phase timing strategy for `blaze-export` (Rule 78:
//! strategy-is-a-type-parameter).
//!
//! Keeps `blaze-export` strictly `#![no_std]`, `#![blaze::sans_io]`, and `#![forbid(unsafe_code)]`
//! while allowing callers (`blaze-cli`) to fan out parallel radix ICF folding, parallel prefix-sum
//! layout, direct-write section copying + relocation patching, parallel BLAKE3 UUID/build-id
//! Merkle hashing, and Mach-O ad-hoc SHA-256 page signing across all host cores with bit-for-bit
//! deterministic output (Rule 25).

use blaze_ids::{Hasher, b3};
use blaze_own::{Alloc, cap::Vec};

static ZERO_CHUNK: [u8; 65_536] = [0u8; 65_536];

/// Losslessly widens a `usize` (16/32/64-bit) to `u64` without `as` casts or fallible drops.
#[inline]
pub(crate) fn usize_to_u64(v: usize) -> u64 {
    let mut buf = [0u8; 8];
    let src = v.to_le_bytes();
    let n = src.len().min(buf.len());
    if let (Some(dst), Some(part)) = (buf.get_mut(..n), src.get(..n)) {
        dst.copy_from_slice(part);
    }
    u64::from_le_bytes(buf)
}

/// Appends `count` zero bytes to `buf` using bulk 64 KiB `memcpy` chunks.
pub(crate) fn extend_zeros(buf: &mut Vec<u8>, mut count: usize) using alloc: Alloc<'_> {
    if count == 0 {
        return;
    }
    buf.reserve(count);
    while count >= ZERO_CHUNK.len() {
        buf.extend_from_slice(&ZERO_CHUNK);
        count -= ZERO_CHUNK.len();
    }
    if count > 0
        && let Some(tail) = ZERO_CHUNK.get(..count)
    {
        buf.extend_from_slice(tail);
    }
}

/// Fast `memcpy`-backed zero-resize for `Vec<u8>` (avoids `Vec::resize`'s generic
/// byte-by-byte loop over multi-megabyte output buffers while staying 100% `#![forbid(unsafe_code)]`).
pub(crate) fn resize_zero(buf: &mut Vec<u8>, new_len: usize) using alloc: Alloc<'_> {
    if new_len <= buf.len() {
        buf.truncate(new_len);
        return;
    }
    extend_zeros(buf, new_len - buf.len());
}

/// Allocates an exact-size zero-filled byte buffer using bulk `memcpy` chunks.
pub(crate) fn alloc_zeroed(len: usize) -> Vec<u8> using alloc: Alloc<'_> {
    let mut out = Vec::with_capacity(len);
    resize_zero(&mut out, len);
    out
}

/// Copies `src` into `dst[..src.len()]`, fanning out across `runner` in disjoint chunks when `src`
/// is large enough to amortize synchronization.
pub(crate) fn parallel_copy<R: ExportRunner>(runner: &R, src: &[u8], dst: &mut [u8]) {
    const PAR_COPY_MIN_BYTES: usize = 256 << 10;
    let len = src.len();
    if len == 0 {
        return;
    }
    let Some(target) = dst.get_mut(..len) else {
        return;
    };
    if len < PAR_COPY_MIN_BYTES {
        target.copy_from_slice(src);
        return;
    }
    runner.for_each_chunk_mut(target, PAR_COPY_MIN_BYTES, |start, chunk| {
        let end = start + chunk.len();
        if let Some(part) = src.get(start..end) {
            chunk.copy_from_slice(part);
        }
    });
}

/// Computes the exact official BLAKE3 derive-key digest of `seed || payload` under `domain`,
/// fanning out independent 256 KiB Merkle subtrees across `runner` via
/// [`b3::SubtreeHasher`] + [`b3::finalize_subtrees_from_context_key`].
///
/// Output bytes are 100% bit-for-bit identical to sequential
/// `Hasher::new(domain).update(seed).update(payload).finish().0` across all worker counts
/// (Rule 25).
pub(crate) fn parallel_blake3_seeded<R: ExportRunner>(
    domain: &'static str,
    seed: &[u8; 32],
    payload: &[u8],
    runner: &R,
) -> [u8; 32] using alloc: Alloc<'_> {
    const STRIPE_CHUNKS: u64 = 256;
    const STRIPE_CHUNKS_USIZE: usize = 256;
    const STRIPE_BYTES: usize = STRIPE_CHUNKS_USIZE * b3::CHUNK_LEN;
    let total = seed.len().saturating_add(payload.len());
    if total <= STRIPE_BYTES {
        let mut hasher = Hasher::new(domain);
        hasher.update(seed);
        hasher.update(payload);
        return hasher.finish().0;
    }
    let ctx_key = b3::context_key(domain);
    let num_stripes = total.div_ceil(STRIPE_BYTES);
    let mut cvs = Vec::from_elem([0u32; 8], num_stripes);
    runner.for_each_chunk_mut(cvs.as_mut_slice(), 1, |start_stripe, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let stripe = start_stripe + k;
            let start_chunk = usize_to_u64(stripe).saturating_mul(STRIPE_CHUNKS);
            let mut sub = b3::SubtreeHasher::new_from_context_key(&ctx_key, start_chunk);
            if stripe == 0 {
                sub.update(seed);
                let take = (STRIPE_BYTES - seed.len()).min(payload.len());
                if let Some(head) = payload.get(..take) {
                    sub.update(head);
                }
            } else {
                let lo = stripe.saturating_mul(STRIPE_BYTES).saturating_sub(seed.len());
                let hi = lo.saturating_add(STRIPE_BYTES).min(payload.len());
                if let Some(part) = payload.get(lo..hi) {
                    sub.update(part);
                }
            }
            *slot = sub.finalize_non_root();
        }
    });
    let has_tail = !total.is_multiple_of(STRIPE_BYTES);
    let (full_cvs, tail_cv) = if has_tail {
        match cvs.as_slice().split_last() {
            Some((&last, init)) => (init, Some(last)),
            None => (&[][..], None),
        }
    } else {
        (cvs.as_slice(), None)
    };
    let digest = b3::finalize_subtrees_from_context_key(&ctx_key, STRIPE_CHUNKS, full_cvs, tail_cv);
    cvs.free();
    digest
}

/// 2-pass parallel exclusive prefix sum in `O(N/P + P)` (zero `unsafe`, bit-for-bit identical
/// across worker counts): writes `offsets[i] = sum(values[0..i])` and returns `sum(values[0..n])`.
pub(crate) fn parallel_prefix_sum_u64<R: ExportRunner>(
    values: &[u64],
    offsets: &mut [u64],
    runner: &R,
) -> u64 using alloc: Alloc<'_> {
    const BLOCK: usize = 512;
    let n = values.len().min(offsets.len());
    if n == 0 {
        return 0;
    }
    if n <= BLOCK * 2 {
        let mut acc = 0u64;
        for (dst, &v) in offsets.iter_mut().zip(values.iter()) {
            *dst = acc;
            acc = acc.saturating_add(v);
        }
        return acc;
    }
    let num_blocks = n.div_ceil(BLOCK);
    let mut block_totals = Vec::from_elem(0u64, num_blocks);
    runner.for_each_chunk_mut(block_totals.as_mut_slice(), 1, |start_b, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let b = start_b + k;
            let lo = b * BLOCK;
            let hi = (lo + BLOCK).min(n);
            let mut sum = 0u64;
            if let Some(slice) = values.get(lo..hi) {
                for &v in slice {
                    sum = sum.saturating_add(v);
                }
            }
            *slot = sum;
        }
    });
    let mut total = 0u64;
    for slot in block_totals.iter_mut() {
        let v = *slot;
        *slot = total;
        total = total.saturating_add(v);
    }
    let bases = block_totals.as_slice();
    if let Some(out_slice) = offsets.get_mut(..n) {
        runner.for_each_chunk_mut(out_slice, BLOCK, |start, chunk| {
            let mut pos = start;
            let end = start + chunk.len();
            while pos < end {
                let b = pos / BLOCK;
                let block_lo = b * BLOCK;
                let block_hi = (block_lo + BLOCK).min(end);
                let mut acc = bases.get(b).copied().unwrap_or(0);
                if pos > block_lo
                    && let Some(lead) = values.get(block_lo..pos)
                {
                    for &v in lead {
                        acc = acc.saturating_add(v);
                    }
                }
                for idx in pos..block_hi {
                    if let Some(dst) = chunk.get_mut(idx - start) {
                        *dst = acc;
                    }
                    acc = acc.saturating_add(values.get(idx).copied().unwrap_or(0));
                }
                pos = block_hi;
            }
        });
    }
    block_totals.free();
    total
}

/// 2-pass parallel exclusive prefix sum for `usize` counts/offsets in `O(N/P + P)` (zero `unsafe`,
/// bit-for-bit identical across worker counts).
pub(crate) fn parallel_prefix_sum_usize<R: ExportRunner>(
    values: &[usize],
    offsets: &mut [usize],
    runner: &R,
) -> usize using alloc: Alloc<'_> {
    const BLOCK: usize = 512;
    let n = values.len().min(offsets.len());
    if n == 0 {
        return 0;
    }
    if n <= BLOCK * 2 {
        let mut acc = 0usize;
        for (dst, &v) in offsets.iter_mut().zip(values.iter()) {
            *dst = acc;
            acc = acc.saturating_add(v);
        }
        return acc;
    }
    let num_blocks = n.div_ceil(BLOCK);
    let mut block_totals = Vec::from_elem(0usize, num_blocks);
    runner.for_each_chunk_mut(block_totals.as_mut_slice(), 1, |start_b, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let b = start_b + k;
            let lo = b * BLOCK;
            let hi = (lo + BLOCK).min(n);
            let mut sum = 0usize;
            if let Some(slice) = values.get(lo..hi) {
                for &v in slice {
                    sum = sum.saturating_add(v);
                }
            }
            *slot = sum;
        }
    });
    let mut total = 0usize;
    for slot in block_totals.iter_mut() {
        let v = *slot;
        *slot = total;
        total = total.saturating_add(v);
    }
    let bases = block_totals.as_slice();
    if let Some(out_slice) = offsets.get_mut(..n) {
        runner.for_each_chunk_mut(out_slice, BLOCK, |start, chunk| {
            let mut pos = start;
            let end = start + chunk.len();
            while pos < end {
                let b = pos / BLOCK;
                let block_lo = b * BLOCK;
                let block_hi = (block_lo + BLOCK).min(end);
                let mut acc = bases.get(b).copied().unwrap_or(0);
                if pos > block_lo
                    && let Some(lead) = values.get(block_lo..pos)
                {
                    for &v in lead {
                        acc = acc.saturating_add(v);
                    }
                }
                for idx in pos..block_hi {
                    if let Some(dst) = chunk.get_mut(idx - start) {
                        *dst = acc;
                    }
                    acc = acc.saturating_add(values.get(idx).copied().unwrap_or(0));
                }
                pos = block_hi;
            }
        });
    }
    block_totals.free();
    total
}

/// Fine-grained sub-phase wall-clock durations (in nanoseconds) recorded during one
/// [`crate::export_par`] call when the [`ExportRunner`] provides a monotonic clock.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct ExportLinkTimes {
    pub eh_room_ns: u64,
    pub order_ns: u64,
    pub fold_ns: u64,
    pub reloc_ns: u64,
    pub fixups_ns: u64,
    pub eh_sections_ns: u64,
    pub write_ns: u64,
    pub uuid_ns: u64,
    pub sign_ns: u64,
}

/// Strategy trait for parallel slice partitioning and optional monotonic timing inside
/// `blaze-export`.
pub trait ExportRunner {
    /// Applies `f(chunk_start_index, chunk)` across contiguous disjoint chunks covering `out`
    /// exactly once. `min_chunk` is a granularity floor (`>= 1`).
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync;

    /// Splits `buf` at monotonically non-decreasing offsets `splits` (`splits.len() >= 1`,
    /// `splits[0] == 0`, `*splits.last() == buf.len()`) and applies `f(part_idx, part_slice)` to
    /// each of the `splits.len() - 1` disjoint slices, storing the result in `results[part_idx]`.
    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync;

    /// Returns a monotonic timestamp in nanoseconds, or `0` when timing is disabled.
    fn now_ns(&self) -> u64 {
        0
    }
}

/// Sequential [`ExportRunner`] running every chunk inline on the caller's thread with zero
/// overhead.
#[derive(Clone, Copy, Default, Debug)]
pub struct SequentialExportRunner;

impl ExportRunner for SequentialExportRunner {
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], _min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        if !out.is_empty() {
            f(0, out);
        }
    }

    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        let mut rest = buf;
        let mut prev = 0usize;
        for (part_idx, &end) in splits.iter().skip(1).enumerate() {
            let len = end.saturating_sub(prev);
            let (head, tail) = rest.split_at_mut(len);
            let val = f(part_idx, head);
            if let Some(slot) = results.get_mut(part_idx) {
                *slot = Some(val);
            }
            rest = tail;
            prev = end;
        }
    }
}
