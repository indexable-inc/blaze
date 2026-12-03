//! Zero-`unsafe` byte output cursor over a [`Vec<u8, A>`], reverse bitstream reader
//! ([`RevBitCursor`], [`RevBitSlack8`]), slice writer ([`SliceWriter`]), and SWAR
//! [`common_prefix_len`].
//!
//! Designed for high-throughput compression/decompression (`bstd::zstd`, `bstd::lz4`,
//! `bstd::snappy`) and serializers using safe slice operations (`split_first_chunk`,
//! `split_first_chunk_mut`, `split_last_chunk`, `split_at_mut_checked`, `from_le_bytes`,
//! `copy_from_slice`) with zero `unsafe` blocks.

#![forbid(unsafe_code)]

use core::alloc::Allocator;

use crate::{AllocFailure, Int, Vec};

/// A decoded LZ77 sequence `(lit_len, match_len, offset)` for batched execution via
/// [`ByteCursor::exec_seq_batch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeqOp {
    pub lit_len: u32,
    pub match_len: u32,
    pub offset: u32,
}

impl SeqOp {
    /// Zero-initialized placeholder entry for fixed-size stack batches.
    pub const ZERO: Self = Self { lit_len: 0, match_len: 0, offset: 0 };
}

/// Outcome of [`ByteCursor::exec_seq_leaf_checked`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SeqLeafResult {
    /// Sequence executed inline and `ByteCursor::len` advanced.
    Done,
    /// Valid sequence that needs general out-of-line handling (e.g., `lit_len > 32`,
    /// or final literal/output slack region; for [`ByteCursor::exec_seq_leaf_checked`] also
    /// `offset < 8` or `offset < 16 && match_len > 16`).
    Pending,
    /// `lit_pos + lit_len > literals.len()`.
    LitOverflow,
    /// `self.len + lit_len + match_len > block_out_limit`.
    OutOverflow,
    /// `offset == 0 || offset > max_off`.
    BadOffset,
}

/// A safe, zero-pre-zeroing append cursor over a [`Vec<u8, A>`].
pub struct ByteCursor<'a, A: Allocator> {
    vec: &'a mut Vec<u8, A>,
}

impl<'a, A: Allocator> ByteCursor<'a, A> {
    /// Open a [`ByteCursor`] appending at the current end of `vec`.
    #[inline]
    pub fn new(vec: &'a mut Vec<u8, A>) -> Self {
        Self { vec }
    }

    /// Number of initialized bytes currently in the underlying vector.
    #[inline(always)]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.vec.len()
    }

    /// Returns `true` when zero bytes have been written.
    #[inline(always)]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.vec.is_empty()
    }

    /// Total allocated capacity of the underlying vector in bytes.
    #[inline(always)]
    #[must_use]
    pub const fn cap(&self) -> usize {
        self.vec.capacity()
    }

    /// Allocated spare bytes remaining before a reallocation is required.
    #[inline(always)]
    #[must_use]
    pub const fn spare(&self) -> usize {
        self.vec.capacity() - self.vec.len()
    }

    /// Borrow the initialized prefix `0..self.len`.
    #[inline(always)]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        self.vec.as_slice()
    }

    /// Ensure at least `additional` spare bytes are available without zeroing them.
    #[inline(always)]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        self.vec.try_reserve(additional)
    }

    /// Append a single byte if at least 1 spare byte is available. Returns `false` if out of room.
    #[inline(always)]
    pub fn push_within_cap(&mut self, byte: u8) -> bool {
        if self.vec.len() >= self.vec.capacity() {
            return false;
        }
        self.vec.push(byte);
        true
    }

    /// Append a single byte, reserving capacity if needed.
    #[inline(always)]
    pub fn try_push(&mut self, byte: u8) -> Result<(), AllocFailure> {
        self.vec.try_push(byte).map_err(|r| r.why)
    }

    /// Append `bytes` if enough spare capacity is already reserved. Returns `false` otherwise.
    #[inline(always)]
    pub fn write_array_within_cap<const N: usize>(&mut self, bytes: [u8; N]) -> bool {
        if N > self.spare() {
            return false;
        }
        self.vec.extend_from_slice(&bytes);
        true
    }

    /// Append all bytes of `src`, reserving capacity if needed.
    #[inline(always)]
    pub fn try_write_slice(&mut self, src: &[u8]) -> Result<(), AllocFailure> {
        if src.is_empty() {
            return Ok(());
        }
        self.vec.try_extend_from_slice(src)
    }

    /// Append `count` copies of `byte` directly into spare capacity, reserving if needed.
    #[inline(always)]
    pub fn try_fill_bytes(&mut self, byte: u8, count: usize) -> Result<(), AllocFailure> {
        if count == 0 {
            return Ok(());
        }
        self.vec.try_reserve(count)?;
        let pat = [byte; 64];
        let mut rem = count;
        while rem > 0 {
            let chunk = rem.min(pat.len());
            if let Some(src) = pat.get(..chunk) {
                self.vec.extend_from_slice(src);
            }
            rem -= chunk;
        }
        Ok(())
    }

    /// Copy `lit_len` bytes from `literals[lit_pos..]` into spare capacity.
    /// Returns `false` if `literals` or spare capacity is insufficient.
    #[inline(always)]
    pub fn write_lits_wild(&mut self, literals: &[u8], lit_pos: usize, lit_len: usize) -> bool {
        if lit_len == 0 {
            return true;
        }
        let Some(end) = lit_pos.checked_add(lit_len) else {
            return false;
        };
        let Some(src) = literals.get(lit_pos..end) else {
            return false;
        };
        if lit_len > self.spare() {
            return false;
        }
        self.vec.extend_from_slice(src);
        true
    }

    /// Copy an LZ77 back-reference of `match_len` bytes from `self.len - offset` into spare
    /// capacity (`self.len..self.len + match_len`).
    ///
    /// Returns `false` if `offset == 0`, `offset > self.len`, or `match_len > self.spare()`.
    #[inline(always)]
    pub fn copy_match_within_cap(&mut self, offset: usize, match_len: usize) -> bool {
        if offset == 0 || offset > self.vec.len() {
            return false;
        }
        if match_len > self.spare() {
            return false;
        }
        copy_match_safe(self.vec, offset, match_len);
        true
    }

    /// Write an 8-byte little-endian word into spare capacity and advance `self.len` by `adv`
    /// (`adv <= 8`). Returns `false` if `adv > 8` or fewer than 8 spare bytes remain.
    #[inline(always)]
    pub fn write_u64_le_adv(&mut self, word: u64, adv: usize) -> bool {
        if adv > 8 || self.spare() < 8 {
            return false;
        }
        let bytes = word.to_le_bytes();
        let Some(chunk) = bytes.get(..adv) else {
            return false;
        };
        self.vec.extend_from_slice(chunk);
        true
    }

    /// Fused Zstandard sequence execution (`literals` + `match`) in a single bounds check.
    ///
    /// Returns `true` on success, `false` if bounds/capacity are violated.
    #[inline(always)]
    pub fn exec_seq_within_cap(
        &mut self,
        literals: &[u8],
        lit_pos: usize,
        lit_len: usize,
        offset: usize,
        match_len: usize,
    ) -> bool {
        let Some(lit_end) = lit_pos.checked_add(lit_len) else {
            return false;
        };
        let Some(src_lits) = literals.get(lit_pos..lit_end) else {
            return false;
        };
        let Some(seq_out) = lit_len.checked_add(match_len) else {
            return false;
        };
        if seq_out > self.spare() {
            return false;
        }
        let after_lit = self.vec.len() + lit_len;
        if offset == 0 || offset > after_lit {
            return false;
        }
        if !src_lits.is_empty() {
            self.vec.extend_from_slice(src_lits);
        }
        copy_match_safe(self.vec, offset, match_len);
        true
    }

    /// Call-free inline fast path for executing one decoded LZ77 sequence inside a fused decoder
    /// loop (`decode_exec_leaf`).
    ///
    /// Executes whenever `lit_len <= 32`, `lit_pos <= literals.len().saturating_sub(32)`,
    /// `after_lit + match_len <= self.cap.saturating_sub(48)`, `offset <= after_lit`,
    /// `offset >= 8`, and `!(offset < 16 && match_len > 16)`.
    /// Returns `false` without mutating `self.len` on rare cases so the caller can dispatch
    /// that single sequence out-of-line.
    #[inline(always)]
    pub fn try_exec_seq_leaf(
        &mut self,
        literals: &[u8],
        lit_pos: usize,
        lit_len: usize,
        offset: usize,
        match_len: usize,
    ) -> bool {
        let len = self.vec.len();
        let cap = self.vec.capacity();
        let after_lit = len.saturating_add(lit_len);
        let next_out = after_lit.saturating_add(match_len);
        if lit_len > 32
            || literals.len() < 32
            || lit_pos > literals.len() - 32
            || cap < 48
            || next_out > cap - 48
            || offset == 0
            || offset > after_lit
        {
            return false;
        }
        if offset < 16 && (offset < 8 || match_len > 16) {
            return false;
        }
        let Some(lit_end) = lit_pos.checked_add(lit_len) else {
            return false;
        };
        let Some(src_lits) = literals.get(lit_pos..lit_end) else {
            return false;
        };
        if !src_lits.is_empty() {
            self.vec.extend_from_slice(src_lits);
        }
        copy_match_safe(self.vec, offset, match_len);
        true
    }

    /// Call-free inline fast path with unified single-check validation for fused Zstandard
    /// sequence execution.
    ///
    /// Verifies literal bounds, `block_out_limit`, capacity slack, and window-clamped `offset`
    /// bounds once up front, then executes inline. On any non-[`SeqLeafResult::Done`] outcome,
    /// `self.len` is left unchanged.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    pub fn exec_seq_leaf_checked(
        &mut self,
        literals: &[u8],
        lit_pos: usize,
        lit_len: usize,
        offset: usize,
        match_len: usize,
        block_out_limit: usize,
        frame_start: usize,
        win_usize: usize,
        full_window: bool,
    ) -> SeqLeafResult {
        let len = self.vec.len();
        let cap = self.vec.capacity();
        let after_lit = len.saturating_add(lit_len);
        let next_out = after_lit.saturating_add(match_len);
        let max_off = if full_window {
            after_lit
        } else {
            after_lit.saturating_sub(frame_start).min(win_usize)
        };
        if lit_len > 32
            || literals.len() < 32
            || lit_pos > literals.len() - 32
            || cap < 48
            || next_out > block_out_limit.min(cap - 48)
            || offset.wrapping_sub(1) >= max_off
        {
            let Some(lit_end) = lit_pos.checked_add(lit_len) else {
                return SeqLeafResult::LitOverflow;
            };
            if lit_end > literals.len() {
                return SeqLeafResult::LitOverflow;
            }
            let Some(exact_after_lit) = len.checked_add(lit_len) else {
                return SeqLeafResult::OutOverflow;
            };
            let Some(exact_next_out) = exact_after_lit.checked_add(match_len) else {
                return SeqLeafResult::OutOverflow;
            };
            if exact_next_out > block_out_limit {
                return SeqLeafResult::OutOverflow;
            }
            let exact_max_off = if full_window {
                exact_after_lit
            } else {
                exact_after_lit.saturating_sub(frame_start).min(win_usize)
            };
            if offset.wrapping_sub(1) >= exact_max_off {
                return SeqLeafResult::BadOffset;
            }
            return SeqLeafResult::Pending;
        }

        if offset < 16 && (offset < 8 || match_len > 16) {
            return SeqLeafResult::Pending;
        }

        let Some(lit_end) = lit_pos.checked_add(lit_len) else {
            return SeqLeafResult::LitOverflow;
        };
        let Some(src_lits) = literals.get(lit_pos..lit_end) else {
            return SeqLeafResult::LitOverflow;
        };
        if !src_lits.is_empty() {
            self.vec.extend_from_slice(src_lits);
        }
        copy_match_safe(self.vec, offset, match_len);
        SeqLeafResult::Done
    }

    /// Execute a batch of decoded LZ77 sequences (`&[SeqOp]`) back-to-back.
    ///
    /// Returns `false` if any sequence violates `literals`, `self.spare()`, or `offset` bounds.
    #[inline(never)]
    pub fn exec_seq_batch(
        &mut self,
        literals: &[u8],
        lit_pos: &mut usize,
        seqs: &[SeqOp],
    ) -> bool {
        let lit_total = literals.len();
        let mut lp = *lit_pos;
        if lp > lit_total {
            return false;
        }

        for seq in seqs {
            let lit_len = seq.lit_len.widen_to::<usize>();
            let match_len = seq.match_len.widen_to::<usize>();
            let offset = seq.offset.widen_to::<usize>();

            let Some(lit_end) = lp.checked_add(lit_len) else {
                *lit_pos = lp;
                return false;
            };
            let Some(src_lits) = literals.get(lp..lit_end) else {
                *lit_pos = lp;
                return false;
            };
            let Some(seq_out) = lit_len.checked_add(match_len) else {
                *lit_pos = lp;
                return false;
            };
            if seq_out > self.spare() {
                *lit_pos = lp;
                return false;
            }
            let after_lit = self.vec.len() + lit_len;
            if offset.wrapping_sub(1) >= after_lit {
                *lit_pos = lp;
                return false;
            }

            if !src_lits.is_empty() {
                self.vec.extend_from_slice(src_lits);
            }
            lp = lit_end;
            copy_match_safe(self.vec, offset, match_len);
        }

        *lit_pos = lp;
        true
    }

    /// Open a [`SeqExecCtx`] for fused Zstandard sequence decoding.
    ///
    /// Specializes window bounds via `WINDOW_FULL`:
    /// - `WINDOW_FULL == false`: bounds `offset <= after_lit - window_base`. Callers should cap
    ///   `block_out_limit` at `frame_start + max_window` when the block straddles the window
    ///   boundary.
    /// - `WINDOW_FULL == true`: verifies once that `self.len - frame_start >= max_window`, then
    ///   bounds `offset <= max_window`.
    ///
    /// Call [`SeqExecCtx::commit`] (or [`SeqExecCtx::finish`]) after the loop.
    #[inline(always)]
    #[must_use]
    pub fn seq_exec_ctx<'b, const WINDOW_FULL: bool>(
        &'b mut self,
        literals: &'b [u8],
        lit_pos: usize,
        block_out_limit: usize,
        frame_start: usize,
        max_window: usize,
    ) -> SeqExecCtx<'b, 'a, A, WINDOW_FULL> {
        let cur_len = self.vec.len();
        let cap = self.vec.capacity();
        let window_base = frame_start.min(cur_len);

        let window_ok = !WINDOW_FULL || cur_len - window_base >= max_window;
        let out_limit = if window_ok && cap >= 48 {
            let safe_idx = block_out_limit.min(cap - 48);
            if cur_len <= safe_idx {
                safe_idx + 1
            } else {
                cur_len
            }
        } else {
            cur_len
        };

        let lit_total = literals.len();
        let clamped_lit = lit_pos.min(lit_total);
        let lit_limit = if lit_total >= 32 && clamped_lit <= lit_total - 32 {
            lit_total - 31
        } else {
            clamped_lit
        };

        SeqExecCtx {
            cursor: self,
            literals,
            lit_pos: clamped_lit,
            lit_limit,
            out_limit,
            window_base,
            max_window,
        }
    }

    /// Commit the written length back into the underlying [`Vec<u8, A>`].
    #[inline(always)]
    pub fn finish(self) {
        let _ = self;
    }
}

/// Safe, zero-`unsafe` LZ77 back-reference copy into `vec`'s already-reserved spare capacity.
///
/// Caller verifies `1 <= offset <= vec.len()` and `match_len <= vec.capacity() - vec.len()`.
#[inline(always)]
fn copy_match_safe<A: Allocator>(vec: &mut Vec<u8, A>, offset: usize, match_len: usize) {
    if match_len == 0 {
        return;
    }
    let len = vec.len();
    if offset == 0 || offset > len {
        return;
    }

    // Fast path 1: non-overlapping short match (`<= 32` bytes) stays in 1-2 NEON registers.
    if offset >= match_len && match_len <= 32 {
        let mut tmp = [0u8; 32];
        let src_start = len - offset;
        if let (Some(src), Some(dst)) =
            (vec.as_slice().get(src_start..src_start + match_len), tmp.get_mut(..match_len))
        {
            dst.copy_from_slice(src);
            vec.extend_from_slice(dst);
        }
        return;
    }

    // Fast path 2: RLE (`offset == 1`).
    if offset == 1 {
        if let Some(&byte) = vec.as_slice().last() {
            let pat = [byte; 64];
            let mut rem = match_len;
            while rem > 0 {
                let chunk = rem.min(pat.len());
                if let Some(src) = pat.get(..chunk) {
                    vec.extend_from_slice(src);
                }
                rem -= chunk;
            }
        }
        return;
    }

    // Fast path 3: overlapping short repeat (`2 <= offset < 64` and `offset < match_len`).
    // Double the period in a 64-byte stack buffer so `filled == offset * 2^k <= 64` is an exact
    // multiple of `offset`, then emit in chunks of `filled`.
    if offset < 64 && offset < match_len {
        let mut pat = [0u8; 64];
        if let (Some(seed), Some(dst)) =
            (vec.as_slice().get(len - offset..len), pat.get_mut(..offset))
        {
            dst.copy_from_slice(seed);
        }
        let mut filled = offset;
        while filled * 2 <= pat.len() && filled < match_len {
            pat.copy_within(0..filled, filled);
            filled *= 2;
        }
        let mut rem = match_len;
        while rem > 0 {
            let chunk = rem.min(filled);
            if let Some(src) = pat.get(..chunk) {
                vec.extend_from_slice(src);
            }
            rem -= chunk;
        }
        return;
    }

    // General path (`offset >= 64` or `offset >= match_len`): copy in 64-byte chunks.
    // Because `vec.len() - src_pos == offset >= chunk` is invariant on every step, `src_pos..src_pos + chunk`
    // is always strictly within the initialized prefix.
    let mut buf = [0u8; 64];
    let mut src_pos = len - offset;
    let mut rem = match_len;
    while rem > 0 {
        let chunk = rem.min(buf.len()).min(offset);
        if let (Some(src), Some(dst)) =
            (vec.as_slice().get(src_pos..src_pos + chunk), buf.get_mut(..chunk))
        {
            dst.copy_from_slice(src);
            vec.extend_from_slice(dst);
        }
        src_pos += chunk;
        rem -= chunk;
    }
}

/// Safe sequence execution cursor for fused Zstandard decoding.
///
/// Specializes window bounds via `WINDOW_FULL` (`false`: growing window relative to `window_base`;
/// `true`: full `max_window` history verified up front).
pub struct SeqExecCtx<'b, 'a, A: Allocator, const WINDOW_FULL: bool> {
    cursor: &'b mut ByteCursor<'a, A>,
    literals: &'b [u8],
    lit_pos: usize,
    lit_limit: usize,
    out_limit: usize,
    window_base: usize,
    max_window: usize,
}

impl<A: Allocator, const WINDOW_FULL: bool> SeqExecCtx<'_, '_, A, WINDOW_FULL> {
    /// Number of initialized bytes written so far (including bytes executed in this context).
    #[inline(always)]
    #[must_use]
    pub fn len(&self) -> usize {
        self.cursor.len()
    }

    /// Returns `true` when zero bytes have been written so far.
    #[inline(always)]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.cursor.is_empty()
    }

    /// Current byte offset within the `literals` slice passed to [`ByteCursor::seq_exec_ctx`].
    #[inline(always)]
    #[must_use]
    pub fn lit_pos(&self) -> usize {
        self.lit_pos
    }

    /// Commit the cursor state back to the parent [`ByteCursor`].
    #[inline(always)]
    pub fn commit(&mut self) {}

    /// Consume this context and commit back to the parent [`ByteCursor`].
    #[inline(always)]
    pub fn finish(mut self) {
        self.commit();
    }

    /// Execute one decoded sequence inline using safe slice copies.
    ///
    /// Returns `true` when executed (`self.len` advanced by `lit_len + match_len`, `self.lit_pos`
    /// advanced by `lit_len`). Returns `false` without mutating `self.len`, `self.lit_pos`, or
    /// output memory whenever `offset == 0`, literal/output slack is exhausted (including
    /// `lit_len > lit_limit - lit_pos` for `lit_len > 32`), or `offset` exceeds the active window.
    #[inline(always)]
    pub fn exec_leaf_fast(&mut self, lit_len: u32, offset: u32, match_len: u32) -> bool {
        if self.lit_pos >= self.lit_limit {
            return false;
        }
        let cur_len = self.cursor.len();
        let avail_out = self.out_limit.saturating_sub(cur_len);
        let total_u64 = u64::from(lit_len) + u64::from(match_len);
        if total_u64 >= avail_out.widen_to::<u64>() {
            return false;
        }

        let ll = lit_len.widen_to::<usize>();
        let ml = match_len.widen_to::<usize>();
        let off = offset.widen_to::<usize>();

        let after_lit = cur_len + ll;
        let max_off = if WINDOW_FULL {
            self.max_window
        } else {
            after_lit.saturating_sub(self.window_base)
        };
        if off.wrapping_sub(1) >= max_off {
            return false;
        }

        if ll > 32 {
            let lit_slack = self.lit_limit - self.lit_pos;
            if ll > lit_slack {
                return false;
            }
        }

        let Some(lit_end) = self.lit_pos.checked_add(ll) else {
            return false;
        };
        let Some(src_lits) = self.literals.get(self.lit_pos..lit_end) else {
            return false;
        };

        if !src_lits.is_empty() {
            self.cursor.vec.extend_from_slice(src_lits);
        }
        self.lit_pos = lit_end;
        copy_match_safe(self.cursor.vec, off, ml);
        true
    }
}

/// Reads a little-endian `u64` starting at `bytes[pos..pos + 8]` using `split_first_chunk`.
#[inline(always)]
fn read_u64_le_at(bytes: &[u8], pos: usize) -> Option<u64> {
    let tail = bytes.get(pos..)?;
    let (&chunk, _) = tail.split_first_chunk::<8>()?;
    Some(u64::from_le_bytes(chunk))
}

/// Safe slice-based reverse bitstream reader for RFC 8878 Zstandard (Huffman & FSE).
///
/// Maintains `self.pos <= self.bytes.len()`, and whenever `self.pos > 0` the borrowed slice has
/// length `>= 8` with `self.pos..self.pos + 8` strictly within `self.bytes`.
#[derive(Clone, Copy)]
pub struct RevBitCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
    container: u64,
    bits_consumed: u32,
}

impl<'a> RevBitCursor<'a> {
    /// Open a reverse bitstream, stripping the high padding zeros and sentinel `1` bit in the
    /// final byte. Returns `None` if `bytes` is empty or its final byte is `0`.
    #[inline(always)]
    pub fn new(bytes: &'a [u8]) -> Option<Self> {
        let &last = bytes.last()?;
        if last == 0 {
            return None;
        }
        let leading = last.leading_zeros();
        let n = bytes.len();
        if let Some((_, &tail)) = bytes.split_last_chunk::<8>() {
            Some(Self {
                bytes,
                pos: n - 8,
                container: u64::from_le_bytes(tail),
                bits_consumed: leading + 1,
            })
        } else {
            let mut buf = [0u8; 8];
            if let Some(dst) = buf.get_mut(..n) {
                dst.copy_from_slice(bytes);
            }
            let unused_high = (8 - n).truncate_to::<u32>();
            Some(Self {
                bytes,
                pos: 0,
                container: u64::from_le_bytes(buf),
                bits_consumed: unused_high * 8 + leading + 1,
            })
        }
    }

    /// Unread bytes strictly below `self.pos` (`0` once the tail window is reached).
    #[inline(always)]
    #[must_use]
    pub fn avail_bytes(&self) -> usize {
        self.pos
    }

    /// Number of top bits already consumed from `container` (`0..=64`).
    #[inline(always)]
    #[must_use]
    pub const fn bits_consumed(&self) -> u32 {
        self.bits_consumed
    }

    /// Bulk-refill `container` in one little-endian 64-bit load.
    ///
    /// Returns `true` on the fast path (`self.bits_consumed <= 7`, at least 57 bits live, and
    /// `self.pos > 0` still holds). Returns `false` when the stream reaches the final `<= 8` bytes
    /// (tail window); `container` is still updated to the exact tail state.
    #[inline(always)]
    pub fn reload(&mut self) -> bool {
        let avail = self.pos;
        let adv = (self.bits_consumed >> 3).widen_to::<usize>();
        if avail > adv {
            let next_pos = avail - adv;
            if let Some(word) = read_u64_le_at(self.bytes, next_pos) {
                self.pos = next_pos;
                self.container = word;
                self.bits_consumed &= 7;
                return true;
            }
            false
        } else {
            if avail > 0 {
                let step = avail.truncate_to::<u32>();
                self.bits_consumed = self.bits_consumed.saturating_sub(step * 8);
                self.pos = 0;
                if let Some((&head, _)) = self.bytes.split_first_chunk::<8>() {
                    self.container = u64::from_le_bytes(head);
                }
            }
            false
        }
    }

    /// Call-free, branch-minimal reload for loops that guard `self.avail_bytes() >= 8` and
    /// `self.bits_consumed() < 64`.
    /// Returns `false` if `< 8` unread bytes remain or `bits_consumed >= 64`.
    #[inline(always)]
    pub fn reload_if_slack8(&mut self) -> bool {
        if self.pos < 8 || self.bits_consumed >= 64 {
            return false;
        }
        let adv = (self.bits_consumed >> 3).widen_to::<usize>();
        let next_pos = self.pos - adv;
        let Some(word) = read_u64_le_at(self.bytes, next_pos) else {
            return false;
        };
        self.pos = next_pos;
        self.container = word;
        self.bits_consumed &= 7;
        true
    }

    /// Call-free, branch-minimal reload for loops that already guard `self.avail_bytes() >= 16`.
    /// Clamps safely to `0` if called with less slack.
    #[inline(always)]
    pub fn reload_fast(&mut self) {
        let avail = self.pos;
        if avail > 0 {
            let adv = (self.bits_consumed >> 3).widen_to::<usize>();
            let step = adv.min(avail);
            let next_pos = avail - step;
            if let Some(word) = read_u64_le_at(self.bytes, next_pos) {
                self.pos = next_pos;
                self.container = word;
                let step_bits = step.truncate_to::<u32>() << 3;
                self.bits_consumed = self.bits_consumed.saturating_sub(step_bits);
            }
        }
    }

    /// Return the current bit container shifted left by `bits_consumed & 63` so the next unread
    /// bits sit at the MSB (`63` down). Enables parallel multi-field bit extraction after a
    /// verified reload (`bits_consumed <= 7`, `>= 57` live bits).
    #[inline(always)]
    #[must_use]
    pub const fn bits_window(&self) -> u64 {
        self.container.wrapping_shl(self.bits_consumed)
    }

    /// Branchless peek of `64 - shift_r` bits (`1..=16`). Caller must ensure `bits_consumed < 64`.
    #[inline(always)]
    #[must_use]
    pub fn peek_fast(&self, shift_r: u32) -> usize {
        let shifted = (self.container << self.bits_consumed) >> shift_r;
        shifted.truncate_to::<u16>().widen_to::<usize>()
    }

    /// Branchless advance of `n` bits after a verified fast peek.
    #[inline(always)]
    pub const fn advance_fast(&mut self, n: u32) {
        self.bits_consumed += n;
    }

    /// Branchless read of `n` bits (`0..=32`). Caller must ensure `bits_consumed < 64` and
    /// `bits_consumed + n <= 64`.
    #[inline(always)]
    pub fn read_bits_branchless(&mut self, n: u32) -> u32 {
        let shifted = ((self.container << self.bits_consumed) >> 1) >> (63 - n);
        self.bits_consumed += n;
        shifted.truncate_to::<u32>()
    }

    /// Read exactly `n` bits (`0..=32`), reloading if needed.
    #[inline(always)]
    pub fn read_bits(&mut self, n: u32) -> Option<u32> {
        if n == 0 {
            return Some(0);
        }
        if n > 32 {
            return None;
        }
        if self.bits_consumed + n > 64 {
            let _ = self.reload();
        }
        let next = self.bits_consumed + n;
        if next > 64 {
            return None;
        }
        let shifted = (self.container << self.bits_consumed) >> (64 - n);
        self.bits_consumed = next;
        Some(shifted.truncate_to::<u32>())
    }

    /// Peek `n` bits (`1..=11`) for Huffman tail lookup, right-padding with zeros near stream end.
    #[inline(always)]
    pub fn peek_bits_padded(&mut self, n: u32) -> u32 {
        if self.bits_consumed + n > 64 && self.avail_bytes() > 0 {
            let _ = self.reload();
        }
        if self.bits_consumed >= 64 {
            return 0;
        }
        let shifted = (self.container << self.bits_consumed) >> (64 - n);
        shifted.truncate_to::<u16>().widen_to::<u32>()
    }

    /// Consume `n` bits (`0..=32`), returning `false` if fewer than `n` bits remain.
    #[inline(always)]
    pub fn consume_bits(&mut self, n: u32) -> bool {
        if n == 0 {
            return true;
        }
        if self.bits_consumed + n > 64 {
            let _ = self.reload();
        }
        let next = self.bits_consumed + n;
        if next > 64 {
            return false;
        }
        self.bits_consumed = next;
        true
    }

    /// Returns `true` when every bit in the reverse bitstream has been consumed.
    #[inline(always)]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.pos == 0 && self.bits_consumed == 64
    }

    /// Returns `true` when at least 8 unread bytes remain below `self.pos` and `bits_consumed < 64`.
    #[inline(always)]
    #[must_use]
    pub fn has_slack8(&self) -> bool {
        self.avail_bytes() >= 8 && self.bits_consumed < 64
    }

    /// Returns `true` when at least 16 unread bytes remain below `self.pos` and
    /// `bits_consumed < 64`.
    #[inline(always)]
    #[must_use]
    pub fn has_slack16(&self) -> bool {
        self.avail_bytes() >= 16 && self.bits_consumed < 64
    }

    /// Open a [`RevBitSlack8`] cursor from `self`.
    ///
    /// Callers check [`Self::has_slack8`] (or [`Self::has_slack16`]) before entering a hot loop
    /// and call [`RevBitSlack8::commit_to`] once on exit to write the position and reloaded
    /// `container` back to `self`.
    #[inline(always)]
    #[must_use]
    pub fn open_slack8(&self) -> RevBitSlack8<'a> {
        RevBitSlack8 {
            bytes: self.bytes,
            pos: self.pos,
            bits_consumed: u64::from(self.bits_consumed),
            has_slack: self.pos >= 8,
        }
    }
}

/// Safe reverse bitstream cursor for hot loops with `>= 8` bytes of slack.
pub struct RevBitSlack8<'a> {
    bytes: &'a [u8],
    pos: usize,
    bits_consumed: u64,
    has_slack: bool,
}

impl<'a> RevBitSlack8<'a> {
    /// Unread bytes strictly below `self.pos` (`0` when opened without 8-byte slack).
    #[inline(always)]
    #[must_use]
    pub fn avail_bytes(&self) -> usize {
        if self.has_slack { self.pos } else { 0 }
    }

    /// Reload an MSB-aligned 64-bit bit window when `self.avail_bytes() >= 8` and
    /// `bits_consumed < 64`, stepping `self.pos` down by `bits_consumed >> 3` (`<= 7`) and
    /// reducing `bits_consumed` modulo 8 (`<= 7`, leaving `>= 57` live bits at the MSB).
    ///
    /// Returns `None` without mutating `self` if fewer than 8 unread bytes remain or
    /// `bits_consumed >= 64`.
    #[inline(always)]
    pub fn reload_window_slack8(&mut self) -> Option<u64> {
        if !self.has_slack || self.pos < 8 || self.bits_consumed >= 64 {
            return None;
        }
        let adv = (self.bits_consumed >> 3).truncate_to::<usize>();
        let next_pos = self.pos - adv;
        let container = read_u64_le_at(self.bytes, next_pos)?;
        self.pos = next_pos;
        let rem_bits = self.bits_consumed & 7;
        self.bits_consumed = rem_bits;
        Some(container << rem_bits)
    }

    /// Reload an MSB-aligned 64-bit bit window when `self.avail_bytes() >= 16` and
    /// `bits_consumed < 64`, stepping `self.pos` down by `bits_consumed >> 3` (`<= 7`) and
    /// reducing `bits_consumed` modulo 8 (`<= 7`, leaving `>= 57` live bits at the MSB and
    /// `>= 9` unread bytes of slack below `self.pos` for a mid-sequence reload).
    ///
    /// Returns `None` without mutating `self` if fewer than 16 unread bytes remain or
    /// `bits_consumed >= 64`.
    #[inline(always)]
    pub fn reload_window_slack16(&mut self) -> Option<u64> {
        if !self.has_slack || self.pos < 16 || self.bits_consumed >= 64 {
            return None;
        }
        let adv = (self.bits_consumed >> 3).truncate_to::<usize>();
        let next_pos = self.pos - adv;
        let container = read_u64_le_at(self.bytes, next_pos)?;
        self.pos = next_pos;
        let rem_bits = self.bits_consumed & 7;
        self.bits_consumed = rem_bits;
        Some(container << rem_bits)
    }

    /// Branchless advance of `n` bits after a verified [`Self::reload_window_slack8`].
    #[inline(always)]
    pub const fn advance(&mut self, n: u64) {
        self.bits_consumed = self.bits_consumed.wrapping_add(n);
    }

    /// Write the updated cursor position and reloaded 64-bit `container` back into `dst`.
    #[inline(always)]
    pub fn commit_to(&self, dst: &mut RevBitCursor<'a>) {
        if self.has_slack {
            if let Some(container) = read_u64_le_at(self.bytes, self.pos) {
                dst.bytes = self.bytes;
                dst.pos = self.pos;
                dst.container = container;
                dst.bits_consumed = self.bits_consumed.saturate::<u32>();
            }
        } else if core::ptr::eq(dst.bytes.as_ptr(), self.bytes.as_ptr()) && dst.pos == self.pos {
            dst.bits_consumed = self.bits_consumed.saturate::<u32>();
        }
    }
}

/// Safe slice-based writer over a fixed `&'a mut [u8]` slice for batched 64-bit stores
/// (e.g., 4-stream `HUF_4X2` Huffman decoding).
pub struct SliceWriter<'a> {
    rest: &'a mut [u8],
}

impl<'a> SliceWriter<'a> {
    /// Wrap a mutable byte slice for safe batched writes.
    #[inline(always)]
    pub fn new(slice: &'a mut [u8]) -> Self {
        Self { rest: slice }
    }

    /// Remaining unwritten bytes in the slice.
    #[inline(always)]
    #[must_use]
    pub fn rem(&self) -> usize {
        self.rest.len()
    }

    /// Returns `true` when at least 8 bytes remain for a batched `u64` store.
    #[inline(always)]
    #[must_use]
    pub fn has_8(&self) -> bool {
        self.rest.len() >= 8
    }

    /// Store `word` in little-endian order and advance the cursor by `adv.min(8)`.
    ///
    /// Returns `false` without writing if fewer than 8 bytes remain, or returns `false` after
    /// clamping the advance to `8` if `adv > 8`.
    #[inline(always)]
    pub fn write_u64_le_adv(&mut self, word: u64, adv: usize) -> bool {
        let Some((head, _)) = self.rest.split_first_chunk_mut::<8>() else {
            return false;
        };
        *head = word.to_le_bytes();
        let step = adv.min(8);
        let taken = core::mem::take(&mut self.rest);
        if let Some((_, tail)) = taken.split_at_mut_checked(step) {
            self.rest = tail;
        }
        adv <= 8
    }

    /// Write a single byte, returning `false` without mutating if no room remains.
    #[inline(always)]
    pub fn write_u8(&mut self, byte: u8) -> bool {
        let taken = core::mem::take(&mut self.rest);
        let Some((first, tail)) = taken.split_first_mut() else {
            self.rest = taken;
            return false;
        };
        *first = byte;
        self.rest = tail;
        true
    }

    /// Copy `bytes` into the remaining slice, returning `false` without mutating if room is insufficient.
    #[inline(always)]
    pub fn write_slice(&mut self, bytes: &[u8]) -> bool {
        if bytes.len() > self.rest.len() {
            return false;
        }
        let taken = core::mem::take(&mut self.rest);
        let Some((head, tail)) = taken.split_at_mut_checked(bytes.len()) else {
            self.rest = taken;
            return false;
        };
        head.copy_from_slice(bytes);
        self.rest = tail;
        true
    }

    /// Write a fixed-size byte array, returning `false` without mutating if room is insufficient.
    #[inline(always)]
    pub fn write_array<const N: usize>(&mut self, bytes: [u8; N]) -> bool {
        let taken = core::mem::take(&mut self.rest);
        let Some((head, tail)) = taken.split_first_chunk_mut::<N>() else {
            self.rest = taken;
            return false;
        };
        *head = bytes;
        self.rest = tail;
        true
    }

    /// Write a big-endian `u16`, returning `false` if fewer than 2 bytes remain.
    #[inline(always)]
    pub fn write_u16_be(&mut self, v: u16) -> bool {
        self.write_array(v.to_be_bytes())
    }

    /// Write a little-endian `u16`, returning `false` if fewer than 2 bytes remain.
    #[inline(always)]
    pub fn write_u16_le(&mut self, v: u16) -> bool {
        self.write_array(v.to_le_bytes())
    }

    /// Write a big-endian `u32`, returning `false` if fewer than 4 bytes remain.
    #[inline(always)]
    pub fn write_u32_be(&mut self, v: u32) -> bool {
        self.write_array(v.to_be_bytes())
    }

    /// Write a little-endian `u32`, returning `false` if fewer than 4 bytes remain.
    #[inline(always)]
    pub fn write_u32_le(&mut self, v: u32) -> bool {
        self.write_array(v.to_le_bytes())
    }

    /// Write a big-endian `u64`, returning `false` if fewer than 8 bytes remain.
    #[inline(always)]
    pub fn write_u64_be(&mut self, v: u64) -> bool {
        self.write_array(v.to_be_bytes())
    }

    /// Write a little-endian `u64`, returning `false` if fewer than 8 bytes remain.
    #[inline(always)]
    pub fn write_u64_le(&mut self, v: u64) -> bool {
        self.write_array(v.to_le_bytes())
    }

    /// Consume the writer and return the remaining unwritten tail slice.
    #[inline(always)]
    #[must_use]
    pub fn into_rest(self) -> &'a mut [u8] {
        self.rest
    }
}

/// Error returned by [`ScratchBuf`] when a write would exceed the caller-supplied scratch slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScratchFull {
    /// Bytes already written before the refused write.
    pub written: usize,
    /// Total byte capacity of the scratch slice.
    pub capacity: usize,
    /// Bytes requested by the refused write.
    pub wanted: usize,
}

impl core::fmt::Display for ScratchFull {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "scratch buffer full: {}/{} bytes used, {} more requested",
            self.written, self.capacity, self.wanted
        )
    }
}

impl core::error::Error for ScratchFull {}

/// Reserved byte-offset token returned by [`ScratchBuf::reserve_patch`] for back-patching a
/// length prefix or header once the payload has been encoded (zero heap allocation, single pass).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PatchSlot<const N: usize> {
    offset: usize,
}

impl<const N: usize> PatchSlot<N> {
    /// Byte offset inside the [`ScratchBuf`] where the `N`-byte patch will be written.
    #[inline(always)]
    #[must_use]
    pub const fn offset(self) -> usize {
        self.offset
    }
}

/// Zero-allocation, reusable, `#![forbid(unsafe_code)]` write cursor over a caller-supplied
/// `&'a mut [u8]` slice (e.g., a stack array, task frame slice, or `TenantMemorySlice` scratch
/// arena).
///
/// Built for hot-path binary packet & NBT encoders (`encode_nbt_styled_components`, wire frames,
/// varint codecs):
/// - **Zero heap allocation** and **zero stored allocator**.
/// - **O(1) reuse** across packets via [`ScratchBuf::reset`] / [`ScratchBuf::clear`].
/// - **Single-pass length prefixing** via [`ScratchBuf::reserve_patch`] + [`ScratchBuf::patch`].
/// - **Speculative rollback** via [`ScratchBuf::checkpoint`] + [`ScratchBuf::rewind`].
pub struct ScratchBuf<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> ScratchBuf<'a> {
    /// Opens a fresh reusable write cursor at offset 0 of `buf`.
    #[inline(always)]
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    /// Number of bytes written so far.
    #[inline(always)]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.pos
    }

    /// Returns `true` when zero bytes have been written.
    #[inline(always)]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.pos == 0
    }

    /// Total capacity of the backing slice in bytes.
    #[inline(always)]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.buf.len()
    }

    /// Remaining unwritten capacity in bytes.
    #[inline(always)]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    /// Resets the write cursor to 0 in O(1) for reusing the same scratch slice on the next packet.
    #[inline(always)]
    pub fn reset(&mut self) {
        self.pos = 0;
    }

    /// Alias for [`Self::reset`].
    #[inline(always)]
    pub fn clear(&mut self) {
        self.pos = 0;
    }

    /// Saves the current write position for later O(1) rollback via [`Self::rewind`].
    #[inline(always)]
    #[must_use]
    pub const fn checkpoint(&self) -> usize {
        self.pos
    }

    /// Rolls the write cursor back to `mark` (clamped to `self.len()`).
    #[inline(always)]
    pub fn rewind(&mut self, mark: usize) {
        if mark < self.pos {
            self.pos = mark;
        }
    }

    /// Borrows the written prefix `&buf[..len]`.
    #[inline(always)]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.pos]
    }

    /// Mutably borrows the written prefix `&mut buf[..len]`.
    #[inline(always)]
    #[must_use]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.buf[..self.pos]
    }

    /// Consumes the cursor and returns the written slice `&'a [u8]`.
    #[inline(always)]
    #[must_use]
    pub fn finish(self) -> &'a [u8] {
        &self.buf[..self.pos]
    }

    /// Consumes the cursor and returns the written mutable slice `&'a mut [u8]`.
    #[inline(always)]
    #[must_use]
    pub fn finish_mut(self) -> &'a mut [u8] {
        &mut self.buf[..self.pos]
    }

    #[inline(always)]
    fn full(&self, wanted: usize) -> ScratchFull {
        ScratchFull { written: self.pos, capacity: self.buf.len(), wanted }
    }

    /// Appends a single byte, or returns [`ScratchFull`] without modifying the cursor.
    #[inline(always)]
    pub fn try_push_u8(&mut self, byte: u8) -> Result<(), ScratchFull> {
        let Some(slot) = self.buf.get_mut(self.pos) else {
            return Err(self.full(1));
        };
        *slot = byte;
        self.pos += 1;
        Ok(())
    }

    /// Appends `bytes`, or returns [`ScratchFull`] without modifying the cursor.
    #[inline(always)]
    pub fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), ScratchFull> {
        let Some(end) = self.pos.checked_add(bytes.len()) else {
            return Err(self.full(bytes.len()));
        };
        let Some(dst) = self.buf.get_mut(self.pos..end) else {
            return Err(self.full(bytes.len()));
        };
        dst.copy_from_slice(bytes);
        self.pos = end;
        Ok(())
    }

    /// Appends a fixed-size byte array `[u8; N]`.
    #[inline(always)]
    pub fn try_write_array<const N: usize>(&mut self, bytes: [u8; N]) -> Result<(), ScratchFull> {
        self.try_extend_from_slice(&bytes)
    }

    /// Appends UTF-8 bytes of `text`.
    #[inline(always)]
    pub fn try_write_str(&mut self, text: &str) -> Result<(), ScratchFull> {
        self.try_extend_from_slice(text.as_bytes())
    }

    /// Appends a big-endian `u16`.
    #[inline(always)]
    pub fn try_write_u16_be(&mut self, v: u16) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a little-endian `u16`.
    #[inline(always)]
    pub fn try_write_u16_le(&mut self, v: u16) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_le_bytes())
    }

    /// Appends a big-endian `i16`.
    #[inline(always)]
    pub fn try_write_i16_be(&mut self, v: i16) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a big-endian `u32`.
    #[inline(always)]
    pub fn try_write_u32_be(&mut self, v: u32) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a little-endian `u32`.
    #[inline(always)]
    pub fn try_write_u32_le(&mut self, v: u32) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_le_bytes())
    }

    /// Appends a big-endian `i32`.
    #[inline(always)]
    pub fn try_write_i32_be(&mut self, v: i32) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a big-endian `u64`.
    #[inline(always)]
    pub fn try_write_u64_be(&mut self, v: u64) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a little-endian `u64`.
    #[inline(always)]
    pub fn try_write_u64_le(&mut self, v: u64) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_le_bytes())
    }

    /// Appends a big-endian `i64`.
    #[inline(always)]
    pub fn try_write_i64_be(&mut self, v: i64) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a big-endian `f32`.
    #[inline(always)]
    pub fn try_write_f32_be(&mut self, v: f32) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends a big-endian `f64`.
    #[inline(always)]
    pub fn try_write_f64_be(&mut self, v: f64) -> Result<(), ScratchFull> {
        self.try_write_array(v.to_be_bytes())
    }

    /// Appends an unsigned LEB128 / protocol VarInt `u32` (1..=5 bytes) atomically.
    #[inline]
    pub fn try_write_varint_u32(&mut self, mut value: u32) -> Result<(), ScratchFull> {
        let mut tmp = [0u8; 5];
        let mut n = 0usize;
        loop {
            let mut byte = (value & 0x7F) as u8;
            value >>= 7;
            if value != 0 {
                byte |= 0x80;
            }
            tmp[n] = byte;
            n += 1;
            if value == 0 {
                break;
            }
        }
        self.try_extend_from_slice(&tmp[..n])
    }

    /// Appends an unsigned LEB128 / protocol VarInt `u64` (1..=10 bytes) atomically.
    #[inline]
    pub fn try_write_varint_u64(&mut self, mut value: u64) -> Result<(), ScratchFull> {
        let mut tmp = [0u8; 10];
        let mut n = 0usize;
        loop {
            let mut byte = (value & 0x7F) as u8;
            value >>= 7;
            if value != 0 {
                byte |= 0x80;
            }
            tmp[n] = byte;
            n += 1;
            if value == 0 {
                break;
            }
        }
        self.try_extend_from_slice(&tmp[..n])
    }

    /// Appends a `u16` big-endian length prefix followed by `bytes` (NBT string/key wire format)
    /// atomically (writes nothing if `bytes.len() > u16::MAX` or buffer space is insufficient).
    #[inline]
    pub fn try_write_len_prefixed_u16_be(&mut self, bytes: &[u8]) -> Result<(), ScratchFull> {
        let Ok(len) = u16::try_from(bytes.len()) else {
            return Err(self.full(bytes.len().saturating_add(2)));
        };
        let total = 2 + bytes.len();
        if total > self.remaining() {
            return Err(self.full(total));
        }
        self.try_write_u16_be(len)?;
        self.try_extend_from_slice(bytes)
    }

    /// Reserves `N` zeroed placeholder bytes for single-pass length-prefix back-patching via
    /// [`Self::patch`].
    #[inline]
    pub fn reserve_patch<const N: usize>(&mut self) -> Result<PatchSlot<N>, ScratchFull> {
        let offset = self.pos;
        self.try_write_array([0u8; N])?;
        Ok(PatchSlot { offset })
    }

    /// Back-patches a slot previously reserved with [`Self::reserve_patch`]. Returns `false` if
    /// the buffer was rewound past `slot`.
    #[inline]
    pub fn patch<const N: usize>(&mut self, slot: PatchSlot<N>, bytes: [u8; N]) -> bool {
        let Some(end) = slot.offset.checked_add(N) else {
            return false;
        };
        if end > self.pos {
            return false;
        }
        let Some(dst) = self.buf.get_mut(slot.offset..end) else {
            return false;
        };
        dst.copy_from_slice(&bytes);
        true
    }
}

impl core::fmt::Write for ScratchBuf<'_> {
    #[inline]
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.try_write_str(s).map_err(|_| core::fmt::Error)
    }
}

/// Fast 8-byte SWAR common-prefix length between `input[a..]` and `input[b..limit_end]`.
///
/// Used by LZ77 compressors (`bstd::zstd`, `bstd::lz4`, `bstd::snappy`) to measure match length
/// in 64-bit chunks using safe `split_first_chunk::<8>()`.
#[inline(always)]
#[must_use]
pub fn common_prefix_len(input: &[u8], a: usize, b: usize, limit_end: usize) -> usize {
    let end = limit_end.min(input.len());
    let Some(sa) = input.get(a..) else {
        return 0;
    };
    let Some(sb) = input.get(b..end) else {
        return 0;
    };
    let max_len = sa.len().min(sb.len());
    let (Some(mut pa), Some(mut pb)) = (sa.get(..max_len), sb.get(..max_len)) else {
        return 0;
    };
    let mut len: usize = 0;
    while let (Some((ca, ra)), Some((cb, rb))) =
        (pa.split_first_chunk::<8>(), pb.split_first_chunk::<8>())
    {
        let diff = u64::from_le_bytes(*ca) ^ u64::from_le_bytes(*cb);
        if diff != 0 {
            return len + (diff.trailing_zeros() >> 3).widen_to::<usize>();
        }
        pa = ra;
        pb = rb;
        len += 8;
    }
    for (&ba, &bb) in pa.iter().zip(pb.iter()) {
        if ba != bb {
            break;
        }
        len += 1;
    }
    len
}

#[cfg(test)]
mod tests {
    use crate::testing::heap;
    use crate::{Int, Vec};

    #[test]
    fn byte_cursor_wild_lits_and_matches_all_offsets() {
        let h = heap();
        let alloc = h.alloc();
        let mut out = Vec::try_with_capacity_in(1024, alloc).expect("cap");
        let lits = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

        {
            let mut cur = out.byte_cursor();
            assert!(cur.write_lits_wild(lits, 0, 20)); // >16, <=32 wild
            assert!(cur.write_lits_wild(lits, 20, 5)); // <=16 wild
            // Non-overlapping >=16 wild match (len <= 16 and len > 16)
            assert!(cur.copy_match_within_cap(20, 10));
            assert!(cur.copy_match_within_cap(20, 35));
            // Offset 8..15 inline path
            assert!(cur.copy_match_within_cap(8, 13));
            // RLE offset == 1
            assert!(cur.try_push(b'!').is_ok());
            assert!(cur.copy_match_within_cap(1, 24));
            // Overlapping repeat offset == 3
            assert!(cur.try_write_slice(b"abc").is_ok());
            assert!(cur.copy_match_within_cap(3, 19));
            cur.finish();
        }

        // Verify against reference scalar construction.
        let mut expected = Vec::new_in(alloc);
        expected.extend_from_slice(&lits[..25]);
        for &(off, len) in &[(20usize, 10usize), (20, 35), (8, 13)] {
            for _ in 0..len {
                let b = expected[expected.len() - off];
                expected.push(b);
            }
        }
        expected.push(b'!');
        for _ in 0..24 {
            expected.push(b'!');
        }
        expected.extend_from_slice(b"abc");
        for _ in 0..19 {
            let b = expected[expected.len() - 3];
            expected.push(b);
        }
        assert_eq!(out.as_slice(), expected.as_slice());
    }

    #[test]
    fn scratch_buf_zero_alloc_packet_encoding_patch_rewind_and_reuse() {
        use core::fmt::Write;
        use super::{ScratchBuf, ScratchFull, SliceWriter};

        // SliceWriter typed integer/slice writes.
        let mut typed = [0u8; 16];
        let mut sw2 = SliceWriter::new(&mut typed);
        assert!(sw2.write_u8(0xAA));
        assert!(sw2.write_u16_be(0x1234));
        assert!(sw2.write_u32_le(0x7856_3412));
        assert!(sw2.write_slice(b"OK"));
        assert_eq!(sw2.rem(), 7);
        assert_eq!(&typed[..9], &[0xAA, 0x12, 0x34, 0x12, 0x34, 0x56, 0x78, b'O', b'K']);

        let mut backing = [0u8; 64];
        let mut sb = ScratchBuf::new(&mut backing);

        // Single-pass length-prefixed NBT-style compound packet with zero heap allocations.
        let len_slot = sb.reserve_patch::<2>().expect("reserve patch");
        let payload_start = sb.len();
        sb.try_push_u8(0x0A).expect("compound tag");
        sb.try_write_len_prefixed_u16_be(b"text").expect("nbt key");
        sb.try_write_varint_u32(300).expect("varint 300"); // 0xAC, 0x02
        write!(&mut sb, "hi").expect("fmt::Write");
        let mark = sb.checkpoint();
        sb.try_write_u32_be(0xDEAD_BEEF).expect("speculative");
        sb.rewind(mark);
        sb.try_push_u8(0x00).expect("compound end");
        let payload_len = (sb.len() - payload_start) as u16;
        assert!(sb.patch(len_slot, payload_len.to_be_bytes()));

        let expected: &[u8] = &[
            0x00, 0x0C, // patched payload len = 12
            0x0A, // compound tag
            0x00, 0x04, b't', b'e', b'x', b't', // len-prefixed "text"
            0xAC, 0x02, // varint 300
            b'h', b'i', // fmt::Write
            0x00, // end tag
        ];
        assert_eq!(sb.as_slice(), expected);

        // O(1) reset reuses the exact same backing slice with zero allocations.
        sb.reset();
        assert!(sb.is_empty());
        assert_eq!(sb.remaining(), 64);
        sb.try_write_u64_be(0x0102_0304_0506_0708).expect("u64");
        assert_eq!(sb.len(), 8);

        // Overflow is refused cleanly without advancing the cursor.
        let before = sb.len();
        let err = sb.try_extend_from_slice(&[0u8; 60]).unwrap_err();
        assert_eq!(err, ScratchFull { written: before, capacity: 64, wanted: 60 });
        assert_eq!(sb.len(), before);
    }

    #[test]
    fn rev_bit_cursor_slice_writer_and_common_prefix_len() {
        use super::{RevBitCursor, SliceWriter, common_prefix_len};

        // 1. RevBitCursor across > 8 bytes + tail reload.
        // Byte stream: 12 bytes with sentinel bit at MSB of last byte (0x80).
        let stream: [u8; 12] = [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA, 0xBB, 0x80];
        let mut rbc = RevBitCursor::new(&stream).expect("valid stream");
        assert!(rbc.avail_bytes() == 4);
        // Top 7 bits of 0x80 are 0, then 0xBB, 0xAA, 0x99...
        assert_eq!(rbc.read_bits(7), Some(0));
        assert!(rbc.reload());
        assert_eq!(rbc.read_bits_branchless(8), 0xBB);
        assert_eq!(rbc.read_bits_branchless(8), 0xAA);
        assert_eq!(rbc.read_bits_branchless(8), 0x99);
        assert_eq!(rbc.read_bits_branchless(8), 0x88);
        let _ = rbc.reload();
        for expected in [0x77u32, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11] {
            assert_eq!(rbc.read_bits(8), Some(expected));
        }
        assert!(rbc.is_empty());

        // 2. SliceWriter batched u64_le_adv + clamping + into_rest.
        let mut buf = [0u8; 19];
        let mut sw = SliceWriter::new(&mut buf);
        assert!(sw.has_8());
        assert!(sw.write_u64_le_adv(u64::from_le_bytes(*b"abcdefgh"), 5));
        assert!(sw.write_u64_le_adv(u64::from_le_bytes(*b"12345678"), 6));
        let rest = sw.into_rest();
        assert_eq!(rest.len(), 8);
        rest.copy_from_slice(b"RESTTAIL");
        assert_eq!(&buf, b"abcde123456RESTTAIL");

        // `write_u64_le_adv` with `adv > 8` clamps safely to 8 and returns `false`; `< 8` rem
        // leaves the remaining bytes untouched and returns `false`.
        let mut clamp_buf = [0u8; 10];
        let mut csw = SliceWriter::new(&mut clamp_buf);
        assert!(!csw.write_u64_le_adv(u64::from_le_bytes(*b"ABCDEFGH"), 12));
        assert_eq!(csw.rem(), 2);
        assert!(!csw.has_8());
        assert!(!csw.write_u64_le_adv(u64::from_le_bytes(*b"XXXXXXXX"), 1));
        assert_eq!(csw.rem(), 2);
        let crest = csw.into_rest();
        crest.copy_from_slice(b"IJ");
        assert_eq!(&clamp_buf, b"ABCDEFGHIJ");

        // 3. common_prefix_len across 8-byte chunks + tail.
        let hay = b"0123456789abcdefXYZ___0123456789abcdefX!!";
        assert_eq!(common_prefix_len(hay, 0, 22, hay.len()), 17);
        assert_eq!(common_prefix_len(hay, 0, 22, 30), 8);

        // 4. ByteCursor::exec_seq_within_cap with >16B literals & >16B match.
        let h = heap();
        let alloc = h.alloc();
        let mut out = Vec::try_with_capacity_in(512, alloc).expect("cap");
        let lits = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyz__";
        {
            let mut cur = out.byte_cursor();
            assert!(cur.write_u64_le_adv(u64::from_le_bytes(*b"HEAD____"), 4));
            assert!(cur.exec_seq_within_cap(lits, 0, 24, 24, 24));
            assert!(cur.exec_seq_within_cap(lits, 24, 10, 20, 30));
            cur.finish();
        }
        assert_eq!(&out.as_slice()[..4], b"HEAD");
        assert_eq!(&out.as_slice()[4..28], &lits[..24]);
        assert_eq!(&out.as_slice()[28..52], &lits[..24]);
        assert_eq!(&out.as_slice()[52..62], &lits[24..34]);
        assert_eq!(out.len(), 92);
    }

    #[test]
    fn byte_cursor_leaf_batch_and_rev_bit_cursor_fast_reloads() {
        use super::{RevBitCursor, SeqOp};

        let h = heap();
        let alloc = h.alloc();
        let lits = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

        // 1. `try_exec_seq_leaf` covers <=16B & 17..=32B literals, >=16B & 8..15B offsets,
        //    and rejects out-of-contract inputs without mutating `len`.
        let mut out = Vec::try_with_capacity_in(512, alloc).expect("cap");
        let mut expected = Vec::new_in(alloc);
        {
            let mut cur = out.byte_cursor();
            assert!(cur.cap() >= 512);
            // 20B lits (>16, <=32) + 20B match (offset 20 >= 16, ml > 16)
            assert!(cur.try_exec_seq_leaf(lits, 0, 20, 20, 20));
            // 5B lits (<=16) + 40B match (offset 25 >= 16, ml > 32 wildcopy loop)
            assert!(cur.try_exec_seq_leaf(lits, 20, 5, 25, 40));
            // 18B lits + offset 10 (8..15 inline path), ml 13 (>8, <=16)
            assert!(cur.try_exec_seq_leaf(lits, 25, 18, 10, 13));
            // Rejections must leave `cur.len()` untouched:
            let saved_len = cur.len();
            assert!(!cur.try_exec_seq_leaf(lits, 43, 33, 16, 4)); // lit_len > 32
            assert!(!cur.try_exec_seq_leaf(lits, 43, 4, 4, 8)); // offset < 8
            assert!(!cur.try_exec_seq_leaf(lits, 43, 4, 10, 20)); // offset < 16 && ml > 16
            assert!(!cur.try_exec_seq_leaf(lits, 43, 4, 0, 4)); // offset == 0
            assert!(!cur.try_exec_seq_leaf(lits, 43, 4, saved_len + 100, 4)); // offset > after_lit
            assert!(!cur.try_exec_seq_leaf(lits, lits.len() - 10, 4, 16, 4)); // <32B lit slack
            assert_eq!(cur.len(), saved_len);
            cur.finish();
        }
        for &(lp, ll, off, ml) in &[(0usize, 20usize, 20usize, 20usize), (20, 5, 25, 40), (25, 18, 10, 13)]
        {
            expected.extend_from_slice(&lits[lp..lp + ll]);
            for _ in 0..ml {
                let b = expected[expected.len() - off];
                expected.push(b);
            }
        }
        assert_eq!(out.as_slice(), expected.as_slice());

        // 2. `exec_seq_batch` fast batch path + tail path.
        let mut batch_out = Vec::try_with_capacity_in(512, alloc).expect("cap");
        let seqs = [
            SeqOp { lit_len: 20, match_len: 20, offset: 20 },
            SeqOp { lit_len: 5, match_len: 40, offset: 25 },
            SeqOp { lit_len: 18, match_len: 13, offset: 10 },
        ];
        let mut lp = 0usize;
        {
            let mut cur = batch_out.byte_cursor();
            assert!(cur.exec_seq_batch(lits, &mut lp, &seqs));
            // Tail path (<32B literal slack remaining):
            let tail_start = lits.len() - 12;
            lp = tail_start;
            assert!(cur.exec_seq_batch(
                lits,
                &mut lp,
                &[SeqOp { lit_len: 12, match_len: 6, offset: 3 }],
            ));
            assert_eq!(lp, lits.len());
            cur.finish();
        }
        expected.extend_from_slice(&lits[lits.len() - 12..]);
        for _ in 0..6 {
            let b = expected[expected.len() - 3];
            expected.push(b);
        }
        assert_eq!(batch_out.as_slice(), expected.as_slice());

        // 3. `RevBitCursor::reload_if_slack8`, `bits_window`, and `reload_fast`.
        let stream: [u8; 20] = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
            0x0F, 0x10, 0x11, 0x12, 0x13, 0x80,
        ];
        let mut rbc = RevBitCursor::new(&stream).expect("valid");
        assert_eq!(rbc.avail_bytes(), 12);
        assert!(rbc.reload_if_slack8());
        // Sentinel `0x80` leaves 7 zero bits before 0x13, 0x12, 0x11, ...
        let w = rbc.bits_window();
        assert_eq!(w >> (64 - 7), 0);
        assert_eq!((w << 7) >> (64 - 8), 0x13);
        rbc.advance_fast(7 + 8 + 8 + 8 + 8); // 1 sentinel + 39 = 40 bits -> advances 5 bytes
        assert!(rbc.reload_if_slack8());
        assert_eq!(rbc.avail_bytes(), 7);
        assert!(!rbc.reload_if_slack8()); // avail == 7 (< 8)
        rbc.advance_fast(32); // advances 4 bytes via clamping `reload_fast` -> avail becomes 3
        rbc.reload_fast();
        assert_eq!(rbc.avail_bytes(), 3);
    }

    #[test]
    fn byte_cursor_exec_seq_leaf_checked_all_outcomes() {
        use super::SeqLeafResult;

        let h = heap();
        let alloc = h.alloc();
        let lits = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

        let mut out = Vec::try_with_capacity_in(512, alloc).expect("cap");
        let mut expected = Vec::new_in(alloc);
        {
            let mut cur = out.byte_cursor();
            let block_limit = 300;
            // 1. <=16B lits + <=16B match (u128 fast path)
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 0, 16, 16, 12, block_limit, 0, 1024, true),
                SeqLeafResult::Done
            );
            // 2. 17..=32B lits + >32B match (2x u128 + wildcopy loop)
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 16, 20, 20, 40, block_limit, 0, 1024, true),
                SeqLeafResult::Done
            );
            // 3. 8 <= offset < 16 with match_len <= 16 (u64 path)
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 36, 18, 10, 13, block_limit, 0, 1024, false),
                SeqLeafResult::Done
            );
            let saved = cur.len();

            // 4. Pending cases (valid sequence, needs out-of-line general handler)
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 33, 16, 4, block_limit, 0, 1024, true),
                SeqLeafResult::Pending
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, 4, 8, block_limit, 0, 1024, true),
                SeqLeafResult::Pending
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, 10, 20, block_limit, 0, 1024, true),
                SeqLeafResult::Pending
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, lits.len() - 10, 4, 16, 4, block_limit, 0, 1024, true),
                SeqLeafResult::Pending
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(b"", 0, 0, 16, 4, block_limit, 0, 1024, true),
                SeqLeafResult::Pending
            );

            // 5. Typed error classifications
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, lits.len() - 4, 5, 16, 4, block_limit, 0, 1024, true),
                SeqLeafResult::LitOverflow
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, 16, block_limit - saved, block_limit, 0, 1024, true),
                SeqLeafResult::OutOverflow
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, 0, 4, block_limit, 0, 1024, true),
                SeqLeafResult::BadOffset
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, saved + 5, 4, block_limit, 0, 1024, true),
                SeqLeafResult::BadOffset
            );
            // Window / frame_start clamp when full_window == false
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, 32, 4, block_limit, 0, 16, false),
                SeqLeafResult::BadOffset
            );
            assert_eq!(
                cur.exec_seq_leaf_checked(lits, 54, 4, 20, 4, block_limit, saved - 10, 1024, false),
                SeqLeafResult::BadOffset
            );
            assert_eq!(cur.len(), saved);
            cur.finish();
        }

        for &(lp, ll, off, ml) in &[(0usize, 16usize, 16usize, 12usize), (16, 20, 20, 40), (36, 18, 10, 13)]
        {
            expected.extend_from_slice(&lits[lp..lp + ll]);
            for _ in 0..ml {
                let b = expected[expected.len() - off];
                expected.push(b);
            }
        }
        assert_eq!(out.as_slice(), expected.as_slice());
    }

    #[test]
    fn seq_exec_ctx_all_outcomes_and_short_slices() {
        use super::RevBitCursor;

        let h = heap();
        let alloc = h.alloc();
        let lits = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

        let mut out = Vec::try_with_capacity_in(512, alloc).expect("cap");
        let mut expected = Vec::new_in(alloc);
        let block_limit = 350;
        let done_seqs: [(u32, u32, u32); 9] = [
            // 1. <=16B lits + <=16B match, offset >= 16
            (16, 16, 12),
            // 2. 17..=32B lits + 17..=32B match, offset >= 16
            (20, 20, 24),
            // 3. <=16B lits + >32B match (wildcopy loop), offset >= 32
            (5, 36, 49),
            // 4. 17..=32B lits + <=8B match, 8 <= offset < 16
            (18, 10, 7),
            // 5. <=16B lits + 9..=16B match, 8 <= offset < 16
            (4, 8, 16),
            // 6. 0B lit + 0B match with valid offset >= 32
            (0, 32, 0),
            // 7. 8 <= offset < 16 with match_len > 16 executed inline
            (4, 10, 20),
            // 8. Exact 32B lit + 32B match at offset 32
            (32, 32, 32),
            // 9. >32B lit (inline 2x16B wildcopy loop) + match at offset 24
            (41, 24, 15),
        ];

        {
            let mut cur = out.byte_cursor();
            let mut ctx = cur.seq_exec_ctx::<false>(lits, 0, block_limit, 0, 1024);
            assert!(ctx.is_empty());
            assert_eq!(ctx.lit_pos(), 0);

            for &(ll, off, ml) in &done_seqs {
                assert!(ctx.exec_leaf_fast(ll, off, ml));
            }
            let saved_len = ctx.len();
            let saved_lit = ctx.lit_pos();
            assert!(!ctx.is_empty());
            assert_eq!(saved_lit, 140);

            // Rejections must return `false` and leave `len` and `lit_pos` untouched.
            assert!(!ctx.exec_leaf_fast(33, 16, 4)); // lit_len > 32 exceeding remaining lit_slack (15)
            assert!(!ctx.exec_leaf_fast(4, 0, 4)); // offset == 0
            assert!(!ctx.exec_leaf_fast(4, (saved_len + 5).truncate_to::<u32>(), 4)); // offset > after_lit
            assert!(!ctx.exec_leaf_fast(4, 16, (block_limit - saved_len).truncate_to::<u32>())); // > block_limit
            assert!(!ctx.exec_leaf_fast(4, 16, u32::MAX)); // huge match_len
            assert_eq!(ctx.len(), saved_len);
            assert_eq!(ctx.lit_pos(), saved_lit);
            ctx.commit();
            assert_eq!(cur.len(), saved_len);

            // WINDOW_FULL == false with non-zero `frame_start` rejects offsets reaching before `frame_start`.
            {
                let mut fctx = cur.seq_exec_ctx::<false>(lits, 0, block_limit, saved_len - 10, 1024);
                assert!(!fctx.exec_leaf_fast(4, 15, 4)); // 15 > 10 + 4
                assert!(fctx.exec_leaf_fast(4, 14, 4)); // 14 == 10 + 4
                fctx.commit();
            }
            let after_frame = cur.len();
            assert_eq!(after_frame, saved_len + 8);

            // WINDOW_FULL == true verifies `len - frame_start >= max_window` once up front.
            {
                // Misused WINDOW_FULL == true (`after_frame < 10_000`) must always bail safely.
                let mut bad_full = cur.seq_exec_ctx::<true>(lits, 0, block_limit, 0, 10_000);
                assert!(!bad_full.exec_leaf_fast(0, 8, 0));
                assert!(!bad_full.exec_leaf_fast(4, 16, 4));
                bad_full.commit();
            }
            assert_eq!(cur.len(), after_frame);
            {
                // Valid WINDOW_FULL == true (`max_window == 24 <= after_frame`).
                let mut full_ctx = cur.seq_exec_ctx::<true>(lits, 0, block_limit, 0, 24);
                assert!(!full_ctx.exec_leaf_fast(4, 25, 4)); // offset > max_window
                assert!(!full_ctx.exec_leaf_fast(4, 0, 4)); // offset == 0
                assert!(full_ctx.exec_leaf_fast(4, 24, 6)); // offset == max_window
                full_ctx.finish();
            }
            let after_full = cur.len();
            assert_eq!(after_full, after_frame + 10);

            // Empty and short (< 32B) literal slices must never enter the wildcopy fast path.
            {
                let mut empty_ctx = cur.seq_exec_ctx::<false>(b"", 0, block_limit, 0, 1024);
                assert!(!empty_ctx.exec_leaf_fast(0, 16, 4));
                assert!(!empty_ctx.exec_leaf_fast(0, 16, 0));
                assert!(!empty_ctx.exec_leaf_fast(1, 16, 4));
                empty_ctx.finish();
            }
            {
                let short_lits = b"hello_world";
                let mut short_ctx = cur.seq_exec_ctx::<false>(short_lits, 0, block_limit, 0, 1024);
                assert!(!short_ctx.exec_leaf_fast(5, 16, 4));
                short_ctx.finish();
            }
            // Exact 32-byte literal slice: `lit_pos == 1` bails, `lit_pos == 0` succeeds once then bails.
            let lits32 = b"0123456789abcdef0123456789abcdef";
            {
                let mut exact32_bail = cur.seq_exec_ctx::<false>(lits32, 1, block_limit, 0, 1024);
                assert!(!exact32_bail.exec_leaf_fast(4, 16, 4));
                exact32_bail.finish();

                let mut exact32_ok = cur.seq_exec_ctx::<false>(lits32, 0, block_limit, 0, 1024);
                assert!(exact32_ok.exec_leaf_fast(4, 16, 4));
                assert_eq!(exact32_ok.lit_pos(), 4);
                assert!(!exact32_ok.exec_leaf_fast(4, 16, 4)); // now lit_pos == 4 >= lit_limit (1)
                exact32_ok.finish();
            }
            assert_eq!(cur.len(), after_full + 8);
            cur.finish();
        }

        let mut lp = 0usize;
        for &(ll, off, ml) in &done_seqs {
            let llu = ll.widen_to::<usize>();
            let offu = off.widen_to::<usize>();
            let mlu = ml.widen_to::<usize>();
            expected.extend_from_slice(&lits[lp..lp + llu]);
            lp += llu;
            for _ in 0..mlu {
                let b = expected[expected.len() - offu];
                expected.push(b);
            }
        }
        // Frame-start test seq: lits[0..4], off 14, ml 4
        expected.extend_from_slice(&lits[..4]);
        for _ in 0..4 {
            let b = expected[expected.len() - 14];
            expected.push(b);
        }
        // Full-window test seq: lits[0..4], off 24, ml 6
        expected.extend_from_slice(&lits[..4]);
        for _ in 0..6 {
            let b = expected[expected.len() - 24];
            expected.push(b);
        }
        // Exact32 test seq: b"0123", off 16, ml 4
        expected.extend_from_slice(b"0123");
        for _ in 0..4 {
            let b = expected[expected.len() - 16];
            expected.push(b);
        }
        assert_eq!(out.as_slice(), expected.as_slice());

        // Short output capacity (< 48B) and zero capacity must never enter the wildcopy fast path.
        let mut tiny = Vec::try_with_capacity_in(16, alloc).expect("cap");
        {
            let mut cur = tiny.byte_cursor();
            assert!(cur.cap() < 48);
            assert!(cur.try_push(b'x').is_ok());
            let mut ctx = cur.seq_exec_ctx::<false>(lits, 0, 16, 0, 1024);
            assert!(!ctx.exec_leaf_fast(4, 16, 4));
            assert!(!ctx.exec_leaf_fast(0, 8, 0));
            assert!(!ctx.exec_leaf_fast(4, 4, 4));
            assert_eq!(ctx.len(), 1);
            assert_eq!(ctx.lit_pos(), 0);
            ctx.finish();
            cur.finish();
        }
        assert_eq!(tiny.as_slice(), b"x");

        let mut zero_cap = Vec::new_in(alloc);
        {
            let mut cur = zero_cap.byte_cursor();
            let mut ctx = cur.seq_exec_ctx::<false>(lits, 0, 0, 0, 1024);
            assert!(!ctx.exec_leaf_fast(0, 8, 0));
            assert!(!ctx.exec_leaf_fast(0, 1, 0));
            assert_eq!(ctx.len(), 0);
            assert_eq!(ctx.lit_pos(), 0);
            ctx.finish();
            cur.finish();
        }
        assert!(zero_cap.is_empty());

        // RevBitSlack8 round-trip with commit_to and exact tail handoff.
        let stream: [u8; 20] = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
            0x0F, 0x10, 0x11, 0x12, 0x13, 0x80,
        ];
        let mut rbc = RevBitCursor::new(&stream).expect("valid");
        assert!(rbc.has_slack8());
        assert!(!rbc.has_slack16()); // avail == 12
        let mut bf = rbc.open_slack8();
        assert_eq!(bf.avail_bytes(), 12);
        let w = bf.reload_window_slack8().expect("slack8");
        assert_eq!(w >> (64 - 7), 0);
        assert_eq!((w << 7) >> (64 - 8), 0x13);
        bf.advance(7 + 32); // consume 7 zero bits + 0x13, 0x12, 0x11, 0x10
        let w2 = bf.reload_window_slack8().expect("slack8_2");
        assert_eq!(bf.avail_bytes(), 7);
        assert_eq!(w2 >> (64 - 8), 0x0F);
        bf.advance(8);
        assert!(bf.reload_window_slack8().is_none()); // avail == 7 (< 8)
        bf.commit_to(&mut rbc);
        assert_eq!(rbc.avail_bytes(), 7);
        assert_eq!(rbc.read_bits(8), Some(0x0E));

        // Exact `avail == 8` boundary (16-byte stream): `ptr == limit` reloads once cleanly.
        let exact16: [u8; 16] = [
            0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xA0, 0xB0, 0xC0, 0xD0, 0xE0,
            0xF0, 0x80,
        ];
        let mut rbc16 = RevBitCursor::new(&exact16).expect("valid16");
        assert!(rbc16.has_slack8());
        let mut bf16 = rbc16.open_slack8();
        assert_eq!(bf16.avail_bytes(), 8);
        let w16 = bf16.reload_window_slack8().expect("exact8");
        assert_eq!(w16 >> (64 - 7), 0);
        assert_eq!((w16 << 7) >> (64 - 8), 0xF0);
        bf16.advance(7 + 8);
        // `ptr` is still at `start + 8` until next reload steps it by 2 bytes to `start + 6`.
        let w16_2 = bf16.reload_window_slack8().expect("exact8_step");
        assert_eq!(bf16.avail_bytes(), 6);
        assert_eq!(w16_2 >> (64 - 8), 0xE0);
        bf16.advance(8);
        assert!(bf16.reload_window_slack8().is_none());
        bf16.commit_to(&mut rbc16);
        assert_eq!(rbc16.avail_bytes(), 6);
        assert_eq!(rbc16.read_bits(8), Some(0xD0));

        // Opening `RevBitSlack8` without 8-byte slack (`< 8` bytes and `avail < 8`) safely no-ops.
        let tiny3: [u8; 3] = [0xAB, 0xCD, 0x80];
        let mut rbc3 = RevBitCursor::new(&tiny3).expect("valid3");
        assert!(!rbc3.has_slack8());
        let mut bf3 = rbc3.open_slack8();
        assert_eq!(bf3.avail_bytes(), 0);
        assert!(bf3.reload_window_slack8().is_none());
        assert!(bf3.reload_window_slack16().is_none());
        bf3.commit_to(&mut rbc3);
        assert_eq!(rbc3.read_bits(7), Some(0));
        assert_eq!(rbc3.read_bits(8), Some(0xCD));
        assert_eq!(rbc3.read_bits(8), Some(0xAB));
        assert!(rbc3.is_empty());

        // Exact `avail == 16` boundary (24-byte stream) for `reload_window_slack16`.
        let exact24: [u8; 24] = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
            0x0F, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x80,
        ];
        let mut rbc24 = RevBitCursor::new(&exact24).expect("valid24");
        assert!(rbc24.has_slack16());
        let mut bf24 = rbc24.open_slack8();
        assert_eq!(bf24.avail_bytes(), 16);
        let w24 = bf24.reload_window_slack16().expect("exact16");
        assert_eq!(w24 >> (64 - 7), 0);
        assert_eq!((w24 << 7) >> (64 - 8), 0x17);
        bf24.advance(7 + 8);
        let w24_2 = bf24.reload_window_slack16().expect("exact16_step");
        assert_eq!(bf24.avail_bytes(), 14);
        assert_eq!(w24_2 >> (64 - 8), 0x16);
        bf24.advance(8);
        assert!(bf24.reload_window_slack16().is_none());
        bf24.commit_to(&mut rbc24);
        assert_eq!(rbc24.avail_bytes(), 14);
        assert_eq!(rbc24.read_bits(8), Some(0x15));
    }

    #[test]
    fn seq_exec_ctx_exhaustive_offsets_lits_matches_and_windows() {
        let h = heap();
        let alloc = h.alloc();
        // Distinct bytes (> 150B) so any misalignment, period error, or literal slack bug is caught.
        let lits = b"AbCdEfGhIjKlMnOpQrStUvWxYz0123456789!@#$%^&*()-_=+[]{}|;:',.<>/?~`abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!@#$%^&*()-_=+[]{}|;:',.<>/?~`";
        let lit_slack = lits.len() - 31 - 7;
        let lit_lens: [u32; 13] = [
            0,
            1,
            15,
            16,
            17,
            31,
            32,
            33,
            48,
            64,
            65,
            lit_slack.truncate_to::<u32>(),
            (lit_slack + 1).truncate_to::<u32>(),
        ];
        let match_lens: [u32; 11] = [0, 3, 4, 15, 16, 17, 31, 32, 33, 48, 100];

        // Seed history with 64 distinct bytes so all offsets 1..=40 are valid in both modes.
        let seed = &lits[..64];

        for offset in 1u32..=40 {
            for &lit_len in &lit_lens {
                for &match_len in &match_lens {
                    let ll_u = lit_len.widen_to::<usize>();
                    let off_u = offset.widen_to::<usize>();
                    let ml_u = match_len.widen_to::<usize>();

                    // 1. WINDOW_FULL == false (growing window)
                    let exact_out = seed.len() + ll_u + ml_u;
                    let cap = exact_out + 48; // exact minimum 48B slack boundary
                    let mut out_grow = Vec::try_with_capacity_in(cap, alloc).expect("cap");
                    out_grow.extend_from_slice(seed);
                    let (grow_ok, grow_len, grow_lit) = {
                        let mut cur = out_grow.byte_cursor();
                        let mut ctx = cur.seq_exec_ctx::<false>(lits, 7, exact_out, 0, 4096);
                        let ok = ctx.exec_leaf_fast(lit_len, offset, match_len);
                        let len = ctx.len();
                        let lp = ctx.lit_pos();
                        ctx.commit();
                        cur.finish();
                        (ok, len, lp)
                    };

                    // 2. WINDOW_FULL == true (full window of 40 bytes <= seed.len() == 64)
                    let mut out_full = Vec::try_with_capacity_in(cap, alloc).expect("cap");
                    out_full.extend_from_slice(seed);
                    let (full_ok, full_len, full_lit) = {
                        let mut cur = out_full.byte_cursor();
                        let mut ctx = cur.seq_exec_ctx::<true>(lits, 7, exact_out, 0, 40);
                        let ok = ctx.exec_leaf_fast(lit_len, offset, match_len);
                        let len = ctx.len();
                        let lp = ctx.lit_pos();
                        ctx.commit();
                        cur.finish();
                        (ok, len, lp)
                    };

                    if lit_len > 32 && ll_u > lit_slack {
                        assert!(
                            !grow_ok,
                            "grow should bail for off={offset}, ll={lit_len}, ml={match_len}"
                        );
                        assert!(
                            !full_ok,
                            "full should bail for off={offset}, ll={lit_len}, ml={match_len}"
                        );
                        assert_eq!(grow_len, seed.len());
                        assert_eq!(full_len, seed.len());
                        assert_eq!(grow_lit, 7);
                        assert_eq!(full_lit, 7);
                        assert_eq!(out_grow.as_slice(), seed);
                        assert_eq!(out_full.as_slice(), seed);
                        continue;
                    }

                    assert!(grow_ok, "grow failed for off={offset}, ll={lit_len}, ml={match_len}");
                    assert!(full_ok, "full failed for off={offset}, ll={lit_len}, ml={match_len}");
                    assert_eq!(grow_len, exact_out);
                    assert_eq!(full_len, exact_out);
                    assert_eq!(grow_lit, 7 + ll_u);
                    assert_eq!(full_lit, 7 + ll_u);

                    let mut expected = Vec::new_in(alloc);
                    expected.extend_from_slice(seed);
                    expected.extend_from_slice(&lits[7..7 + ll_u]);
                    for _ in 0..ml_u {
                        let b = expected[expected.len() - off_u];
                        expected.push(b);
                    }
                    assert_eq!(
                        out_grow.as_slice(),
                        expected.as_slice(),
                        "grow mismatch for off={offset}, ll={lit_len}, ml={match_len}"
                    );
                    assert_eq!(
                        out_full.as_slice(),
                        expected.as_slice(),
                        "full mismatch for off={offset}, ll={lit_len}, ml={match_len}"
                    );
                }
            }
        }

        // Also test cold start (`after_lit == offset`) for all offsets 1..=40 (including 1..=7
        // overlapping short offsets and `lit_len > 32`) inline at the exact 48B slack boundary.
        for offset in 1u32..=40 {
            let off_u = offset.widen_to::<usize>();
            for &match_len in &match_lens {
                let ml_u = match_len.widen_to::<usize>();
                let exact_out = off_u + ml_u;
                let mut out_cold = Vec::try_with_capacity_in(exact_out + 48, alloc).expect("cap");
                let (cold_ok, cold_len, cold_lit) = {
                    let mut cur = out_cold.byte_cursor();
                    let mut ctx = cur.seq_exec_ctx::<false>(lits, 0, exact_out, 0, 4096);
                    let ok = ctx.exec_leaf_fast(offset, offset, match_len);
                    let len = ctx.len();
                    let lp = ctx.lit_pos();
                    ctx.commit();
                    cur.finish();
                    (ok, len, lp)
                };
                assert!(cold_ok, "cold failed for off={offset}, ml={match_len}");
                assert_eq!(cold_len, exact_out);
                assert_eq!(cold_lit, off_u);
                let mut expected = Vec::new_in(alloc);
                expected.extend_from_slice(&lits[..off_u]);
                for _ in 0..ml_u {
                    let b = expected[expected.len() - off_u];
                    expected.push(b);
                }
                assert_eq!(
                    out_cold.as_slice(),
                    expected.as_slice(),
                    "cold mismatch for off={offset}, ml={match_len}"
                );
            }
        }
    }

    #[test]
    fn seq_exec_ctx_all_offsets_1_to_36_dense_oracle() {
        let h = heap();
        let alloc = h.alloc();

        let mut seed = [0u8; 64];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = i.wrapping_mul(37).wrapping_add(13).truncate_to::<u8>();
        }
        let mut lits = [0u8; 128];
        for (i, b) in lits.iter_mut().enumerate() {
            *b = i.wrapping_mul(53).wrapping_add(7).truncate_to::<u8>();
        }

        let lit_lens: [u32; 5] = [0, 1, 7, 32, 40];
        let mut out = Vec::try_with_capacity_in(256, alloc).expect("cap");
        let mut expected = Vec::try_with_capacity_in(256, alloc).expect("cap");

        for offset in 1u32..=36 {
            let off_u = offset.widen_to::<usize>();
            for &lit_len in &lit_lens {
                let ll_u = lit_len.widen_to::<usize>();
                for match_len in 3u32..=80 {
                    let ml_u = match_len.widen_to::<usize>();
                    let exact_out = seed.len() + ll_u + ml_u;

                    out.clear();
                    out.extend_from_slice(&seed);
                    let (ok, len, lp) = {
                        let mut cur = out.byte_cursor();
                        let mut ctx = cur.seq_exec_ctx::<false>(&lits, 0, exact_out, 0, 4096);
                        let ok = ctx.exec_leaf_fast(lit_len, offset, match_len);
                        let len = ctx.len();
                        let lp = ctx.lit_pos();
                        ctx.commit();
                        cur.finish();
                        (ok, len, lp)
                    };
                    assert!(ok, "failed for off={offset}, ll={lit_len}, ml={match_len}");
                    assert_eq!(len, exact_out);
                    assert_eq!(lp, ll_u);

                    expected.clear();
                    expected.extend_from_slice(&seed);
                    expected.extend_from_slice(&lits[..ll_u]);
                    for _ in 0..ml_u {
                        let b = expected[expected.len() - off_u];
                        expected.push(b);
                    }
                    assert_eq!(
                        out.as_slice(),
                        expected.as_slice(),
                        "mismatch for off={offset}, ll={lit_len}, ml={match_len}"
                    );
                }
            }
        }

        // Exact +48B capacity slack boundary for all short offsets 1..=7 across match lengths 0..=80
        // in both WINDOW_FULL = false and WINDOW_FULL = true, plus offset == 0 rejection.
        for offset in 1u32..=7 {
            let off_u = offset.widen_to::<usize>();
            for match_len in 0u32..=80 {
                let ml_u = match_len.widen_to::<usize>();
                let exact_out = seed.len() + 7 + ml_u;
                let cap = exact_out + 48;

                let mut out_grow = Vec::try_with_capacity_in(cap, alloc).expect("cap");
                out_grow.extend_from_slice(&seed);
                {
                    let mut cur = out_grow.byte_cursor();
                    let mut ctx = cur.seq_exec_ctx::<false>(&lits, 0, exact_out, 0, 4096);
                    assert!(!ctx.exec_leaf_fast(7, 0, match_len));
                    assert!(ctx.exec_leaf_fast(7, offset, match_len));
                    assert_eq!(ctx.len(), exact_out);
                    assert_eq!(ctx.lit_pos(), 7);
                    ctx.commit();
                    cur.finish();
                }

                let mut out_full = Vec::try_with_capacity_in(cap, alloc).expect("cap");
                out_full.extend_from_slice(&seed);
                {
                    let mut cur = out_full.byte_cursor();
                    let mut ctx = cur.seq_exec_ctx::<true>(&lits, 0, exact_out, 0, 32);
                    assert!(!ctx.exec_leaf_fast(7, 0, match_len));
                    assert!(ctx.exec_leaf_fast(7, offset, match_len));
                    assert_eq!(ctx.len(), exact_out);
                    assert_eq!(ctx.lit_pos(), 7);
                    ctx.commit();
                    cur.finish();
                }

                expected.clear();
                expected.extend_from_slice(&seed);
                expected.extend_from_slice(&lits[..7]);
                for _ in 0..ml_u {
                    let b = expected[expected.len() - off_u];
                    expected.push(b);
                }
                assert_eq!(
                    out_grow.as_slice(),
                    expected.as_slice(),
                    "exact-slack grow mismatch for off={offset}, ml={match_len}"
                );
                assert_eq!(
                    out_full.as_slice(),
                    expected.as_slice(),
                    "exact-slack full mismatch for off={offset}, ml={match_len}"
                );
            }
        }
    }
}
