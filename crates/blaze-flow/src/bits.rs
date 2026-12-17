//! Rows of bits in one flat array (or compact sparse word slab above the dense cap): the one set
//! structure of every dataflow here.
#![blaze::sans_io]

use core::alloc::Allocator;

use crate::ScratchVec;
use crate::flow::{Block, Flow};

/// Maximum dense table size in `u64` words before [`BlockBits`] switches to sparse row storage
/// (`524_288 * 8 B = 4 MiB` per table).
pub(crate) const DENSE_WORD_LIMIT: usize = 524_288;

/// Number of u64 words for a row, without rounding the bit count past usize::MAX.
#[inline]
#[blaze::pure]
pub(crate) const fn words_for(bits: usize) -> usize {
    bits / 64 + if bits % 64 != 0 { 1 } else { 0 }
}

/// Slice descriptor into a sparse [`BlockBits`] slab. The slab spans all rows,
/// so even a table with 32-bit row and column counts can need wider offsets.
#[derive(Clone, Copy, Default)]
struct RowSpan {
    start: usize,
    len: usize,
    cap: usize,
}

#[inline]
fn word_mask(cols: usize, words: usize, w: usize) -> u64 {
    if w + 1 < words {
        u64::MAX
    } else {
        let rem = cols % 64;
        if rem == 0 {
            if cols == 0 { 0 } else { u64::MAX }
        } else {
            (1u64 << rem) - 1
        }
    }
}

/// Block-grained rows of bits (`flow.blocks.len()` rows of `cols` bits each, `words_for(cols)`
/// words a row).
///
/// Row count is derived exclusively from [`Flow::blocks`] (or zero via [`Self::empty_in`]), and
/// every row operation is indexed by typed [`Block`], making dense statement-grained (`stmts × N`)
/// bit matrices unrepresentable in production dataflows.
///
/// When `rows * words <= DENSE_WORD_LIMIT` (`4 MiB`), rows live in one flat row-major `Vec<u64>`.
/// Above that threshold, rows automatically switch to a compact sorted-word sparse slab
/// (`O(rows + active_words)` memory) so large generated functions never overflow `BODY_SCRATCH`.
/// When `inverted` is true (`new_ones_in`), stored sparse bits represent cleared (`0`) bits, so an
/// all-ones transfer matrix starts with zero slab entries.
/// Out-of-range blocks and columns read as absent. Mutations with an invalid
/// block or incompatible row width leave their destination unchanged.
pub struct BlockBits<A: Allocator> {
    rows: usize,
    cols: usize,
    words: usize,
    sparse: bool,
    inverted: bool,
    data: ScratchVec<u64, A>,
    spans: ScratchVec<RowSpan, A>,
    sparse_idx: ScratchVec<usize, A>,
    sparse_val: ScratchVec<u64, A>,
}

impl<A: Allocator + Copy> BlockBits<A> {
    #[inline]
    pub fn new_in<F: Allocator>(flow: &Flow<F>, cols: usize, alloc: A) -> BlockBits<A> {
        Self::new_with_mode(flow.blocks.len(), cols, false, false, alloc)
    }

    /// Block-grained bitset initialized to all ones across `0..cols` on every row.
    #[inline]
    pub(crate) fn new_ones_in<F: Allocator>(flow: &Flow<F>, cols: usize, alloc: A) -> BlockBits<A> {
        Self::new_with_mode(flow.blocks.len(), cols, true, false, alloc)
    }

    #[cfg(test)]
    pub(crate) fn new_sparse_in<F: Allocator>(flow: &Flow<F>, cols: usize, alloc: A) -> BlockBits<A> {
        Self::new_with_mode(flow.blocks.len(), cols, false, true, alloc)
    }

    #[cfg(test)]
    pub(crate) fn new_sparse_ones_in<F: Allocator>(flow: &Flow<F>, cols: usize, alloc: A) -> BlockBits<A> {
        Self::new_with_mode(flow.blocks.len(), cols, true, true, alloc)
    }

    fn new_with_mode(rows: usize, cols: usize, ones: bool, force_sparse: bool, alloc: A) -> BlockBits<A> {
        let words = words_for(cols);
        let sparse = if rows == 0 || words == 0 {
            false
        } else if force_sparse {
            true
        } else {
            rows.checked_mul(words).map_or(true, |tw| tw > DENSE_WORD_LIMIT)
        };
        if sparse {
            let mut spans = ScratchVec::with_capacity_in(rows, alloc);
            spans.resize(rows, RowSpan::default());
            BlockBits {
                rows,
                cols,
                words,
                sparse: true,
                inverted: ones,
                data: ScratchVec::new_in(alloc),
                spans,
                sparse_idx: ScratchVec::new_in(alloc),
                sparse_val: ScratchVec::new_in(alloc),
            }
        } else {
            let total = rows * words;
            let mut data = ScratchVec::with_capacity_in(total, alloc);
            if ones && words > 0 {
                data.resize(total, u64::MAX);
                let tail = word_mask(cols, words, words - 1);
                if tail != u64::MAX {
                    for r in 0..rows {
                        data[r * words + (words - 1)] = tail;
                    }
                }
            } else {
                data.resize(total, 0);
            }
            BlockBits {
                rows,
                cols,
                words,
                sparse: false,
                inverted: false,
                data,
                spans: ScratchVec::new_in(alloc),
                sparse_idx: ScratchVec::new_in(alloc),
                sparse_val: ScratchVec::new_in(alloc),
            }
        }
    }

    #[inline]
    pub fn empty_in(alloc: A) -> BlockBits<A> {
        BlockBits {
            rows: 0,
            cols: 0,
            words: 0,
            sparse: false,
            inverted: false,
            data: ScratchVec::new_in(alloc),
            spans: ScratchVec::new_in(alloc),
            sparse_idx: ScratchVec::new_in(alloc),
            sparse_val: ScratchVec::new_in(alloc),
        }
    }
}

impl<A: Allocator> BlockBits<A> {
    #[inline]
    pub fn words(&self) -> usize {
        self.words
    }

    #[inline]
    pub(crate) fn is_sparse(&self) -> bool {
        self.sparse
    }

    #[inline]
    fn mask(&self, w: usize) -> u64 {
        word_mask(self.cols, self.words, w)
    }

    #[inline]
    fn dense_row_slice(&self, b: Block) -> &[u64] {
        let r = b.index();
        &self.data[r * self.words..(r + 1) * self.words]
    }

    #[inline]
    fn dense_row_slice_mut(&mut self, b: Block) -> &mut [u64] {
        let r = b.index();
        &mut self.data[r * self.words..(r + 1) * self.words]
    }

    /// Borrowed dense row slice; caller must ensure `!self.is_sparse()`.
    #[inline]
    pub(crate) fn dense_row(&self, b: Block) -> &[u64] {
        debug_assert!(!self.sparse);
        self.dense_row_slice(b)
    }

    /// Borrowed sparse `(word_indices, stored_words)` slices; caller must ensure `self.is_sparse()`.
    #[inline]
    pub(crate) fn sparse_row(&self, b: Block) -> (&[usize], &[u64]) {
        debug_assert!(self.sparse);
        let span = self.spans[b.index()];
        let s = span.start;
        let e = s + span.len;
        (&self.sparse_idx[s..e], &self.sparse_val[s..e])
    }

    #[inline]
    fn sparse_word(&self, r: usize, w: usize) -> u64 {
        let span = self.spans[r];
        let s = span.start;
        let e = s + span.len;
        match self.sparse_idx[s..e].binary_search(&w) {
            Ok(pos) => self.sparse_val[s + pos],
            Err(_) => 0,
        }
    }

    #[inline]
    fn logical_word(&self, b: Block, w: usize) -> u64 {
        if !self.sparse {
            self.data[b.index() * self.words + w]
        } else {
            let stored = self.sparse_word(b.index(), w);
            if self.inverted { (!stored) & self.mask(w) } else { stored }
        }
    }

    /// Allocates or reuses a contiguous slice of at least `new_len` entries in the sparse slab for
    /// row `r`, updating `self.spans[r]` and returning the starting offset.
    fn alloc_sparse_slot(&mut self, r: usize, new_len: usize) -> usize {
        let span = self.spans[r];
        if new_len == 0 {
            self.spans[r].len = 0;
            return span.start;
        }
        if new_len <= span.cap {
            self.spans[r].len = new_len;
            return span.start;
        }
        let end = span.start + span.cap;
        if span.cap > 0 && end == self.sparse_idx.len() {
            let new_total = span.start + new_len;
            self.sparse_idx.resize(new_total, 0);
            self.sparse_val.resize(new_total, 0);
            self.spans[r].len = new_len;
            self.spans[r].cap = new_len;
            return span.start;
        }
        // A sorted row has at most ceil(cols / 64) words. Even rounding up to
        // a power of two fits usize, as does adding a Vec<u64> slab length.
        let new_cap = if span.cap == 0 { new_len } else { new_len.next_power_of_two() };
        let start = self.sparse_idx.len();
        self.sparse_idx.resize(start + new_cap, 0);
        self.sparse_val.resize(start + new_cap, 0);
        self.spans[r] = RowSpan {
            start,
            len: new_len,
            cap: new_cap,
        };
        start
    }

    fn set_stored_bit(&mut self, r: usize, c: usize) -> bool {
        let w = c / 64;
        let bit = 1u64 << (c % 64);
        let span = self.spans[r];
        let old_start = span.start;
        let old_len = span.len;
        match self.sparse_idx[old_start..old_start + old_len].binary_search(&w) {
            Ok(pos) => {
                let slot = &mut self.sparse_val[old_start + pos];
                let was = *slot;
                *slot |= bit;
                *slot != was
            }
            Err(pos) => {
                let new_start = self.alloc_sparse_slot(r, old_len + 1);
                if new_start == old_start {
                    self.sparse_idx
                        .copy_within(old_start + pos..old_start + old_len, old_start + pos + 1);
                    self.sparse_val
                        .copy_within(old_start + pos..old_start + old_len, old_start + pos + 1);
                    self.sparse_idx[old_start + pos] = w;
                    self.sparse_val[old_start + pos] = bit;
                } else {
                    self.sparse_idx.copy_within(old_start..old_start + pos, new_start);
                    self.sparse_val.copy_within(old_start..old_start + pos, new_start);
                    self.sparse_idx[new_start + pos] = w;
                    self.sparse_val[new_start + pos] = bit;
                    self.sparse_idx
                        .copy_within(old_start + pos..old_start + old_len, new_start + pos + 1);
                    self.sparse_val
                        .copy_within(old_start + pos..old_start + old_len, new_start + pos + 1);
                }
                true
            }
        }
    }

    fn clear_stored_bit(&mut self, r: usize, c: usize) -> bool {
        let w = c / 64;
        let bit = 1u64 << (c % 64);
        let span = self.spans[r];
        let start = span.start;
        let len = span.len;
        let Ok(pos) = self.sparse_idx[start..start + len].binary_search(&w) else {
            return false;
        };
        let slot = &mut self.sparse_val[start + pos];
        if (*slot & bit) == 0 {
            return false;
        }
        *slot &= !bit;
        if *slot == 0 {
            self.sparse_idx.copy_within(start + pos + 1..start + len, start + pos);
            self.sparse_val.copy_within(start + pos + 1..start + len, start + pos);
            self.spans[r].len = len - 1;
        }
        true
    }

    /// Merges sorted non-zero `(src_idx, src_val)` into stored row `r` by bitwise OR.
    /// Returns whether any stored bit flipped `0 -> 1`.
    fn union_stored_slice(&mut self, r: usize, src_idx: &[usize], src_val: &[u64]) -> bool {
        if src_idx.is_empty() {
            return false;
        }
        let span = self.spans[r];
        let old_start = span.start;
        let old_len = span.len;
        // Pass 1: detect growth and compute merged length without allocating.
        let (mut i, mut j, mut new_len, mut grew) = (0usize, 0usize, 0usize, false);
        while i < old_len && j < src_idx.len() {
            let di = self.sparse_idx[old_start + i];
            let sj = src_idx[j];
            if di < sj {
                i += 1;
            } else if sj < di {
                grew = true;
                j += 1;
            } else {
                let d = self.sparse_val[old_start + i];
                if (d | src_val[j]) != d {
                    grew = true;
                }
                i += 1;
                j += 1;
            }
            new_len += 1;
        }
        if j < src_idx.len() {
            grew = true;
            new_len += src_idx.len() - j;
        }
        new_len += old_len - i;
        if !grew {
            return false;
        }
        if new_len == old_len {
            let mut di_pos = 0usize;
            for k in 0..src_idx.len() {
                let sj = src_idx[k];
                while self.sparse_idx[old_start + di_pos] < sj {
                    di_pos += 1;
                }
                self.sparse_val[old_start + di_pos] |= src_val[k];
            }
            return true;
        }
        let new_start = self.alloc_sparse_slot(r, new_len);
        if new_start == old_start {
            // Merge backwards in-place (`out >= i` always holds since `new_len >= old_len`).
            let (mut i, mut j, mut out) = (old_len, src_idx.len(), new_len);
            while i > 0 && j > 0 {
                out -= 1;
                let di = self.sparse_idx[old_start + i - 1];
                let sj = src_idx[j - 1];
                if di > sj {
                    self.sparse_idx[old_start + out] = di;
                    self.sparse_val[old_start + out] = self.sparse_val[old_start + i - 1];
                    i -= 1;
                } else if sj > di {
                    self.sparse_idx[old_start + out] = sj;
                    self.sparse_val[old_start + out] = src_val[j - 1];
                    j -= 1;
                } else {
                    self.sparse_idx[old_start + out] = di;
                    self.sparse_val[old_start + out] = self.sparse_val[old_start + i - 1] | src_val[j - 1];
                    i -= 1;
                    j -= 1;
                }
            }
            while j > 0 {
                out -= 1;
                self.sparse_idx[old_start + out] = src_idx[j - 1];
                self.sparse_val[old_start + out] = src_val[j - 1];
                j -= 1;
            }
        } else {
            let (mut i, mut j, mut out) = (0usize, 0usize, new_start);
            while i < old_len && j < src_idx.len() {
                let di = self.sparse_idx[old_start + i];
                let sj = src_idx[j];
                if di < sj {
                    self.sparse_idx[out] = di;
                    self.sparse_val[out] = self.sparse_val[old_start + i];
                    i += 1;
                } else if sj < di {
                    self.sparse_idx[out] = sj;
                    self.sparse_val[out] = src_val[j];
                    j += 1;
                } else {
                    self.sparse_idx[out] = di;
                    self.sparse_val[out] = self.sparse_val[old_start + i] | src_val[j];
                    i += 1;
                    j += 1;
                }
                out += 1;
            }
            while i < old_len {
                self.sparse_idx[out] = self.sparse_idx[old_start + i];
                self.sparse_val[out] = self.sparse_val[old_start + i];
                i += 1;
                out += 1;
            }
            while j < src_idx.len() {
                self.sparse_idx[out] = src_idx[j];
                self.sparse_val[out] = src_val[j];
                j += 1;
                out += 1;
            }
        }
        true
    }

    /// Intersects stored row `r` in-place with sorted non-zero `(src_idx, src_val)`.
    /// Returns whether any stored bit flipped `1 -> 0`.
    fn intersect_stored_slice(&mut self, r: usize, src_idx: &[usize], src_val: &[u64]) -> bool {
        let span = self.spans[r];
        let start = span.start;
        let len = span.len;
        if len == 0 {
            return false;
        }
        let (mut j, mut out, mut shrank) = (0usize, 0usize, false);
        for i in 0..len {
            let di = self.sparse_idx[start + i];
            while j < src_idx.len() && src_idx[j] < di {
                j += 1;
            }
            let cur = self.sparse_val[start + i];
            let keep = if j < src_idx.len() && src_idx[j] == di { cur & src_val[j] } else { 0 };
            if keep != cur {
                shrank = true;
            }
            if keep != 0 {
                self.sparse_idx[start + out] = di;
                self.sparse_val[start + out] = keep;
                out += 1;
            }
        }
        self.spans[r].len = out;
        shrank
    }

    #[inline]
    pub fn get(&self, b: Block, c: usize) -> bool {
        if b.index() >= self.rows || c >= self.cols {
            return false;
        }
        if !self.sparse {
            self.data.get(b.index() * self.words + c / 64).map_or(false, |w| (w >> (c % 64)) & 1 == 1)
        } else {
            let w = self.sparse_word(b.index(), c / 64);
            let stored = ((w >> (c % 64)) & 1) == 1;
            stored ^ self.inverted
        }
    }

    /// Sets the bit; says whether it was clear.
    #[inline]
    pub fn set(&mut self, b: Block, c: usize) -> bool {
        if b.index() >= self.rows || c >= self.cols {
            return false;
        }
        if !self.sparse {
            let Some(w) = self.data.get_mut(b.index() * self.words + c / 64) else {
                return false;
            };
            let was = *w;
            *w |= 1 << (c % 64);
            *w != was
        } else if self.inverted {
            self.clear_stored_bit(b.index(), c)
        } else {
            self.set_stored_bit(b.index(), c)
        }
    }

    #[inline]
    pub fn clear(&mut self, b: Block, c: usize) {
        if b.index() >= self.rows || c >= self.cols {
            return;
        }
        if !self.sparse {
            if let Some(w) = self.data.get_mut(b.index() * self.words + c / 64) {
                *w &= !(1 << (c % 64));
            }
        } else if self.inverted {
            let _ = self.set_stored_bit(b.index(), c);
        } else {
            let _ = self.clear_stored_bit(b.index(), c);
        }
    }

    /// Whether row `b` has at least one `1` bit.
    #[inline]
    pub fn row_is_nonempty(&self, b: Block) -> bool {
        if b.index() >= self.rows || self.words == 0 {
            return false;
        }
        if !self.sparse {
            self.dense_row_slice(b).iter().any(|&w| w != 0)
        } else if !self.inverted {
            self.spans[b.index()].len > 0
        } else {
            let span = self.spans[b.index()];
            if span.len < self.words {
                return true;
            }
            let s = span.start;
            for w in 0..self.words {
                if self.sparse_val[s + w] != self.mask(w) {
                    return true;
                }
            }
            false
        }
    }

    /// Copies row `b` into a caller-provided buffer of length `self.words()`.
    #[inline]
    pub fn copy_row_into(&self, b: Block, dst: &mut [u64]) {
        if b.index() >= self.rows || dst.len() != self.words {
            return;
        }
        if !self.sparse {
            dst.copy_from_slice(self.dense_row_slice(b));
        } else {
            let span = self.spans[b.index()];
            let s = span.start;
            let e = s + span.len;
            if !self.inverted {
                dst.fill(0);
                for k in s..e {
                    dst[self.sparse_idx[k]] = self.sparse_val[k];
                }
            } else {
                dst.fill(u64::MAX);
                if self.words > 0 {
                    dst[self.words - 1] = self.mask(self.words - 1);
                }
                for k in s..e {
                    dst[self.sparse_idx[k]] &= !self.sparse_val[k];
                }
            }
        }
    }

    /// `dst |= row(b)`; says whether `dst` grew.
    #[inline]
    pub fn or_row_into(&self, b: Block, dst: &mut [u64]) -> bool {
        if b.index() >= self.rows || dst.len() != self.words {
            return false;
        }
        if !self.sparse {
            union_into(dst, self.dense_row_slice(b))
        } else if !self.inverted {
            let span = self.spans[b.index()];
            let s = span.start;
            let e = s + span.len;
            let mut grew = false;
            for k in s..e {
                let d = &mut dst[self.sparse_idx[k]];
                let was = *d;
                *d |= self.sparse_val[k];
                grew |= *d != was;
            }
            grew
        } else {
            let mut grew = false;
            for w in 0..self.words {
                let v = self.logical_word(b, w);
                let d = &mut dst[w];
                let was = *d;
                *d |= v;
                grew |= *d != was;
            }
            grew
        }
    }

    /// Overwrites row `b` with `src` (length `self.words()`).
    pub fn write_row_from(&mut self, b: Block, src: &[u64]) {
        if b.index() >= self.rows || src.len() != self.words {
            return;
        }
        if !self.sparse {
            self.dense_row_slice_mut(b).copy_from_slice(src);
            return;
        }
        let mut nnz = 0usize;
        for (w, &val) in src.iter().enumerate() {
            let st = if self.inverted { (!val) & self.mask(w) } else { val & self.mask(w) };
            if st != 0 {
                nnz += 1;
            }
        }
        let start = self.alloc_sparse_slot(b.index(), nnz);
        let mut out = start;
        for (w, &val) in src.iter().enumerate() {
            let st = if self.inverted { (!val) & self.mask(w) } else { val & self.mask(w) };
            if st != 0 {
                self.sparse_idx[out] = w;
                self.sparse_val[out] = st;
                out += 1;
            }
        }
    }

    /// Overwrites non-inverted sparse row `b` from sorted non-zero `(src_idx, src_val)`.
    pub(crate) fn write_sparse_row(&mut self, b: Block, src_idx: &[usize], src_val: &[u64]) {
        debug_assert!(self.sparse && !self.inverted);
        let start = self.alloc_sparse_slot(b.index(), src_idx.len());
        self.sparse_idx[start..start + src_idx.len()].copy_from_slice(src_idx);
        self.sparse_val[start..start + src_val.len()].copy_from_slice(src_val);
    }

    /// `row(b) |= (src_idx, src_val)` on a non-inverted sparse [`BlockBits`].
    #[inline]
    pub(crate) fn union_sparse_slice(&mut self, b: Block, src_idx: &[usize], src_val: &[u64]) -> bool {
        debug_assert!(self.sparse && !self.inverted);
        self.union_stored_slice(b.index(), src_idx, src_val)
    }

    /// `row(b) &= (src_idx, src_val)` on a non-inverted sparse [`BlockBits`].
    #[inline]
    pub(crate) fn intersect_sparse_slice(&mut self, b: Block, src_idx: &[usize], src_val: &[u64]) -> bool {
        debug_assert!(self.sparse && !self.inverted);
        self.intersect_stored_slice(b.index(), src_idx, src_val)
    }

    /// `row(b) |= src` (dense slice of length `self.words()`); says whether `row(b)` grew.
    pub fn union_row_from(&mut self, b: Block, src: &[u64]) -> bool {
        if b.index() >= self.rows || src.len() != self.words {
            return false;
        }
        if !self.sparse {
            return union_into(self.dense_row_slice_mut(b), src);
        }
        let r = b.index();
        if self.inverted {
            // Logical OR shrinks the complement: `stored &= !src`.
            let span = self.spans[r];
            let start = span.start;
            let len = span.len;
            let (mut out, mut grew) = (0usize, false);
            for i in 0..len {
                let w = self.sparse_idx[start + i];
                let was = self.sparse_val[start + i];
                let next = was & !src[w];
                if next != was {
                    grew = true;
                }
                if next != 0 {
                    self.sparse_idx[start + out] = w;
                    self.sparse_val[start + out] = next;
                    out += 1;
                }
            }
            self.spans[r].len = out;
            return grew;
        }
        // Non-inverted sparse: check growth + count merged length, then update.
        let span = self.spans[r];
        let old_start = span.start;
        let old_len = span.len;
        let (mut i, mut new_len, mut grew) = (0usize, 0usize, false);
        for (w, &sv) in src.iter().enumerate() {
            let sv = sv & self.mask(w);
            let in_old = i < old_len && self.sparse_idx[old_start + i] == w;
            if in_old {
                let d = self.sparse_val[old_start + i];
                if (d | sv) != d {
                    grew = true;
                }
                i += 1;
                new_len += 1;
            } else if sv != 0 {
                grew = true;
                new_len += 1;
            }
        }
        if !grew {
            return false;
        }
        if new_len == old_len {
            for k in 0..old_len {
                let w = self.sparse_idx[old_start + k];
                self.sparse_val[old_start + k] |= src[w] & self.mask(w);
            }
            return true;
        }
        let new_start = self.alloc_sparse_slot(r, new_len);
        if new_start == old_start {
            let (mut i, mut out) = (old_len, new_len);
            for w in (0..self.words).rev() {
                let sv = src[w] & self.mask(w);
                let in_old = i > 0 && self.sparse_idx[old_start + i - 1] == w;
                if in_old {
                    out -= 1;
                    self.sparse_idx[old_start + out] = w;
                    self.sparse_val[old_start + out] = self.sparse_val[old_start + i - 1] | sv;
                    i -= 1;
                } else if sv != 0 {
                    out -= 1;
                    self.sparse_idx[old_start + out] = w;
                    self.sparse_val[old_start + out] = sv;
                }
            }
        } else {
            let (mut i, mut out) = (0usize, new_start);
            for (w, &sv) in src.iter().enumerate() {
                let sv = sv & self.mask(w);
                let in_old = i < old_len && self.sparse_idx[old_start + i] == w;
                if in_old {
                    self.sparse_idx[out] = w;
                    self.sparse_val[out] = self.sparse_val[old_start + i] | sv;
                    i += 1;
                    out += 1;
                } else if sv != 0 {
                    self.sparse_idx[out] = w;
                    self.sparse_val[out] = sv;
                    out += 1;
                }
            }
        }
        true
    }

    /// `row(b) &= src` (dense slice of length `self.words()`); says whether `row(b)` shrank.
    pub fn intersect_row_from(&mut self, b: Block, src: &[u64]) -> bool {
        if b.index() >= self.rows || src.len() != self.words {
            return false;
        }
        if !self.sparse {
            return intersect_into(self.dense_row_slice_mut(b), src);
        }
        let r = b.index();
        if !self.inverted {
            let span = self.spans[r];
            let start = span.start;
            let len = span.len;
            let (mut out, mut shrank) = (0usize, false);
            for i in 0..len {
                let w = self.sparse_idx[start + i];
                let was = self.sparse_val[start + i];
                let next = was & src[w];
                if next != was {
                    shrank = true;
                }
                if next != 0 {
                    self.sparse_idx[start + out] = w;
                    self.sparse_val[start + out] = next;
                    out += 1;
                }
            }
            self.spans[r].len = out;
            return shrank;
        }
        // Inverted sparse: logical AND grows the complement: `stored |= (!src & mask)`.
        let span = self.spans[r];
        let old_start = span.start;
        let old_len = span.len;
        let (mut i, mut new_len, mut shrank) = (0usize, 0usize, false);
        for (w, &sv) in src.iter().enumerate() {
            let inv_s = (!sv) & self.mask(w);
            let in_old = i < old_len && self.sparse_idx[old_start + i] == w;
            if in_old {
                let d = self.sparse_val[old_start + i];
                if (d | inv_s) != d {
                    shrank = true;
                }
                i += 1;
                new_len += 1;
            } else if inv_s != 0 {
                shrank = true;
                new_len += 1;
            }
        }
        if !shrank {
            return false;
        }
        if new_len == old_len {
            for k in 0..old_len {
                let w = self.sparse_idx[old_start + k];
                self.sparse_val[old_start + k] |= (!src[w]) & self.mask(w);
            }
            return true;
        }
        let new_start = self.alloc_sparse_slot(r, new_len);
        if new_start == old_start {
            let (mut i, mut out) = (old_len, new_len);
            for w in (0..self.words).rev() {
                let inv_s = (!src[w]) & self.mask(w);
                let in_old = i > 0 && self.sparse_idx[old_start + i - 1] == w;
                if in_old {
                    out -= 1;
                    self.sparse_idx[old_start + out] = w;
                    self.sparse_val[old_start + out] = self.sparse_val[old_start + i - 1] | inv_s;
                    i -= 1;
                } else if inv_s != 0 {
                    out -= 1;
                    self.sparse_idx[old_start + out] = w;
                    self.sparse_val[old_start + out] = inv_s;
                }
            }
        } else {
            let (mut i, mut out) = (0usize, new_start);
            for (w, &sv) in src.iter().enumerate() {
                let inv_s = (!sv) & self.mask(w);
                let in_old = i < old_len && self.sparse_idx[old_start + i] == w;
                if in_old {
                    self.sparse_idx[out] = w;
                    self.sparse_val[out] = self.sparse_val[old_start + i] | inv_s;
                    i += 1;
                    out += 1;
                } else if inv_s != 0 {
                    self.sparse_idx[out] = w;
                    self.sparse_val[out] = inv_s;
                    out += 1;
                }
            }
        }
        true
    }

    /// Row `dst` |= row `src` within `self`; says whether `dst` grew.
    pub fn union_rows(&mut self, dst: Block, src: Block) -> bool {
        if dst == src || dst.index() >= self.rows || src.index() >= self.rows {
            return false;
        }
        if !self.sparse {
            let (d_off, s_off) = (dst.index() * self.words, src.index() * self.words);
            let mut grew = false;
            for i in 0..self.words {
                let s = self.data[s_off + i];
                let d = &mut self.data[d_off + i];
                let was = *d;
                *d |= s;
                grew |= *d != was;
            }
            return grew;
        }
        let mut grew = false;
        for w in 0..self.words {
            let sv = self.logical_word(src, w);
            if sv == 0 {
                continue;
            }
            let dv = self.logical_word(dst, w);
            let next = dv | sv;
            if next != dv {
                grew = true;
                let mut diff = next ^ dv;
                let base = w * 64;
                while diff != 0 {
                    let bit = crate::wide(diff.trailing_zeros());
                    diff &= diff - 1;
                    self.set(dst, base + bit);
                }
            }
        }
        grew
    }

    /// `self[dst] |= other[src]`; says whether `self[dst]` grew.
    pub fn union_from_other(&mut self, dst: Block, other: &BlockBits<A>, src: Block) -> bool {
        if dst.index() >= self.rows || src.index() >= other.rows || self.cols != other.cols {
            return false;
        }
        if !self.sparse && !other.sparse {
            return union_into(self.dense_row_slice_mut(dst), other.dense_row_slice(src));
        }
        if self.sparse && other.sparse && !self.inverted && !other.inverted {
            let (si, sv) = other.sparse_row(src);
            return self.union_stored_slice(dst.index(), si, sv);
        }
        let mut grew = false;
        for w in 0..self.words {
            let sv = other.logical_word(src, w);
            let dv = self.logical_word(dst, w);
            let diff = sv & !dv;
            if diff != 0 {
                grew = true;
                let mut bits = diff;
                let base = w * 64;
                while bits != 0 {
                    let bit = crate::wide(bits.trailing_zeros());
                    bits &= bits - 1;
                    self.set(dst, base + bit);
                }
            }
        }
        grew
    }

    /// `self[dst] |= a[ab] & b[bb]`; says whether `self[dst]` grew.
    ///
    /// Optimized for the two dataflow shapes in `loans.rs`:
    /// - all dense (`O(words)` single pass),
    /// - `self` and `a` sparse non-inverted, `b` sparse (non-inverted or inverted):
    ///   `O(nnz(self[dst]) + nnz(a[ab]) + nnz(b[bb]))` with zero scratch allocations.
    pub(crate) fn union_and_from(
        &mut self,
        dst: Block,
        a: &BlockBits<A>,
        ab: Block,
        b: &BlockBits<A>,
        bb: Block,
    ) -> bool {
        if !self.sparse && !a.sparse && !b.sparse {
            let d_row = self.dense_row_slice_mut(dst);
            let a_row = a.dense_row_slice(ab);
            let b_row = b.dense_row_slice(bb);
            let mut grew = false;
            for ((d, &av), &bv) in d_row.iter_mut().zip(a_row).zip(b_row) {
                let next = *d | (av & bv);
                if next != *d {
                    *d = next;
                    grew = true;
                }
            }
            return grew;
        }
        if self.sparse && !self.inverted && a.sparse && !a.inverted && b.sparse {
            let (ai, av) = a.sparse_row(ab);
            if ai.is_empty() {
                return false;
            }
            let (bi, bv) = b.sparse_row(bb);
            let b_inv = b.inverted;
            let r = dst.index();
            let span = self.spans[r];
            let old_start = span.start;
            let old_len = span.len;

            // Helper: compute next `(word_idx, masked_val)` from `a[ab] & b[bb]`.
            let next_masked = |ia: &mut usize, ib: &mut usize| -> Option<(usize, u64)> {
                while *ia < ai.len() {
                    let wa = ai[*ia];
                    let va = av[*ia];
                    *ia += 1;
                    while *ib < bi.len() && bi[*ib] < wa {
                        *ib += 1;
                    }
                    let b_stored = if *ib < bi.len() && bi[*ib] == wa { bv[*ib] } else { 0 };
                    let val = if b_inv { va & !b_stored } else { va & b_stored };
                    if val != 0 {
                        return Some((wa, val));
                    }
                }
                None
            };

            // Pass 1: detect growth and merged length without allocating.
            let (mut i, mut ia, mut ib, mut new_len, mut grew) = (0usize, 0usize, 0usize, 0usize, false);
            let mut cur_m = next_masked(&mut ia, &mut ib);
            while i < old_len {
                let Some((wm, vm)) = cur_m else { break };
                let di = self.sparse_idx[old_start + i];
                if di < wm {
                    i += 1;
                } else if wm < di {
                    grew = true;
                    cur_m = next_masked(&mut ia, &mut ib);
                } else {
                    let d = self.sparse_val[old_start + i];
                    if (d | vm) != d {
                        grew = true;
                    }
                    i += 1;
                    cur_m = next_masked(&mut ia, &mut ib);
                }
                new_len += 1;
            }
            while cur_m.is_some() {
                grew = true;
                new_len += 1;
                cur_m = next_masked(&mut ia, &mut ib);
            }
            new_len += old_len - i;
            if !grew {
                return false;
            }

            if new_len == old_len {
                let (mut di_pos, mut ia, mut ib) = (0usize, 0usize, 0usize);
                while let Some((wm, vm)) = next_masked(&mut ia, &mut ib) {
                    while self.sparse_idx[old_start + di_pos] < wm {
                        di_pos += 1;
                    }
                    self.sparse_val[old_start + di_pos] |= vm;
                }
                return true;
            }

            let new_start = self.alloc_sparse_slot(r, new_len);
            if new_start == old_start {
                // Reverse masked iterator for in-place backwards merge.
                let prev_masked = |ia: &mut usize, ib: &mut usize| -> Option<(usize, u64)> {
                    while *ia > 0 {
                        *ia -= 1;
                        let wa = ai[*ia];
                        let va = av[*ia];
                        while *ib > 0 && bi[*ib - 1] > wa {
                            *ib -= 1;
                        }
                        let b_stored = if *ib > 0 && bi[*ib - 1] == wa { bv[*ib - 1] } else { 0 };
                        let val = if b_inv { va & !b_stored } else { va & b_stored };
                        if val != 0 {
                            return Some((wa, val));
                        }
                    }
                    None
                };
                let (mut i, mut ia, mut ib, mut out) = (old_len, ai.len(), bi.len(), new_len);
                let mut cur_m = prev_masked(&mut ia, &mut ib);
                while i > 0 {
                    let Some((wm, vm)) = cur_m else { break };
                    out -= 1;
                    let di = self.sparse_idx[old_start + i - 1];
                    if di > wm {
                        self.sparse_idx[old_start + out] = di;
                        self.sparse_val[old_start + out] = self.sparse_val[old_start + i - 1];
                        i -= 1;
                    } else if wm > di {
                        self.sparse_idx[old_start + out] = wm;
                        self.sparse_val[old_start + out] = vm;
                        cur_m = prev_masked(&mut ia, &mut ib);
                    } else {
                        self.sparse_idx[old_start + out] = di;
                        self.sparse_val[old_start + out] = self.sparse_val[old_start + i - 1] | vm;
                        i -= 1;
                        cur_m = prev_masked(&mut ia, &mut ib);
                    }
                }
                while let Some((wm, vm)) = cur_m {
                    out -= 1;
                    self.sparse_idx[old_start + out] = wm;
                    self.sparse_val[old_start + out] = vm;
                    cur_m = prev_masked(&mut ia, &mut ib);
                }
            } else {
                let (mut i, mut ia, mut ib, mut out) = (0usize, 0usize, 0usize, new_start);
                let mut cur_m = next_masked(&mut ia, &mut ib);
                while i < old_len {
                    let Some((wm, vm)) = cur_m else { break };
                    let di = self.sparse_idx[old_start + i];
                    if di < wm {
                        self.sparse_idx[out] = di;
                        self.sparse_val[out] = self.sparse_val[old_start + i];
                        i += 1;
                    } else if wm < di {
                        self.sparse_idx[out] = wm;
                        self.sparse_val[out] = vm;
                        cur_m = next_masked(&mut ia, &mut ib);
                    } else {
                        self.sparse_idx[out] = di;
                        self.sparse_val[out] = self.sparse_val[old_start + i] | vm;
                        i += 1;
                        cur_m = next_masked(&mut ia, &mut ib);
                    }
                    out += 1;
                }
                while i < old_len {
                    self.sparse_idx[out] = self.sparse_idx[old_start + i];
                    self.sparse_val[out] = self.sparse_val[old_start + i];
                    i += 1;
                    out += 1;
                }
                while let Some((wm, vm)) = cur_m {
                    self.sparse_idx[out] = wm;
                    self.sparse_val[out] = vm;
                    out += 1;
                    cur_m = next_masked(&mut ia, &mut ib);
                }
            }
            return true;
        }
        let mut grew = false;
        for w in 0..self.words {
            let mv = a.logical_word(ab, w) & b.logical_word(bb, w);
            let dv = self.logical_word(dst, w);
            let diff = mv & !dv;
            if diff != 0 {
                grew = true;
                let mut bits = diff;
                let base = w * 64;
                while bits != 0 {
                    let bit = crate::wide(bits.trailing_zeros());
                    bits &= bits - 1;
                    self.set(dst, base + bit);
                }
            }
        }
        grew
    }

    /// Calls `f(word_index, word)` for every non-zero word of `self[b] & other[ob]`.
    pub(crate) fn for_each_and_word(
        &self,
        b: Block,
        other: &BlockBits<A>,
        ob: Block,
        mut f: impl FnMut(usize, u64),
    ) {
        if !self.sparse && !other.sparse {
            let sr = self.dense_row_slice(b);
            let or = other.dense_row_slice(ob);
            for (w, (&sv, &ov)) in sr.iter().zip(or).enumerate() {
                let v = sv & ov;
                if v != 0 {
                    f(w, v);
                }
            }
            return;
        }
        if self.sparse && !self.inverted && other.sparse {
            let (ai, av) = self.sparse_row(b);
            let (bi, bv) = other.sparse_row(ob);
            let mut ib = 0usize;
            for ia in 0..ai.len() {
                let wa = ai[ia];
                while ib < bi.len() && bi[ib] < wa {
                    ib += 1;
                }
                let b_stored = if ib < bi.len() && bi[ib] == wa { bv[ib] } else { 0 };
                let v = if other.inverted { av[ia] & !b_stored } else { av[ia] & b_stored };
                if v != 0 {
                    f(wa, v);
                }
            }
            return;
        }
        for w in 0..self.words {
            let v = self.logical_word(b, w) & other.logical_word(ob, w);
            if v != 0 {
                f(w, v);
            }
        }
    }

    /// Calls `f(word_index, word)` for every non-zero word of `self[b] & !other[ob]`.
    pub(crate) fn for_each_and_not_word(
        &self,
        b: Block,
        other: &BlockBits<A>,
        ob: Block,
        mut f: impl FnMut(usize, u64),
    ) {
        if !self.sparse && !other.sparse {
            let sr = self.dense_row_slice(b);
            let or = other.dense_row_slice(ob);
            for (w, (&sv, &ov)) in sr.iter().zip(or).enumerate() {
                let v = sv & !ov;
                if v != 0 {
                    f(w, v);
                }
            }
            return;
        }
        if self.sparse && !self.inverted && other.sparse {
            let (ai, av) = self.sparse_row(b);
            let (bi, bv) = other.sparse_row(ob);
            let mut ib = 0usize;
            for ia in 0..ai.len() {
                let wa = ai[ia];
                while ib < bi.len() && bi[ib] < wa {
                    ib += 1;
                }
                let b_stored = if ib < bi.len() && bi[ib] == wa { bv[ib] } else { 0 };
                let v = if other.inverted { av[ia] & b_stored } else { av[ia] & !b_stored };
                if v != 0 {
                    f(wa, v);
                }
            }
            return;
        }
        for w in 0..self.words {
            let v = self.logical_word(b, w) & !other.logical_word(ob, w);
            if v != 0 {
                f(w, v);
            }
        }
    }
}

/// Dense raw-indexed `rows × cols` bit matrix, gated to `#[cfg(test)]` reference oracles so
/// production analyses cannot allocate `stmts × N` or `origins × origins` dense tables.
#[cfg(test)]
pub struct Bits<A: Allocator> {
    words: usize,
    data: ScratchVec<u64, A>,
}

#[cfg(test)]
impl<A: Allocator> Bits<A> {
    pub fn new_in(rows: usize, cols: usize, alloc: A) -> Bits<A> {
        let words = words_for(cols);
        let data = ScratchVec::from_elem_in(0, rows * words, alloc);
        Bits { words, data }
    }

    pub fn words(&self) -> usize {
        self.words
    }

    pub fn row(&self, r: usize) -> &[u64] {
        &self.data[r * self.words..(r + 1) * self.words]
    }

    pub fn row_mut(&mut self, r: usize) -> &mut [u64] {
        &mut self.data[r * self.words..(r + 1) * self.words]
    }

    pub fn get(&self, r: usize, c: usize) -> bool {
        self.data.get(r * self.words + c / 64).is_some_and(|w| (w >> (c % 64)) & 1 == 1)
    }

    /// Sets the bit; says whether it was clear.
    pub fn set(&mut self, r: usize, c: usize) -> bool {
        let Some(w) = self.data.get_mut(r * self.words + c / 64) else {
            return false;
        };
        let was = *w;
        *w |= 1 << (c % 64);
        *w != was
    }

    pub fn clear(&mut self, r: usize, c: usize) {
        if let Some(w) = self.data.get_mut(r * self.words + c / 64) {
            *w &= !(1 << (c % 64));
        }
    }

    /// Row `dst` |= row `src`; says whether `dst` grew.
    pub fn union_rows(&mut self, dst: usize, src: usize) -> bool {
        let mut grew = false;
        for i in 0..self.words {
            let s = self.data[src * self.words + i];
            let d = &mut self.data[dst * self.words + i];
            let was = *d;
            *d |= s;
            grew |= *d != was;
        }
        grew
    }
}

/// `dst |= src`; says whether `dst` grew.
pub fn union_into(dst: &mut [u64], src: &[u64]) -> bool {
    let mut grew = false;
    for (d, s) in dst.iter_mut().zip(src) {
        let was = *d;
        *d |= *s;
        grew |= *d != was;
    }
    grew
}

/// `dst &= src`; says whether `dst` shrank.
pub fn intersect_into(dst: &mut [u64], src: &[u64]) -> bool {
    let mut shrank = false;
    for (d, s) in dst.iter_mut().zip(src) {
        let was = *d;
        *d &= *s;
        shrank |= *d != was;
    }
    shrank
}

pub fn test(row: &[u64], c: usize) -> bool {
    row.get(c / 64).map_or(false, |w| (w >> (c % 64)) & 1 == 1)
}

pub fn put(row: &mut [u64], c: usize, on: bool) {
    if let Some(w) = row.get_mut(c / 64) {
        if on {
            *w |= 1 << (c % 64);
        } else {
            *w &= !(1 << (c % 64));
        }
    }
}

/// Bounded, duplicate-free priority worklist over dense ranks `0..len`, popping the smallest
/// queued rank in `O(log_64 len)` word operations.
pub(crate) struct BitWorklist<A: Allocator> {
    len: usize,
    levels: ScratchVec<usize, A>,
    bits: ScratchVec<u64, A>,
}

impl<A: Allocator + Copy> BitWorklist<A> {
    pub(crate) fn new_in(len: usize, alloc: A) -> Self {
        let mut levels = ScratchVec::new_in(alloc);
        let mut bits = ScratchVec::new_in(alloc);
        if len == 0 {
            return Self { len, levels, bits };
        }
        let mut count = len;
        loop {
            let start = bits.len();
            levels.push(start);
            let words = words_for(count);
            bits.resize(start + words, 0u64);
            if words == 1 {
                break;
            }
            count = words;
        }
        Self { len, levels, bits }
    }

    #[inline]
    pub(crate) fn push(&mut self, mut index: usize) {
        // Otherwise an invalid rank can write past its level into summary words.
        if index >= self.len {
            return;
        }
        for &start in &self.levels {
            let Some(word) = self.bits.get_mut(start + index / 64) else {
                break;
            };
            let was = *word;
            *word |= 1u64 << (index % 64);
            if was != 0 {
                break;
            }
            index /= 64;
        }
    }

    #[inline]
    pub(crate) fn pop_min(&mut self) -> Option<usize> {
        if self.levels.is_empty() {
            return None;
        }
        let mut index = 0usize;
        for &start in self.levels.iter().rev() {
            let &word = self.bits.get(start + index)?;
            if word == 0 {
                return None;
            }
            // Nonzero u64 words have at most 63 trailing zeros.
            let tz = crate::wide(word.trailing_zeros());
            index = index * 64 + tz;
        }
        let rank = index;
        for &start in &self.levels {
            let Some(word) = self.bits.get_mut(start + index / 64) else {
                break;
            };
            *word &= !(1u64 << (index % 64));
            if *word != 0 {
                break;
            }
            index /= 64;
        }
        Some(rank)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::Inline;

    use super::BlockBits;
    use crate::flow::{Block, FlowBuilder, Span};

    #[test]
    fn block_bits_operations() {
        let inline = Inline::<8192>::new();
        let empty = BlockBits::empty_in(&inline);
        assert_eq!(empty.words(), 0);
        assert!(!empty.get(Block(0), 0));

        let mut b = FlowBuilder::new_in(1, 0, &inline);
        let bb0 = b.block();
        let bb1 = b.block();
        b.start(bb0);
        b.goto(bb1, Span::default());
        b.start(bb1);
        b.ret(Span::default());
        let flow = crate::must_ok(b.finish(), "well-formed flow");

        for sparse in [false, true] {
            let mut bits = if sparse {
                BlockBits::new_sparse_in(&flow, 70, &inline)
            } else {
                BlockBits::new_in(&flow, 70, &inline)
            };
            assert_eq!(bits.is_sparse(), sparse);
            assert_eq!(bits.words(), 2);
            assert!(!bits.row_is_nonempty(bb0));
            assert!(bits.set(bb0, 3));
            assert!(!bits.set(bb0, 3));
            assert!(bits.set(bb0, 67));
            assert!(bits.row_is_nonempty(bb0));
            assert!(bits.get(bb0, 3) && bits.get(bb0, 67));
            assert!(!bits.get(bb1, 3));
            assert!(bits.union_rows(bb1, bb0));
            assert!(!bits.union_rows(bb1, bb0));
            assert!(bits.get(bb1, 3) && bits.get(bb1, 67));
            let mut r0 = [0u64; 2];
            let mut r1 = [0u64; 2];
            bits.copy_row_into(bb0, &mut r0);
            bits.copy_row_into(bb1, &mut r1);
            assert_eq!(r0, r1);
            bits.clear(bb1, 3);
            assert!(!bits.get(bb1, 3) && bits.get(bb1, 67));
            bits.write_row_from(bb1, &[0u64; 2]);
            assert!(!bits.get(bb1, 67));
            assert!(!bits.row_is_nonempty(bb1));

            // Inverted all-ones mode + union_and_from + for_each_and_word/for_each_and_not_word.
            let mut ones = if sparse {
                BlockBits::new_sparse_ones_in(&flow, 70, &inline)
            } else {
                BlockBits::new_ones_in(&flow, 70, &inline)
            };
            assert!(ones.get(bb0, 0) && ones.get(bb0, 69) && !ones.get(bb0, 70));
            ones.clear(bb0, 3);
            assert!(!ones.get(bb0, 3) && ones.get(bb0, 67));
            let mut dst = if sparse {
                BlockBits::new_sparse_in(&flow, 70, &inline)
            } else {
                BlockBits::new_in(&flow, 70, &inline)
            };
            assert!(dst.union_and_from(bb1, &bits, bb0, &ones, bb0));
            assert!(!dst.union_and_from(bb1, &bits, bb0, &ones, bb0));
            assert!(!dst.get(bb1, 3) && dst.get(bb1, 67));
            let mut and_words = [0u64; 2];
            bits.for_each_and_word(bb0, &ones, bb0, |w, v| and_words[w] = v);
            assert_eq!(and_words, [0, 1u64 << 3]);
            let mut and_not_words = [0u64; 2];
            bits.for_each_and_not_word(bb0, &ones, bb0, |w, v| and_not_words[w] = v);
            assert_eq!(and_not_words, [1u64 << 3, 0]);
        }
    }

    #[test]
    fn block_bits_auto_switches_to_sparse_above_dense_limit() {
        let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 64 << 10 });
        let alloc = &arena;
        // 4,000 blocks × 10,000 cols (`words = 157`) => 628,000 words (> DENSE_WORD_LIMIT = 524,288, ~5 MiB dense).
        const N_BLOCKS: usize = 4_000;
        const N_COLS: usize = 10_000;
        let mut b = FlowBuilder::new_in(1, 0, alloc);
        let bbs = with alloc = blaze_own::Alloc::of(&arena) {
            let mut blocks = crate::guarded(blaze_own::cap::Vec::with_capacity(N_BLOCKS));
            for _ in 0..N_BLOCKS {
                blocks.push(b.block());
            }
            blocks
        };
        for i in 0..N_BLOCKS {
            b.start(bbs[i]);
            if i + 1 < N_BLOCKS {
                b.goto(bbs[i + 1], Span::default());
            } else {
                b.ret(Span::default());
            }
        }
        let flow = crate::must_ok(b.finish(), "well-formed flow");

        let before = arena.used();
        let mut bits = BlockBits::new_in(&flow, N_COLS, alloc);
        let mut ones = BlockBits::new_ones_in(&flow, N_COLS, alloc);
        assert!(bits.is_sparse());
        assert!(ones.is_sparse());
        for i in 0..N_BLOCKS {
            let blk = bbs[i];
            let col = (i * 7) % N_COLS;
            assert!(bits.set(blk, col));
            assert!(bits.get(blk, col));
            ones.clear(blk, col);
            assert!(!ones.get(blk, col));
            assert!(ones.get(blk, (col + 1) % N_COLS));
        }
        let used = arena.used() - before;
        // Two dense tables would need 2 * 4_000 * 157 * 8 = 10.05 MiB; sparse needs < 512 KiB.
        assert!(used < 512 * 1024, "expected auto-sparse BlockBits < 512 KiB, used {used} bytes");
    }
}
