//! Zero-stored-allocator bit-packed boolean ([`UnmanagedBitCol`], [`FrameBitCol`]) and small-tag
//! ([`UnmanagedSmallTagCol`], [`FrameSmallTagCol`]) columns.
//!
//! - [`UnmanagedBitCol<'id>`] / [`FrameBitCol<'a>`] pack 1 bit per row into a single
//!   [`UnmanagedVec<'id, u64>`] / [`FrameVec<'a, u64>`] (8x denser than `Vec<bool>`), keeping
//!   unused high bits in the final partial word zeroed so word-parallel operations (`count_ones`,
//!   `iter_ones`, `and_with`, `or_with`) process 64 rows per instruction without tail masking.
//! - [`UnmanagedSmallTagCol<'id, BITS>`] / [`FrameSmallTagCol<'a, BITS>`] pack 1-, 2-, or 4-bit
//!   tags (64, 32, or 16 tags per `u64` word) for compact enum discriminants and pattern-type
//!   columns.
//!
//! Zero `unsafe` code; all allocation lives inside [`UnmanagedVec`] / [`FrameVec`].

use core::{alloc::Allocator, fmt, iter::FusedIterator, mem::size_of};

use crate::{
    brand::{BrandedAlloc, BrandedBump, DropWith},
    error::{AllocFailure, fail_in},
    frame_vec::{FrameVec, UnmanagedVec},
};

const BIT_COL_WHAT: &str = "BitCol";
const SMALL_TAG_COL_WHAT: &str = "SmallTagCol";

/// Returns the mask of the low `rem` bits (`1..=63`).
#[inline]
const fn low_bits_mask(rem: usize) -> u64 {
    debug_assert!(rem > 0 && rem < 64);
    (1u64 << rem) - 1
}

#[inline]
fn bit_get_in(words: &[u64], len: usize, i: usize) -> Option<bool> {
    if i >= len {
        return None;
    }
    Some(((words[i >> 6] >> (i & 63)) & 1) != 0)
}

#[track_caller]
#[inline]
fn bit_set_in(words: &mut [u64], len: usize, i: usize, val: bool, who: &'static str) {
    assert!(i < len, "{who}::set: index {i} out of bounds for len {len}");
    let word = &mut words[i >> 6];
    let mask = 1u64 << (i & 63);
    if val {
        *word |= mask;
    } else {
        *word &= !mask;
    }
}

#[inline]
fn bit_count_ones_in(words: &[u64]) -> usize {
    let mut total = 0usize;
    for &w in words {
        total += w.count_ones() as usize;
    }
    total
}

#[track_caller]
#[inline]
fn bit_and_in(dst: &mut [u64], dst_len: usize, src: &[u64], src_len: usize, who: &'static str) {
    assert_eq!(dst_len, src_len, "{who}::and_with: length mismatch ({dst_len} vs {src_len})");
    for (a, &b) in dst.iter_mut().zip(src) {
        *a &= b;
    }
}

#[track_caller]
#[inline]
fn bit_or_in(dst: &mut [u64], dst_len: usize, src: &[u64], src_len: usize, who: &'static str) {
    assert_eq!(dst_len, src_len, "{who}::or_with: length mismatch ({dst_len} vs {src_len})");
    for (a, &b) in dst.iter_mut().zip(src) {
        *a |= b;
    }
}

/// Iterator over the ascending indices of set bits in a [`UnmanagedBitCol`] or [`FrameBitCol`].
///
/// Advances directly from one set bit to the next using `trailing_zeros` and `word &= word - 1`,
/// skipping empty 64-bit words in a single branch.
#[derive(Clone, Debug)]
pub struct OnesIter<'a> {
    words: &'a [u64],
    next_word: usize,
    current: u64,
}

impl Iterator for OnesIter<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.current == 0 {
            if self.next_word >= self.words.len() {
                return None;
            }
            self.current = self.words[self.next_word];
            self.next_word += 1;
        }
        let tz = self.current.trailing_zeros() as usize;
        self.current &= self.current - 1;
        Some(((self.next_word - 1) << 6) | tz)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let lower = self.current.count_ones() as usize;
        let rem_words = self.words.len() - self.next_word;
        let upper = lower.saturating_add(rem_words.saturating_mul(64));
        (lower, Some(upper))
    }
}

impl FusedIterator for OnesIter<'_> {}

// ---------------------------------------------------------------------------------------------
// Zero-stored-allocator branded bit & small-tag columns (`Unmanaged*` + `Frame*`).

/// Branded, linear, zero-stored-allocator bit-packed `bool` column (**24 bytes**).
///
/// Packs 1 bit per row into a single [`UnmanagedVec<'id, u64>`] (8x smaller than `Vec<bool>`),
/// keeping unused high bits in the final partial word zeroed. Consume via
/// [`UnmanagedBitCol::free`] or [`DropWith::drop_with`] with `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct UnmanagedBitCol<'id> {
    words: UnmanagedVec<'id, u64>,
    len: u32,
}

impl<'id> UnmanagedBitCol<'id> {
    /// Creates an empty `UnmanagedBitCol` with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { words: UnmanagedVec::new(), len: 0 }
    }

    /// Creates an empty `UnmanagedBitCol` with room for at least `bits` rows.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        bits: usize,
    ) -> Result<Self, AllocFailure> {
        if bits > u32::MAX as usize {
            return Err(AllocFailure::CapacityOverflow {
                what: BIT_COL_WHAT,
                len: 0,
                additional: bits,
            });
        }
        let words = UnmanagedVec::try_with_capacity_in(alloc, bits.div_ceil(64))?;
        Ok(Self { words, len: 0 })
    }

    /// [`UnmanagedBitCol::try_with_capacity_in`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn with_capacity_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, bits: usize) -> Self {
        match Self::try_with_capacity_in(alloc, bits) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Creates an `UnmanagedBitCol` of `len` rows initialized to `val` in `O(len / 64)` time.
    pub fn try_from_elem_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        val: bool,
        len: usize,
    ) -> Result<Self, AllocFailure> {
        let len_u32 = u32::try_from(len).map_err(|_| AllocFailure::CapacityOverflow {
            what: BIT_COL_WHAT,
            len: 0,
            additional: len,
        })?;
        let word_count = len.div_ceil(64);
        let fill = if val { !0u64 } else { 0u64 };
        let mut words = UnmanagedVec::try_from_elem_in(alloc, fill, word_count)?;
        let rem = len & 63;
        if val && rem != 0 {
            if let Some(last) = words.last_mut() {
                *last = low_bits_mask(rem);
            }
        }
        Ok(Self { words, len: len_u32 })
    }

    /// [`UnmanagedBitCol::try_from_elem_in`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn from_elem_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, val: bool, len: usize) -> Self {
        match Self::try_from_elem_in(alloc, val, len) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.words.capacity().saturating_mul(64).min(u32::MAX as usize)
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        self.words.as_slice()
    }

    #[inline]
    pub(crate) fn words_mut(&mut self) -> &mut [u64] {
        self.words.as_mut_slice()
    }

    #[blaze::cost(amortized O(1))]
    #[inline]
    pub fn try_push<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        val: bool,
    ) -> Result<(), AllocFailure> {
        let Some(next_len) = self.len.checked_add(1) else {
            return Err(AllocFailure::CapacityOverflow {
                what: BIT_COL_WHAT,
                len: self.len as usize,
                additional: 1,
            });
        };
        let len = self.len as usize;
        let bit = len & 63;
        if bit == 0 {
            self.words.try_push(alloc, u64::from(val)).map_err(|r| r.why)?;
        } else if val {
            self.words[len >> 6] |= 1u64 << bit;
        }
        self.len = next_len;
        Ok(())
    }

    #[blaze::cost(amortized O(1))]
    #[track_caller]
    #[inline]
    pub fn push<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        val: bool,
    ) {
        if let Err(failure) = self.try_push(alloc, val) {
            fail_in(failure, alloc.alloc());
        }
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(#[blaze::consumes] &mut self) -> Option<bool> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let idx = self.len as usize;
        let word_idx = idx >> 6;
        let bit = idx & 63;
        let mask = 1u64 << bit;
        let val = (self.words[word_idx] & mask) != 0;
        if bit == 0 {
            self.words.pop();
        } else {
            self.words[word_idx] &= !mask;
        }
        Some(val)
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get(&self, i: usize) -> Option<bool> {
        bit_get_in(self.words.as_slice(), self.len as usize, i)
    }

    #[blaze::cost(O(1))]
    #[track_caller]
    #[inline]
    pub fn set(#[blaze::consumes] &mut self, i: usize, val: bool) {
        bit_set_in(self.words.as_mut_slice(), self.len as usize, i, val, "UnmanagedBitCol");
    }

    #[inline]
    pub fn clear(#[blaze::consumes] &mut self) {
        self.words.clear();
        self.len = 0;
    }

    #[inline]
    pub fn truncate(#[blaze::consumes] &mut self, new_len: usize) {
        if new_len >= self.len as usize {
            return;
        }
        let new_words = new_len.div_ceil(64);
        self.words.truncate(new_words);
        let rem = new_len & 63;
        if rem != 0 {
            self.words[new_words - 1] &= low_bits_mask(rem);
        }
        self.len = new_len as u32;
    }

    #[blaze::cost(O(n), space = O(1))]
    #[inline]
    pub fn count_ones(&self) -> usize {
        bit_count_ones_in(self.words.as_slice())
    }

    #[blaze::cost(O(n), space = O(1))]
    #[inline]
    pub fn count_zeros(&self) -> usize {
        self.len as usize - self.count_ones()
    }

    #[inline]
    pub fn iter_ones(&self) -> OnesIter<'_> {
        OnesIter { words: self.words.as_slice(), next_word: 0, current: 0 }
    }

    #[blaze::cost(O(n), space = O(1))]
    #[track_caller]
    #[inline]
    pub fn and_with(#[blaze::consumes] &mut self, other: &UnmanagedBitCol<'_>) {
        bit_and_in(
            self.words.as_mut_slice(),
            self.len as usize,
            other.words.as_slice(),
            other.len as usize,
            "UnmanagedBitCol",
        );
    }

    #[blaze::cost(O(n), space = O(1))]
    #[track_caller]
    #[inline]
    pub fn or_with(#[blaze::consumes] &mut self, other: &UnmanagedBitCol<'_>) {
        bit_or_in(
            self.words.as_mut_slice(),
            self.len as usize,
            other.words.as_slice(),
            other.len as usize,
            "UnmanagedBitCol",
        );
    }

    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, AllocFailure> {
        let words = self.words.try_clone_in(alloc)?;
        Ok(Self { words, len: self.len })
    }

    #[track_caller]
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self.try_clone_in(alloc) {
            Ok(copy) => copy,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Consumes the bit column and frees its single `u64` backing array in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.words.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for UnmanagedBitCol<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<UnmanagedBitCol<'_>> for UnmanagedBitCol<'_> {
    #[inline]
    fn eq(&self, other: &UnmanagedBitCol<'_>) -> bool {
        self.len == other.len && self.words.as_slice() == other.words.as_slice()
    }
}

impl Eq for UnmanagedBitCol<'_> {}

impl fmt::Debug for UnmanagedBitCol<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnmanagedBitCol")
            .field("len", &self.len)
            .field("ones", &self.count_ones())
            .finish()
    }
}

/// Branded, zero-stored-allocator bump-arena bit-packed `bool` column (**24 bytes**).
pub struct FrameBitCol<'a> {
    words: FrameVec<'a, u64>,
    len: u32,
}

impl<'a> FrameBitCol<'a> {
    #[inline]
    pub const fn new() -> Self {
        Self { words: FrameVec::new(), len: 0 }
    }

    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        bits: usize,
    ) -> Result<Self, AllocFailure> {
        if bits > u32::MAX as usize {
            return Err(AllocFailure::CapacityOverflow {
                what: BIT_COL_WHAT,
                len: 0,
                additional: bits,
            });
        }
        let words = FrameVec::try_with_capacity_in(arena, bits.div_ceil(64))?;
        Ok(Self { words, len: 0 })
    }

    #[track_caller]
    #[inline]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'a, A>, bits: usize) -> Self {
        match Self::try_with_capacity_in(arena, bits) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    pub fn try_from_elem_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        val: bool,
        len: usize,
    ) -> Result<Self, AllocFailure> {
        let len_u32 = u32::try_from(len).map_err(|_| AllocFailure::CapacityOverflow {
            what: BIT_COL_WHAT,
            len: 0,
            additional: len,
        })?;
        let word_count = len.div_ceil(64);
        let fill = if val { !0u64 } else { 0u64 };
        let mut words = FrameVec::try_from_elem_in(arena, fill, word_count)?;
        let rem = len & 63;
        if val && rem != 0 {
            if let Some(last) = words.last_mut() {
                *last = low_bits_mask(rem);
            }
        }
        Ok(Self { words, len: len_u32 })
    }

    #[track_caller]
    #[inline]
    pub fn from_elem_in<A: Allocator>(arena: &BrandedBump<'a, A>, val: bool, len: usize) -> Self {
        match Self::try_from_elem_in(arena, val, len) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.words.capacity().saturating_mul(64).min(u32::MAX as usize)
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        self.words.as_slice()
    }

    #[inline]
    pub(crate) fn words_mut(&mut self) -> &mut [u64] {
        self.words.as_mut_slice()
    }

    #[blaze::cost(amortized O(1))]
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        val: bool,
    ) -> Result<(), AllocFailure> {
        let Some(next_len) = self.len.checked_add(1) else {
            return Err(AllocFailure::CapacityOverflow {
                what: BIT_COL_WHAT,
                len: self.len as usize,
                additional: 1,
            });
        };
        let len = self.len as usize;
        let bit = len & 63;
        if bit == 0 {
            self.words.try_push(arena, u64::from(val)).map_err(|r| r.why)?;
        } else if val {
            self.words[len >> 6] |= 1u64 << bit;
        }
        self.len = next_len;
        Ok(())
    }

    #[blaze::cost(amortized O(1))]
    #[track_caller]
    #[inline]
    pub fn push<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, val: bool) {
        if let Err(failure) = self.try_push(arena, val) {
            fail_in(failure, arena.inner());
        }
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(&mut self) -> Option<bool> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let idx = self.len as usize;
        let word_idx = idx >> 6;
        let bit = idx & 63;
        let mask = 1u64 << bit;
        let val = (self.words[word_idx] & mask) != 0;
        if bit == 0 {
            self.words.pop();
        } else {
            self.words[word_idx] &= !mask;
        }
        Some(val)
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get(&self, i: usize) -> Option<bool> {
        bit_get_in(self.words.as_slice(), self.len as usize, i)
    }

    #[blaze::cost(O(1))]
    #[track_caller]
    #[inline]
    pub fn set(&mut self, i: usize, val: bool) {
        bit_set_in(self.words.as_mut_slice(), self.len as usize, i, val, "FrameBitCol");
    }

    #[inline]
    pub fn clear(&mut self) {
        self.words.clear();
        self.len = 0;
    }

    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len as usize {
            return;
        }
        let new_words = new_len.div_ceil(64);
        self.words.truncate(new_words);
        let rem = new_len & 63;
        if rem != 0 {
            self.words[new_words - 1] &= low_bits_mask(rem);
        }
        self.len = new_len as u32;
    }

    #[blaze::cost(O(n), space = O(1))]
    #[inline]
    pub fn count_ones(&self) -> usize {
        bit_count_ones_in(self.words.as_slice())
    }

    #[blaze::cost(O(n), space = O(1))]
    #[inline]
    pub fn count_zeros(&self) -> usize {
        self.len as usize - self.count_ones()
    }

    #[inline]
    pub fn iter_ones(&self) -> OnesIter<'_> {
        OnesIter { words: self.words.as_slice(), next_word: 0, current: 0 }
    }

    #[blaze::cost(O(n), space = O(1))]
    #[track_caller]
    #[inline]
    pub fn and_with(&mut self, other: &FrameBitCol<'_>) {
        bit_and_in(
            self.words.as_mut_slice(),
            self.len as usize,
            other.words.as_slice(),
            other.len as usize,
            "FrameBitCol",
        );
    }

    #[blaze::cost(O(n), space = O(1))]
    #[track_caller]
    #[inline]
    pub fn or_with(&mut self, other: &FrameBitCol<'_>) {
        bit_or_in(
            self.words.as_mut_slice(),
            self.len as usize,
            other.words.as_slice(),
            other.len as usize,
            "FrameBitCol",
        );
    }
}

impl Default for FrameBitCol<'_> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl PartialEq<FrameBitCol<'_>> for FrameBitCol<'_> {
    #[inline]
    fn eq(&self, other: &FrameBitCol<'_>) -> bool {
        self.len == other.len && self.words.as_slice() == other.words.as_slice()
    }
}

impl Eq for FrameBitCol<'_> {}

impl fmt::Debug for FrameBitCol<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameBitCol")
            .field("len", &self.len)
            .field("ones", &self.count_ones())
            .finish()
    }
}

/// Branded, linear, zero-stored-allocator 1/2/4-bit packed tag column (**24 bytes**).
///
/// Packs `BITS` (`1`, `2`, or `4`) bits per row into a single [`UnmanagedVec<'id, u64>`].
/// Consume via [`UnmanagedSmallTagCol::free`] or [`DropWith::drop_with`] with
/// `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct UnmanagedSmallTagCol<'id, const BITS: u32> {
    words: UnmanagedVec<'id, u64>,
    len: u32,
}

impl<'id, const BITS: u32> UnmanagedSmallTagCol<'id, BITS> {
    const VALID_BITS: () = assert!(
        BITS == 1 || BITS == 2 || BITS == 4,
        "UnmanagedSmallTagCol: BITS must be 1, 2, or 4"
    );

    pub const TAGS_PER_WORD: usize = {
        let () = Self::VALID_BITS;
        (64 / BITS) as usize
    };

    pub const MAX_TAG: u8 = {
        let () = Self::VALID_BITS;
        (1u8 << BITS) - 1
    };

    const TAG_MASK: u64 = {
        let () = Self::VALID_BITS;
        (1u64 << BITS) - 1
    };

    const SHIFT_PER_WORD: u32 = Self::TAGS_PER_WORD.trailing_zeros();
    const INDEX_MASK: usize = Self::TAGS_PER_WORD - 1;

    #[inline]
    pub const fn new() -> Self {
        let () = Self::VALID_BITS;
        Self { words: UnmanagedVec::new(), len: 0 }
    }

    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        tags: usize,
    ) -> Result<Self, AllocFailure> {
        let () = Self::VALID_BITS;
        if tags > u32::MAX as usize {
            return Err(AllocFailure::CapacityOverflow {
                what: SMALL_TAG_COL_WHAT,
                len: 0,
                additional: tags,
            });
        }
        let words = UnmanagedVec::try_with_capacity_in(alloc, tags.div_ceil(Self::TAGS_PER_WORD))?;
        Ok(Self { words, len: 0 })
    }

    #[track_caller]
    #[inline]
    pub fn with_capacity_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, tags: usize) -> Self {
        match Self::try_with_capacity_in(alloc, tags) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.words.capacity().saturating_mul(Self::TAGS_PER_WORD).min(u32::MAX as usize)
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        self.words.as_slice()
    }

    #[blaze::cost(amortized O(1))]
    #[track_caller]
    #[inline]
    pub fn try_push<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        tag: u8,
    ) -> Result<(), AllocFailure> {
        let () = Self::VALID_BITS;
        assert!(
            tag <= Self::MAX_TAG,
            "UnmanagedSmallTagCol<{BITS}>::push: tag {tag} out of range 0..={}",
            Self::MAX_TAG
        );
        let Some(next_len) = self.len.checked_add(1) else {
            return Err(AllocFailure::CapacityOverflow {
                what: SMALL_TAG_COL_WHAT,
                len: self.len as usize,
                additional: 1,
            });
        };
        let len = self.len as usize;
        let lane = len & Self::INDEX_MASK;
        if lane == 0 {
            self.words.try_push(alloc, u64::from(tag)).map_err(|r| r.why)?;
        } else {
            let word_idx = len >> Self::SHIFT_PER_WORD;
            let shift = (lane as u32) * BITS;
            self.words[word_idx] |= u64::from(tag) << shift;
        }
        self.len = next_len;
        Ok(())
    }

    #[blaze::cost(amortized O(1))]
    #[track_caller]
    #[inline]
    pub fn push<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        tag: u8,
    ) {
        if let Err(failure) = self.try_push(alloc, tag) {
            fail_in(failure, alloc.alloc());
        }
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(#[blaze::consumes] &mut self) -> Option<u8> {
        let () = Self::VALID_BITS;
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let idx = self.len as usize;
        let word_idx = idx >> Self::SHIFT_PER_WORD;
        let lane = idx & Self::INDEX_MASK;
        let shift = (lane as u32) * BITS;
        let val = ((self.words[word_idx] >> shift) & Self::TAG_MASK) as u8;
        if lane == 0 {
            self.words.pop();
        } else {
            self.words[word_idx] &= !(Self::TAG_MASK << shift);
        }
        Some(val)
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get(&self, i: usize) -> Option<u8> {
        let () = Self::VALID_BITS;
        if i >= self.len as usize {
            return None;
        }
        let word_idx = i >> Self::SHIFT_PER_WORD;
        let shift = ((i & Self::INDEX_MASK) as u32) * BITS;
        Some(((self.words[word_idx] >> shift) & Self::TAG_MASK) as u8)
    }

    #[blaze::cost(O(1))]
    #[track_caller]
    #[inline]
    pub fn set(#[blaze::consumes] &mut self, i: usize, tag: u8) {
        let () = Self::VALID_BITS;
        assert!(
            i < self.len as usize,
            "UnmanagedSmallTagCol<{BITS}>::set: index {i} out of bounds for len {}",
            self.len
        );
        assert!(
            tag <= Self::MAX_TAG,
            "UnmanagedSmallTagCol<{BITS}>::set: tag {tag} out of range 0..={}",
            Self::MAX_TAG
        );
        let word_idx = i >> Self::SHIFT_PER_WORD;
        let shift = ((i & Self::INDEX_MASK) as u32) * BITS;
        let word = &mut self.words[word_idx];
        *word = (*word & !(Self::TAG_MASK << shift)) | (u64::from(tag) << shift);
    }

    #[inline]
    pub fn clear(#[blaze::consumes] &mut self) {
        self.words.clear();
        self.len = 0;
    }

    #[inline]
    pub fn truncate(#[blaze::consumes] &mut self, new_len: usize) {
        let () = Self::VALID_BITS;
        if new_len >= self.len as usize {
            return;
        }
        let new_words = new_len.div_ceil(Self::TAGS_PER_WORD);
        self.words.truncate(new_words);
        let rem_lanes = new_len & Self::INDEX_MASK;
        if rem_lanes != 0 {
            let rem_bits = rem_lanes * (BITS as usize);
            self.words[new_words - 1] &= low_bits_mask(rem_bits);
        }
        self.len = new_len as u32;
    }

    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, AllocFailure> {
        let () = Self::VALID_BITS;
        let words = self.words.try_clone_in(alloc)?;
        Ok(Self { words, len: self.len })
    }

    #[track_caller]
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self.try_clone_in(alloc) {
            Ok(copy) => copy,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.words.free(alloc);
    }
}

impl<'a, 'id, const BITS: u32, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedSmallTagCol<'id, BITS>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<const BITS: u32> PartialEq<UnmanagedSmallTagCol<'_, BITS>>
    for UnmanagedSmallTagCol<'_, BITS>
{
    #[inline]
    fn eq(&self, other: &UnmanagedSmallTagCol<'_, BITS>) -> bool {
        self.len == other.len && self.words.as_slice() == other.words.as_slice()
    }
}

impl<const BITS: u32> Eq for UnmanagedSmallTagCol<'_, BITS> {}

impl<const BITS: u32> fmt::Debug for UnmanagedSmallTagCol<'_, BITS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnmanagedSmallTagCol")
            .field("bits", &BITS)
            .field("len", &self.len)
            .finish()
    }
}

/// Branded, zero-stored-allocator bump-arena 1/2/4-bit packed tag column (**24 bytes**).
pub struct FrameSmallTagCol<'a, const BITS: u32> {
    words: FrameVec<'a, u64>,
    len: u32,
}

impl<'a, const BITS: u32> FrameSmallTagCol<'a, BITS> {
    const VALID_BITS: () = assert!(
        BITS == 1 || BITS == 2 || BITS == 4,
        "FrameSmallTagCol: BITS must be 1, 2, or 4"
    );

    pub const TAGS_PER_WORD: usize = {
        let () = Self::VALID_BITS;
        (64 / BITS) as usize
    };

    pub const MAX_TAG: u8 = {
        let () = Self::VALID_BITS;
        (1u8 << BITS) - 1
    };

    const TAG_MASK: u64 = {
        let () = Self::VALID_BITS;
        (1u64 << BITS) - 1
    };

    const SHIFT_PER_WORD: u32 = Self::TAGS_PER_WORD.trailing_zeros();
    const INDEX_MASK: usize = Self::TAGS_PER_WORD - 1;

    #[inline]
    pub const fn new() -> Self {
        let () = Self::VALID_BITS;
        Self { words: FrameVec::new(), len: 0 }
    }

    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        tags: usize,
    ) -> Result<Self, AllocFailure> {
        let () = Self::VALID_BITS;
        if tags > u32::MAX as usize {
            return Err(AllocFailure::CapacityOverflow {
                what: SMALL_TAG_COL_WHAT,
                len: 0,
                additional: tags,
            });
        }
        let words = FrameVec::try_with_capacity_in(arena, tags.div_ceil(Self::TAGS_PER_WORD))?;
        Ok(Self { words, len: 0 })
    }

    #[track_caller]
    #[inline]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'a, A>, tags: usize) -> Self {
        match Self::try_with_capacity_in(arena, tags) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.words.capacity().saturating_mul(Self::TAGS_PER_WORD).min(u32::MAX as usize)
    }

    #[inline]
    pub fn words(&self) -> &[u64] {
        self.words.as_slice()
    }

    #[blaze::cost(amortized O(1))]
    #[track_caller]
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        tag: u8,
    ) -> Result<(), AllocFailure> {
        let () = Self::VALID_BITS;
        assert!(
            tag <= Self::MAX_TAG,
            "FrameSmallTagCol<{BITS}>::push: tag {tag} out of range 0..={}",
            Self::MAX_TAG
        );
        let Some(next_len) = self.len.checked_add(1) else {
            return Err(AllocFailure::CapacityOverflow {
                what: SMALL_TAG_COL_WHAT,
                len: self.len as usize,
                additional: 1,
            });
        };
        let len = self.len as usize;
        let lane = len & Self::INDEX_MASK;
        if lane == 0 {
            self.words.try_push(arena, u64::from(tag)).map_err(|r| r.why)?;
        } else {
            let word_idx = len >> Self::SHIFT_PER_WORD;
            let shift = (lane as u32) * BITS;
            self.words[word_idx] |= u64::from(tag) << shift;
        }
        self.len = next_len;
        Ok(())
    }

    #[blaze::cost(amortized O(1))]
    #[track_caller]
    #[inline]
    pub fn push<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, tag: u8) {
        if let Err(failure) = self.try_push(arena, tag) {
            fail_in(failure, arena.inner());
        }
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(&mut self) -> Option<u8> {
        let () = Self::VALID_BITS;
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        let idx = self.len as usize;
        let word_idx = idx >> Self::SHIFT_PER_WORD;
        let lane = idx & Self::INDEX_MASK;
        let shift = (lane as u32) * BITS;
        let val = ((self.words[word_idx] >> shift) & Self::TAG_MASK) as u8;
        if lane == 0 {
            self.words.pop();
        } else {
            self.words[word_idx] &= !(Self::TAG_MASK << shift);
        }
        Some(val)
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get(&self, i: usize) -> Option<u8> {
        let () = Self::VALID_BITS;
        if i >= self.len as usize {
            return None;
        }
        let word_idx = i >> Self::SHIFT_PER_WORD;
        let shift = ((i & Self::INDEX_MASK) as u32) * BITS;
        Some(((self.words[word_idx] >> shift) & Self::TAG_MASK) as u8)
    }

    #[blaze::cost(O(1))]
    #[track_caller]
    #[inline]
    pub fn set(&mut self, i: usize, tag: u8) {
        let () = Self::VALID_BITS;
        assert!(
            i < self.len as usize,
            "FrameSmallTagCol<{BITS}>::set: index {i} out of bounds for len {}",
            self.len
        );
        assert!(
            tag <= Self::MAX_TAG,
            "FrameSmallTagCol<{BITS}>::set: tag {tag} out of range 0..={}",
            Self::MAX_TAG
        );
        let word_idx = i >> Self::SHIFT_PER_WORD;
        let shift = ((i & Self::INDEX_MASK) as u32) * BITS;
        let word = &mut self.words[word_idx];
        *word = (*word & !(Self::TAG_MASK << shift)) | (u64::from(tag) << shift);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.words.clear();
        self.len = 0;
    }

    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        let () = Self::VALID_BITS;
        if new_len >= self.len as usize {
            return;
        }
        let new_words = new_len.div_ceil(Self::TAGS_PER_WORD);
        self.words.truncate(new_words);
        let rem_lanes = new_len & Self::INDEX_MASK;
        if rem_lanes != 0 {
            let rem_bits = rem_lanes * (BITS as usize);
            self.words[new_words - 1] &= low_bits_mask(rem_bits);
        }
        self.len = new_len as u32;
    }
}

impl<const BITS: u32> Default for FrameSmallTagCol<'_, BITS> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<const BITS: u32> PartialEq<FrameSmallTagCol<'_, BITS>> for FrameSmallTagCol<'_, BITS> {
    #[inline]
    fn eq(&self, other: &FrameSmallTagCol<'_, BITS>) -> bool {
        self.len == other.len && self.words.as_slice() == other.words.as_slice()
    }
}

impl<const BITS: u32> Eq for FrameSmallTagCol<'_, BITS> {}

impl<const BITS: u32> fmt::Debug for FrameSmallTagCol<'_, BITS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameSmallTagCol")
            .field("bits", &BITS)
            .field("len", &self.len)
            .finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<UnmanagedBitCol<'_>>() == 24);
    assert!(size_of::<Option<UnmanagedBitCol<'_>>>() == 24);
    assert!(size_of::<FrameBitCol<'_>>() == 24);
    assert!(size_of::<Option<FrameBitCol<'_>>>() == 24);
    assert!(size_of::<UnmanagedSmallTagCol<'_, 2>>() == 24);
    assert!(size_of::<Option<UnmanagedSmallTagCol<'_, 2>>>() == 24);
    assert!(size_of::<FrameSmallTagCol<'_, 2>>() == 24);
    assert!(size_of::<Option<FrameSmallTagCol<'_, 2>>>() == 24);
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LinearGuard, Vec, testing, with_brand};

    #[test]
    fn bit_col_word_boundaries_push_get_set_pop_truncate_clear() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            for &n in &[0usize, 1, 63, 64, 65, 127, 128, 129, 1000] {
                let mut col = UnmanagedBitCol::with_capacity_in(&alloc, n);
                assert!(col.is_empty());
                assert_eq!(col.len(), 0);
                assert_eq!(col.get(0), None);
                assert_eq!(col.pop(), None);

                let mut expected = Vec::with_capacity_in(n, base);
                for i in 0..n {
                    let v = (i % 3 == 0) || (i % 7 == 1);
                    col.push(&alloc, v);
                    expected.push(v);
                }
                assert_eq!(col.len(), n);
                assert_eq!(col.is_empty(), n == 0);
                assert_eq!(col.words().len(), n.div_ceil(64));

                for i in 0..n {
                    assert_eq!(col.get(i), Some(expected[i]), "n={n}, i={i}");
                }
                assert_eq!(col.get(n), None);

                for i in (0..n).step_by(5) {
                    expected[i] = !expected[i];
                    col.set(i, expected[i]);
                }
                for i in 0..n {
                    assert_eq!(col.get(i), Some(expected[i]), "after set: n={n}, i={i}");
                }

                let mut oracle_ones = Vec::new_in(base);
                for (i, &b) in expected.iter().enumerate() {
                    if b {
                        oracle_ones.push(i);
                    }
                }
                assert_eq!(col.count_ones(), oracle_ones.len(), "n={n}");
                assert_eq!(col.count_zeros(), n - oracle_ones.len(), "n={n}");
                let mut got_ones = Vec::new_in(base);
                for idx in col.iter_ones() {
                    got_ones.push(idx);
                }
                assert_eq!(got_ones.as_slice(), oracle_ones.as_slice(), "iter_ones n={n}");

                let cut = n / 2;
                col.truncate(cut);
                expected.truncate(cut);
                assert_eq!(col.len(), cut);
                let expected_ones = expected.iter().filter(|&&b| b).count();
                assert_eq!(col.count_ones(), expected_ones, "after truncate n={n} -> {cut}");
                assert_eq!(col.count_zeros(), cut - expected_ones);
                for idx in col.iter_ones() {
                    assert!(idx < cut, "leaked high bit {idx} >= {cut}");
                    assert!(expected[idx]);
                }

                while let Some(v) = col.pop() {
                    let exp = expected.pop().unwrap();
                    assert_eq!(v, exp);
                    let rem_ones = expected.iter().filter(|&&b| b).count();
                    assert_eq!(col.count_ones(), rem_ones);
                }
                assert!(col.is_empty());
                assert_eq!(col.words().len(), 0);
                assert_eq!(col.count_ones(), 0);

                col.push(&alloc, true);
                col.push(&alloc, false);
                col.clear();
                assert!(col.is_empty());
                assert_eq!(col.words().len(), 0);
                assert_eq!(col.count_ones(), 0);
                col.free(&alloc);
            }
        });
    }

    #[test]
    fn bit_col_from_elem_in_tail_mask_invariant() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            for &n in &[0usize, 1, 63, 64, 65, 127, 128, 129, 1000] {
                let all_true = UnmanagedBitCol::from_elem_in(&alloc, true, n);
                assert_eq!(all_true.len(), n);
                assert_eq!(all_true.count_ones(), n, "from_elem_in(true, {n}) leaked high bits");
                assert_eq!(all_true.count_zeros(), 0);
                let mut count = 0usize;
                for (expected_idx, actual_idx) in all_true.iter_ones().enumerate() {
                    assert_eq!(actual_idx, expected_idx);
                    count += 1;
                }
                assert_eq!(count, n);
                all_true.free(&alloc);

                let all_false = UnmanagedBitCol::from_elem_in(&alloc, false, n);
                assert_eq!(all_false.len(), n);
                assert_eq!(all_false.count_ones(), 0);
                assert_eq!(all_false.count_zeros(), n);
                assert_eq!(all_false.iter_ones().next(), None);
                all_false.free(&alloc);
            }

            let c65 = UnmanagedBitCol::from_elem_in(&alloc, true, 65);
            assert_eq!(c65.words(), &[!0u64, 1u64]);
            assert_eq!(c65.count_ones(), 65);
            c65.free(&alloc);
        });
    }

    #[test]
    fn bit_col_and_or_with() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            let n = 195usize;
            let mut a = UnmanagedBitCol::with_capacity_in(&alloc, n);
            let mut b = UnmanagedBitCol::with_capacity_in(&alloc, n);
            for i in 0..n {
                a.push(&alloc, i % 2 == 0);
                b.push(&alloc, i % 3 == 0);
            }

            let mut anded = a.clone_in(&alloc);
            anded.and_with(&b);
            for i in 0..n {
                assert_eq!(anded.get(i), Some(i % 6 == 0), "and at {i}");
            }
            assert_eq!(anded.count_ones(), (0..n).filter(|i| i % 6 == 0).count());
            anded.free(&alloc);

            let mut ored = a.clone_in(&alloc);
            ored.or_with(&b);
            for i in 0..n {
                assert_eq!(ored.get(i), Some(i % 2 == 0 || i % 3 == 0), "or at {i}");
            }
            assert_eq!(ored.count_ones(), (0..n).filter(|i| i % 2 == 0 || i % 3 == 0).count());
            ored.free(&alloc);
            a.free(&alloc);
            b.free(&alloc);
        });
    }

    #[test]
    #[should_panic(expected = "length mismatch")]
    fn bit_col_and_with_panics_on_length_mismatch() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            let mut a = LinearGuard::new(UnmanagedBitCol::from_elem_in(&alloc, true, 64), |c| c.free(&alloc));
            let b = LinearGuard::new(UnmanagedBitCol::from_elem_in(&alloc, true, 65), |c| c.free(&alloc));
            a.and_with(&b);
        });
    }

    #[test]
    #[should_panic(expected = "length mismatch")]
    fn bit_col_or_with_panics_on_length_mismatch() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            let mut a = LinearGuard::new(UnmanagedBitCol::from_elem_in(&alloc, false, 64), |c| c.free(&alloc));
            let b = LinearGuard::new(UnmanagedBitCol::from_elem_in(&alloc, false, 65), |c| c.free(&alloc));
            a.or_with(&b);
        });
    }

    #[test]
    fn bit_col_iter_ones_sparse_across_zero_words() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            let mut col = UnmanagedBitCol::from_elem_in(&alloc, false, 1000);
            let targets = [0usize, 1, 63, 64, 65, 255, 256, 513, 999];
            for &idx in &targets {
                col.set(idx, true);
            }
            let mut got = Vec::new_in(base);
            for idx in col.iter_ones() {
                got.push(idx);
            }
            assert_eq!(got.as_slice(), &targets);
            assert_eq!(col.count_ones(), targets.len());
            assert_eq!(col.count_zeros(), 1000 - targets.len());
            col.free(&alloc);
        });
    }

    #[test]
    fn small_tag_col_1_2_4_round_trips_across_word_boundaries() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);

            let mut c1 = UnmanagedSmallTagCol::<1>::new();
            for i in 0..200usize {
                c1.push(&alloc, (i & 1) as u8);
            }
            assert_eq!(c1.words().len(), 200usize.div_ceil(64));
            for i in 0..200usize {
                assert_eq!(c1.get(i), Some((i & 1) as u8));
            }
            c1.free(&alloc);

            for &n in &[0usize, 1, 31, 32, 33, 63, 64, 65, 300] {
                let mut c2 = UnmanagedSmallTagCol::<2>::with_capacity_in(&alloc, n);
                for i in 0..n {
                    c2.push(&alloc, (i % 4) as u8);
                }
                assert_eq!(c2.len(), n);
                assert_eq!(c2.words().len(), n.div_ceil(32));
                for i in 0..n {
                    assert_eq!(c2.get(i), Some((i % 4) as u8), "2-bit n={n} i={i}");
                }
                assert_eq!(c2.get(n), None);

                for i in 0..n {
                    c2.set(i, 3 - (i % 4) as u8);
                }
                for i in 0..n {
                    assert_eq!(c2.get(i), Some(3 - (i % 4) as u8), "2-bit set n={n} i={i}");
                }

                let cut = n / 2;
                c2.truncate(cut);
                assert_eq!(c2.len(), cut);
                c2.push(&alloc, 0);
                c2.push(&alloc, 2);
                assert_eq!(c2.get(cut), Some(0));
                assert_eq!(c2.get(cut + 1), Some(2));
                assert_eq!(c2.pop(), Some(2));
                assert_eq!(c2.pop(), Some(0));

                c2.clear();
                assert!(c2.is_empty());
                c2.free(&alloc);
            }

            for &n in &[0usize, 1, 15, 16, 17, 31, 32, 33, 300] {
                let mut c4 = UnmanagedSmallTagCol::<4>::with_capacity_in(&alloc, n);
                for i in 0..n {
                    c4.push(&alloc, (i % 16) as u8);
                }
                assert_eq!(c4.len(), n);
                assert_eq!(c4.words().len(), n.div_ceil(16));
                for i in 0..n {
                    assert_eq!(c4.get(i), Some((i % 16) as u8), "4-bit n={n} i={i}");
                }
                assert_eq!(c4.get(n), None);

                for i in 0..n {
                    c4.set(i, (15 - (i % 16)) as u8);
                }
                for i in 0..n {
                    assert_eq!(c4.get(i), Some((15 - (i % 16)) as u8), "4-bit set n={n} i={i}");
                }

                if n > 0 {
                    let popped = c4.pop();
                    assert_eq!(popped, Some((15 - ((n - 1) % 16)) as u8));
                    c4.push(&alloc, 0);
                    assert_eq!(c4.get(n - 1), Some(0));
                }
                c4.free(&alloc);
            }
        });
    }

    #[test]
    #[should_panic(expected = "out of range")]
    fn small_tag_col_panics_on_tag_overflow() {
        let base = testing::heap().alloc();
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(base, brand);
            let mut c2 = LinearGuard::new(UnmanagedSmallTagCol::<2>::new(), |c| c.free(&alloc));
            c2.push(&alloc, 4);
        });
    }

    #[test]
    fn bit_col_and_small_tag_col_handle_allocation_failures() {
        let base = testing::heap().alloc();
        let events = testing::every_failure(&base, |raw_alloc| {
            with_brand(|brand| {
                let alloc = BrandedAlloc::new(raw_alloc, brand);
                let mut b = LinearGuard::new(
                    UnmanagedBitCol::try_from_elem_in(&alloc, true, 130)?,
                    |c| c.free(&alloc),
                );
                b.try_push(&alloc, false)?;
                b.try_push(&alloc, true)?;
                let copy = b.try_clone_in(&alloc)?;
                copy.free(&alloc);

                let mut t = LinearGuard::new(
                    UnmanagedSmallTagCol::<4>::try_with_capacity_in(&alloc, 33)?,
                    |c| c.free(&alloc),
                );
                for i in 0..40usize {
                    t.try_push(&alloc, (i % 16) as u8)?;
                }
                let tcopy = t.try_clone_in(&alloc)?;
                tcopy.free(&alloc);
                Ok::<_, AllocFailure>(())
            })
        })
        .expect("every allocation failure handled cleanly with zero leaks");
        assert!(events > 0);
    }
}
