//! [`UnmanagedBitCol`] packs one boolean per bit into branded storage.
//! Logical reads ignore padding in the last word because [`crate::BitColViewMut`]
//! permits raw word writes.

#[cfg(target_pointer_width = "64")]
use core::mem::size_of;
use core::{alloc::Allocator, fmt, iter::FusedIterator};

use crate::{
    blaze_int::idx,
    brand::{BrandedAlloc, DropWith},
    cap::BrandedVecIdx,
    error::{AllocFailure, fail_in},
};

const BIT_COL_WHAT: &str = "BitCol";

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
    Some(((*words.get(i >> 6)? >> (i & 63)) & 1) != 0)
}

#[track_caller]
#[inline]
fn bit_set_in(words: &mut [u64], len: usize, i: usize, val: bool, who: &'static str) {
    assert!(i < len, "{who}::set: index {i} out of bounds for len {len}");
    if let Some(word) = words.get_mut(i >> 6) {
        let mask = 1u64 << (i & 63);
        if val {
            *word |= mask;
        } else {
            *word &= !mask;
        }
    }
}

#[inline]
pub(crate) const fn tail_mask(len: usize) -> u64 {
    let rem = len & 63;
    if rem == 0 { u64::MAX } else { low_bits_mask(rem) }
}

#[inline]
pub(crate) fn masked_words(words: &[u64], len: usize) -> impl Iterator<Item = u64> + '_ {
    let full = len / 64;
    let tail = words.get(full).filter(|_| len & 63 != 0).map(|word| word & tail_mask(len));
    words.iter().take(full).copied().chain(tail)
}

#[inline]
pub(crate) fn bit_count_ones_in(words: &[u64], len: usize) -> usize {
    masked_words(words, len).map(|word| idx(word.count_ones())).sum()
}

#[inline]
pub(crate) fn bit_eq(a: &[u64], b: &[u64], len: usize) -> bool {
    masked_words(a, len).eq(masked_words(b, len))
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

/// Iterator over the ascending indices of set bits in an [`UnmanagedBitCol`].
///
/// Advances directly from one set bit to the next using `trailing_zeros` and `word &= word - 1`,
/// skipping empty 64-bit words in a single branch.
#[derive(Clone, Debug)]
pub struct OnesIter<'a> {
    words: &'a [u64],
    tail_mask: u64,
    next_word: usize,
    current: u64,
}

impl Iterator for OnesIter<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.current == 0 {
            self.current = *self.words.get(self.next_word)?;
            self.next_word += 1;
            if self.next_word == self.words.len() {
                self.current &= self.tail_mask;
            }
        }
        let tz = idx(self.current.trailing_zeros());
        self.current &= self.current - 1;
        Some(((self.next_word - 1) << 6) | tz)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let lower = idx(self.current.count_ones());
        let rem_words = self.words.len() - self.next_word;
        let upper = lower.saturating_add(rem_words.saturating_mul(64));
        (lower, Some(upper))
    }
}

impl FusedIterator for OnesIter<'_> {}

/// Branded, linear, zero-stored-allocator bit-packed `bool` column (**24 bytes**).
///
/// Packs 1 bit per row into a single [`BrandedVecIdx<'id, u64, u32>`] (8x smaller than `Vec<bool>`),
/// ignoring unused high bits in the final partial word. Consume via
/// [`UnmanagedBitCol::free`] or [`DropWith::drop_with`] with `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct UnmanagedBitCol<'id> {
    words: BrandedVecIdx<'id, u64, u32>,
    len: u32,
}

impl<'id> UnmanagedBitCol<'id> {
    /// Creates an empty column with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { words: BrandedVecIdx::new(), len: 0 }
    }

    /// Creates an empty column with room for at least `bits` rows.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        bits: usize,
    ) -> Result<Self, AllocFailure> {
        if bits > idx(u32::MAX) {
            return Err(AllocFailure::CapacityOverflow {
                what: BIT_COL_WHAT,
                len: 0,
                additional: bits,
            });
        }
        let words = BrandedVecIdx::<u64, u32>::try_with_capacity_in(alloc, crate::raw::groups_for(bits, 64))?;
        Ok(Self { words, len: 0 })
    }

    /// [`Self::try_with_capacity_in`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    #[inline]
    pub fn with_capacity_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, bits: usize) -> Self {
        match Self::try_with_capacity_in(alloc, bits) {
            Ok(col) => col,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Creates a column of `len` rows initialized to `val` in `O(len / 64)` time.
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
        let word_count = crate::raw::groups_for(len, 64);
        let fill = if val { !0u64 } else { 0u64 };
        let mut words = BrandedVecIdx::<u64, u32>::try_from_elem_in(alloc, fill, word_count)?;
        let rem = len & 63;
        if val && rem != 0 {
            if let Some(last) = words.last_mut() {
                *last = low_bits_mask(rem);
            }
        }
        Ok(Self { words, len: len_u32 })
    }

    /// [`Self::try_from_elem_in`], panicking with [`AllocFailure`] on overflow/OOM.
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
        idx(self.len)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.words.capacity().saturating_mul(64).min(idx(u32::MAX))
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
                len: idx(self.len),
                additional: 1,
            });
        };
        let len = idx(self.len);
        let bit = len & 63;
        if let Some(word) = self.words.as_mut_slice().get_mut(len >> 6) {
            *word = (*word & low_bits_mask(bit)) | (u64::from(val) << bit);
        } else {
            self.words.try_push(alloc, u64::from(val)).map_err(|r| r.why)?;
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
        let next_len = self.len.checked_sub(1)?;
        let bit = next_len & 63;
        let mask = 1u64 << bit;
        let word = self.words.as_mut_slice().last_mut()?;
        let val = (*word & mask) != 0;
        if bit == 0 {
            self.words.pop();
        } else {
            *word &= !mask;
        }
        self.len = next_len;
        Some(val)
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get(&self, i: usize) -> Option<bool> {
        bit_get_in(self.words.as_slice(), idx(self.len), i)
    }

    #[blaze::cost(O(1))]
    #[track_caller]
    #[inline]
    pub fn set(#[blaze::consumes] &mut self, i: usize, val: bool) {
        bit_set_in(self.words.as_mut_slice(), idx(self.len), i, val, "UnmanagedBitCol");
    }

    #[inline]
    pub fn clear(#[blaze::consumes] &mut self) {
        self.words.clear();
        self.len = 0;
    }

    #[inline]
    pub fn truncate(#[blaze::consumes] &mut self, new_len: usize) {
        if new_len >= idx(self.len) {
            return;
        }
        let new_words = crate::raw::groups_for(new_len, 64);
        self.words.truncate(new_words);
        let rem = new_len & 63;
        if let Some(word) = self.words.as_mut_slice().last_mut().filter(|_| rem != 0) {
            *word &= low_bits_mask(rem);
        }
        self.len = crate::blaze_int::Cast::<usize, u32>::narrow_or_stop(new_len);
    }

    #[blaze::cost(O(n), space = O(1))]
    #[inline]
    pub fn count_ones(&self) -> usize {
        bit_count_ones_in(self.words.as_slice(), self.len())
    }

    #[blaze::cost(O(n), space = O(1))]
    #[inline]
    pub fn count_zeros(&self) -> usize {
        idx(self.len) - self.count_ones()
    }

    #[inline]
    pub fn iter_ones(&self) -> OnesIter<'_> {
        OnesIter { words: self.words.as_slice(), tail_mask: tail_mask(self.len()), next_word: 0, current: 0 }
    }

    #[blaze::cost(O(n), space = O(1))]
    #[track_caller]
    #[inline]
    pub fn and_with(#[blaze::consumes] &mut self, other: &UnmanagedBitCol<'_>) {
        bit_and_in(
            self.words.as_mut_slice(),
            idx(self.len),
            other.words.as_slice(),
            other.len(),
            "UnmanagedBitCol",
        );
    }

    #[blaze::cost(O(n), space = O(1))]
    #[track_caller]
    #[inline]
    pub fn or_with(#[blaze::consumes] &mut self, other: &UnmanagedBitCol<'_>) {
        bit_or_in(
            self.words.as_mut_slice(),
            idx(self.len),
            other.words.as_slice(),
            other.len(),
            "UnmanagedBitCol",
        );
    }
}

impl PartialEq<UnmanagedBitCol<'_>> for UnmanagedBitCol<'_> {
    #[inline]
    fn eq(&self, other: &UnmanagedBitCol<'_>) -> bool {
        self.len == other.len && bit_eq(self.words(), other.words(), self.len())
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

impl<'id> UnmanagedBitCol<'id> {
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

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<UnmanagedBitCol<'_>>() == 24);
    assert!(size_of::<Option<UnmanagedBitCol<'_>>>() == 24);
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Erased, LinearGuard, Vec, cap::SmallTagCol, testing};

    #[test]
    fn bit_col_word_boundaries_push_get_set_pop_truncate_clear() {
        let base = testing::heap().alloc();
        BrandedAlloc::scope(base, |alloc| {
            for &n in &[0usize, 1, 63, 64, 65, 127, 128, 129, 1000] {
                let mut col = UnmanagedBitCol::with_capacity_in(alloc, n);
                assert!(col.is_empty());
                assert_eq!(col.len(), 0);
                assert_eq!(col.get(0), None);
                assert_eq!(col.pop(), None);

                let mut expected = Vec::with_capacity_in(n, base);
                for i in 0..n {
                    let v = (i % 3 == 0) || (i % 7 == 1);
                    col.push(alloc, v);
                    expected.push(v);
                }
                assert_eq!(col.len(), n);
                assert_eq!(col.is_empty(), n == 0);
                assert_eq!(col.words().len(), (n + 63) / 64);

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

                col.push(alloc, true);
                col.push(alloc, false);
                col.clear();
                assert!(col.is_empty());
                assert_eq!(col.words().len(), 0);
                assert_eq!(col.count_ones(), 0);
                col.free(alloc);
            }
        });
    }

    #[test]
    fn bit_col_from_elem_in_tail_mask_invariant() {
        let base = testing::heap().alloc();
        BrandedAlloc::scope(base, |alloc| {
            for &n in &[0usize, 1, 63, 64, 65, 127, 128, 129, 1000] {
                let all_true = UnmanagedBitCol::from_elem_in(alloc, true, n);
                assert_eq!(all_true.len(), n);
                assert_eq!(all_true.count_ones(), n, "from_elem_in(true, {n}) leaked high bits");
                assert_eq!(all_true.count_zeros(), 0);
                let mut count = 0usize;
                for (expected_idx, actual_idx) in all_true.iter_ones().enumerate() {
                    assert_eq!(actual_idx, expected_idx);
                    count += 1;
                }
                assert_eq!(count, n);
                all_true.free(alloc);

                let all_false = UnmanagedBitCol::from_elem_in(alloc, false, n);
                assert_eq!(all_false.len(), n);
                assert_eq!(all_false.count_ones(), 0);
                assert_eq!(all_false.count_zeros(), n);
                assert_eq!(all_false.iter_ones().next(), None);
                all_false.free(alloc);
            }

            let c65 = UnmanagedBitCol::from_elem_in(alloc, true, 65);
            assert_eq!(c65.words(), &[!0u64, 1u64]);
            assert_eq!(c65.count_ones(), 65);
            c65.free(alloc);
        });
    }

    #[test]
    fn bit_col_and_or_with() {
        let base = testing::heap().alloc();
        BrandedAlloc::scope(base, |alloc| {
            let n = 195usize;
            let mut a = UnmanagedBitCol::with_capacity_in(alloc, n);
            let mut b = UnmanagedBitCol::with_capacity_in(alloc, n);
            for i in 0..n {
                a.push(alloc, i % 2 == 0);
                b.push(alloc, i % 3 == 0);
            }

            let mut anded = a.clone_in(alloc);
            anded.and_with(&b);
            for i in 0..n {
                assert_eq!(anded.get(i), Some(i % 6 == 0), "and at {i}");
            }
            assert_eq!(anded.count_ones(), (0..n).filter(|i| i % 6 == 0).count());
            anded.free(alloc);

            let mut ored = a.clone_in(alloc);
            ored.or_with(&b);
            for i in 0..n {
                assert_eq!(ored.get(i), Some(i % 2 == 0 || i % 3 == 0), "or at {i}");
            }
            assert_eq!(ored.count_ones(), (0..n).filter(|i| i % 2 == 0 || i % 3 == 0).count());
            ored.free(alloc);
            a.free(alloc);
            b.free(alloc);
        });
    }

    #[test]
    #[should_panic(expected = "length mismatch")]
    fn bit_col_and_with_panics_on_length_mismatch() {
        let base = testing::heap().alloc();
        BrandedAlloc::scope(base, |alloc| {
            let mut a = LinearGuard::new(UnmanagedBitCol::from_elem_in(alloc, true, 64), |c| c.free(alloc));
            let b = LinearGuard::new(UnmanagedBitCol::from_elem_in(alloc, true, 65), |c| c.free(alloc));
            a.and_with(&b);
        });
    }

    #[test]
    #[should_panic(expected = "length mismatch")]
    fn bit_col_or_with_panics_on_length_mismatch() {
        let base = testing::heap().alloc();
        BrandedAlloc::scope(base, |alloc| {
            let mut a = LinearGuard::new(UnmanagedBitCol::from_elem_in(alloc, false, 64), |c| c.free(alloc));
            let b = LinearGuard::new(UnmanagedBitCol::from_elem_in(alloc, false, 65), |c| c.free(alloc));
            a.or_with(&b);
        });
    }

    #[test]
    fn bit_col_iter_ones_sparse_across_zero_words() {
        let base = testing::heap().alloc();
        BrandedAlloc::scope(base, |alloc| {
            let mut col = UnmanagedBitCol::from_elem_in(alloc, false, 1000);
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
            col.free(alloc);
        });
    }

    #[test]
    fn small_tag_col_1_2_4_round_trips_across_word_boundaries() {
        let base = testing::heap().alloc();
        with alloc = base {
            let mut c1 = SmallTagCol::<1>::new();
            for i in 0..200usize {
                c1.push(u8::try_from(i & 1).unwrap());
            }
            assert_eq!(c1.words().len(), 4);
            for i in 0..200usize {
                assert_eq!(c1.get(i), Some(u8::try_from(i & 1).unwrap()));
            }
            c1.free();

            for &n in &[0usize, 1, 31, 32, 33, 63, 64, 65, 300] {
                let mut c2 = SmallTagCol::<2>::with_capacity(n);
                for i in 0..n {
                    c2.push(u8::try_from(i % 4).unwrap());
                }
                assert_eq!(c2.len(), n);
                assert_eq!(c2.words().len(), (n + 31) / 32);
                for i in 0..n {
                    assert_eq!(c2.get(i), Some(u8::try_from(i % 4).unwrap()), "2-bit n={n} i={i}");
                }
                assert_eq!(c2.get(n), None);

                for i in 0..n {
                    c2.set(i, 3 - u8::try_from(i % 4).unwrap());
                }
                for i in 0..n {
                    assert_eq!(c2.get(i), Some(3 - u8::try_from(i % 4).unwrap()), "2-bit set n={n} i={i}");
                }

                let cut = n / 2;
                c2.truncate(cut);
                assert_eq!(c2.len(), cut);
                c2.push(0);
                c2.push(2);
                assert_eq!(c2.get(cut), Some(0));
                assert_eq!(c2.get(cut + 1), Some(2));
                assert_eq!(c2.pop(), Some(2));
                assert_eq!(c2.pop(), Some(0));

                c2.clear();
                assert!(c2.is_empty());
                c2.free();
            }

            for &n in &[0usize, 1, 15, 16, 17, 31, 32, 33, 300] {
                let mut c4 = SmallTagCol::<4>::with_capacity(n);
                for i in 0..n {
                    c4.push(u8::try_from(i % 16).unwrap());
                }
                assert_eq!(c4.len(), n);
                assert_eq!(c4.words().len(), (n + 15) / 16);
                for i in 0..n {
                    assert_eq!(c4.get(i), Some(u8::try_from(i % 16).unwrap()), "4-bit n={n} i={i}");
                }
                assert_eq!(c4.get(n), None);

                for i in 0..n {
                    c4.set(i, u8::try_from(15 - (i % 16)).unwrap());
                }
                for i in 0..n {
                    assert_eq!(c4.get(i), Some(u8::try_from(15 - (i % 16)).unwrap()), "4-bit set n={n} i={i}");
                }

                if n > 0 {
                    let popped = c4.pop();
                    assert_eq!(popped, Some(u8::try_from(15 - ((n - 1) % 16)).unwrap()));
                    c4.push(0);
                    assert_eq!(c4.get(n - 1), Some(0));
                }
                c4.free();
            }
        }
    }

    #[test]
    #[should_panic(expected = "out of range")]
    fn small_tag_col_panics_on_tag_overflow() {
        let base = testing::heap().alloc();
        with alloc = base {
            let mut c2 = LinearGuard::new(SmallTagCol::<2>::new(), |c| c.drop_with(base));
            c2.push(4);
        }
    }

    #[test]
    fn bit_col_and_small_tag_col_handle_allocation_failures() {
        let base = testing::heap().alloc();
        let events = testing::every_failure(&base, |raw_alloc| {
            BrandedAlloc::scope(raw_alloc, |alloc| {
                let mut b = LinearGuard::new(
                    UnmanagedBitCol::try_from_elem_in(alloc, true, 130)?,
                    |c| c.free(alloc),
                );
                b.try_push(alloc, false)?;
                b.try_push(alloc, true)?;
                let copy = b.try_clone_in(alloc)?;
                copy.free(alloc);
                let erased = Erased::new(raw_alloc);
                let handle = erased.handle();
                with alloc = handle {
                    let mut tags = LinearGuard::new(
                        SmallTagCol::<4>::try_with_capacity(33)?,
                        |c| c.drop_with(handle),
                    );
                    for i in 0..40u8 {
                        tags.try_push(i % 16)?;
                    }
                    let copy = tags.try_clone_in()?;
                    copy.free();
                }
                Ok::<_, AllocFailure>(())
            })
        })
        .expect("every allocation failure handled cleanly with zero leaks");
        assert!(events > 0);
    }
}
