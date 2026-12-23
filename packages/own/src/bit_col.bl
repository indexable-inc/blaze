//! Logical reads ignore padding because [`crate::BitColViewMut`] permits raw word writes.

use crate::blaze_int::idx;

/// Returns the mask of the low `rem` bits (`1..=63`).
#[inline]
const fn low_bits_mask(rem: usize) -> u64 {
    debug_assert!(rem > 0 && rem < 64);
    (1u64 << rem) - 1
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
    let full = len / 64;
    let bits = count_full_words(&words[..full.min(words.len())]);
    if len & 63 != 0 && full < words.len() {
        bits + idx((words[full] & tail_mask(len)).count_ones())
    } else {
        bits
    }
}

// Keeping the tail outside the loop leaves only the slice traversal.
#[inline(never)]
fn count_full_words(words: &[u64]) -> usize {
    let mut total = 0usize;
    let mut i = 0usize;
    while i < words.len() {
        // At most len / 64 complete words, so both additions fit.
        total = total.wrapping_add(idx(words[i].count_ones()));
        i = i.wrapping_add(1);
    }
    total
}

#[inline]
pub(crate) fn bit_eq(a: &[u64], b: &[u64], len: usize) -> bool {
    masked_words(a, len).eq(masked_words(b, len))
}

#[cfg(test)]
mod tests {
    use super::{bit_count_ones_in, bit_eq, masked_words};
    use crate::{
        DropWith, Erased, LinearGuard,
        cap::{BitCol, SmallTagCol},
        error::AllocFailure,
        testing,
    };

    #[test]
    fn logical_words_ignore_padding_and_spare_words() {
        let words = [u64::MAX; 3];
        assert_eq!(bit_count_ones_in(&[], 129), 0);
        assert_eq!(bit_count_ones_in(&words, usize::MAX), 192);
        assert_eq!(bit_count_ones_in(&[3, 5, 9], 131), 5);
        for len in [0, 1, 63, 64, 65, 127, 128, 129] {
            assert_eq!(bit_count_ones_in(&words, len), len);
        }
        assert!(masked_words(&words, 65).eq([u64::MAX, 1]));
        assert!(bit_eq(&words, &[u64::MAX, 1], 65));
        assert!(!bit_eq(&words, &[u64::MAX, 0], 65));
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
            let erased = Erased::new(raw_alloc);
            let handle = erased.handle();
            with alloc = handle {
                let mut bits = LinearGuard::new(
                    BitCol::try_from_elem(true, 130)?,
                    |c| c.drop_with(handle),
                );
                bits.try_push(false)?;
                bits.try_push(true)?;
                let copy = bits.try_clone_in()?;
                copy.free();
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
        .expect("every allocation failure handled cleanly with zero leaks");
        assert!(events > 0);
    }
}
