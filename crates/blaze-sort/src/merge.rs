//! The stable comparison sort for any type, with its scratch from the caller's allocator: runs
//! of [`RUN`] sorted by insertion, then merged bottom-up, widths doubling, no recursion. A
//! merge copies the shorter run out (at most half the slice, the scratch's size) and merges
//! back into the gap, forward or backward; a merge of two runs already in order is skipped by
//! one comparison.
//!
//! core's own stable sort (driftsort, `core::slice::sort::stable::sort`) takes its scratch
//! through `BufGuard::with_capacity`, a constructor with no `self`, so only an ambient
//! allocator can serve it; rule 75 names the allocator, so the merge is written here.
//!
//! Panic safety: a comparison that panics leaves every value in the slice exactly once. The
//! insertion sort swaps; a merge holds the values not yet merged back in a guard ([`Gap`])
//! whose drop copies them into the gap, which is exactly their number of slots.

#![blaze::sans_io]

use core::ptr;

use blaze_own::{Alloc, AllocFailure};

/// Runs this long are sorted by insertion before the merges.
pub(crate) const RUN: usize = 20;

/// Stable insertion sort by `is_less`, by swaps: a panic in `is_less` leaves a permutation.
pub(crate) fn insertion<T>(v: &mut [T], is_less: &mut impl FnMut(&T, &T) -> bool) {
    // j starts below len and decreases only when positive, keeping both neighbors in range.
    for i in 1..v.len() {
        let mut j = i;
        while j > 0 && is_less(&v[j], &v[j - 1]) {
            v.swap(j, j - 1);
            j -= 1;
        }
    }
}

/// Stable sort of `v` by `is_less`; scratch of `v.len() / 2` values from `alloc` when `v` is
/// longer than [`RUN`].
pub(crate) fn sort<T>(
    alloc: Alloc<'_>,
    v: &mut [T],
    is_less: &mut impl FnMut(&T, &T) -> bool,
) -> Result<(), AllocFailure> {
    let n = v.len();
    if n <= RUN {
        insertion(v, is_less);
        return Ok(());
    }
    if size_of::<T>() == 0 {
        // A zero-sized type has one value: every order of it is the same bytes.
        return Ok(());
    }
    crate::sort::with_scratch::<T>(alloc, n / 2, |scratch| {
        for run in v.chunks_mut(RUN) {
            insertion(run, is_less);
        }
        let mut width = RUN;
        while width < n {
            let mut start = 0;
            // width is positive and start <= n. The guard gives 0 < mid < n,
            // and the clamped end keeps both complete and short final runs inside v.
            while width < n - start {
                let mid = start + width;
                let end = (mid + width).min(n);
                if is_less(&v[mid], &v[mid - 1]) {
                    // SAFETY: `scratch` holds `n / 2` values, at least the shorter run's length
                    // (`min(width, end - mid) <= (end - start) / 2 <= n / 2`), and is apart from
                    // `v`. Both runs are nonempty and the ZST path returned above.
                    unsafe { merge(&mut v[start..end], width, scratch.as_mut_ptr(), is_less) };
                }
                start = end;
            }
            width = width.saturating_mul(2);
        }
        Ok(())
    })
}

/// The values of `[start, end)` of the scratch, owed to the slots from `dest` on: the gap a
/// merge leaves is exactly as long. Dropped (at the end of a merge or in a panic), it copies
/// them there.
struct Gap<T> {
    start: *mut T,
    end: *mut T,
    dest: *mut T,
}

impl<T> Drop for Gap<T> {
    fn drop(&mut self) {
        // SAFETY: both cursors bound the remaining range of the same non-ZST
        // scratch allocation, with start <= end even on comparator unwind.
        let len = unsafe { self.end.offset_from_unsigned(self.start) };
        // SAFETY: the initialized scratch range exactly fills the disjoint
        // gap. No comparison runs between moving a value and updating the gap.
        unsafe { ptr::copy_nonoverlapping(self.start, self.dest, len) };
    }
}

/// Merges the sorted runs `v[..mid]` and `v[mid..]`, stably.
///
/// # Safety
///
/// `T` is non-zero-sized and `0 < mid < v.len()`. The caller grants exclusive
/// access to aligned scratch for `min(mid, v.len() - mid)` values disjoint from `v`.
unsafe fn merge<T>(
    v: &mut [T],
    mid: usize,
    scratch: *mut T,
    is_less: &mut impl FnMut(&T, &T) -> bool,
) {
    let len = v.len();
    let base = v.as_mut_ptr();
    let end = base.wrapping_add(len);
    let split = base.wrapping_add(mid);
    if mid <= len - mid {
        // Forward: the left run out to the scratch, merged with the right run into `v` from
        // the front. The gap `[dest, right)` is always the scratch's count of values long.
        // SAFETY: the contract: the scratch holds `mid` values, apart from `v`.
        unsafe { ptr::copy_nonoverlapping(base, scratch, mid) };
        let mut gap = Gap { start: scratch, end: scratch.wrapping_add(mid), dest: base };
        let mut right = split;
        while gap.start < gap.end && right < end {
            // SAFETY: right is before the end of the initialized right run.
            let right_value = unsafe { &*right };
            // SAFETY: gap.start still points to an initialized scratch value.
            let left_value = unsafe { &*gap.start };
            let take_right = is_less(right_value, left_value);
            let from = if take_right { right } else { gap.start };
            // SAFETY: `gap.dest` is in the gap, which is non-empty while values are owed;
            // `from` is one of them or the right run's next, not in the gap.
            unsafe { ptr::copy_nonoverlapping(from, gap.dest, 1) };
            gap.dest = gap.dest.wrapping_add(1);
            if take_right {
                right = right.wrapping_add(1);
            } else {
                gap.start = gap.start.wrapping_add(1);
            }
        }
        // `gap` drops: the rest of the left run fills `[dest, right)`.
    } else {
        // Backward: the right run out to the scratch, merged with the left run into `v` from
        // the back. The gap `[gap.dest, back)` always has as many slots as there are
        // values left in scratch, so the guard copies them to `gap.dest`.
        let right_len = len - mid;
        // SAFETY: the contract: the scratch holds `right_len` values, apart from `v`.
        unsafe { ptr::copy_nonoverlapping(split, scratch, right_len) };
        let mut gap = Gap { start: scratch, end: scratch.wrapping_add(right_len), dest: split };
        let mut back = end;
        while base < gap.dest && gap.start < gap.end {
            let right = gap.end.wrapping_sub(1);
            let left = gap.dest.wrapping_sub(1);
            // SAFETY: gap.end > gap.start, so right is the final live scratch value.
            let right_value = unsafe { &*right };
            // SAFETY: gap.dest > base, so left is the final live left-run value.
            let left_value = unsafe { &*left };
            let take_left = is_less(right_value, left_value);
            back = back.wrapping_sub(1);
            let from = if take_left { left } else { right };
            // SAFETY: back is in the nonempty gap, disjoint from both candidates.
            unsafe { ptr::copy_nonoverlapping(from, back, 1) };
            if take_left {
                gap.dest = left;
            } else {
                gap.end = right;
            }
        }
        // `gap` drops: what is left of the right run fills `[dest, back)`.
    }
}
