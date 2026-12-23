//! Rounding to a power-of-two alignment, for `usize`, `u32` and `u64`.
//!
//! For an alignment known only at run time (a `Layout`'s, a section's, a page size read from
//! the kernel), std's `next_multiple_of` and `is_multiple_of` divide, which takes tens of
//! cycles, while a power of two needs one add and one mask. To round a value up to a constant,
//! `next_multiple_of` is as fast (the compiler makes the same mask) and needs no import; std
//! has no rounding down, so `align_down` and `align_range` serve constants too.
//!
//! `align_up` panics on a non-power-of-two alignment or overflow. Use `checked_align_up`
//! to handle either error. The other operations require a power-of-two alignment.

use core::ops::Range;

/// Count whole or partial units without rounding the numerator past `usize::MAX`.
/// The unit size must be positive.
#[inline]
pub(crate) const fn units_for(size: usize, unit: usize) -> usize {
    size / unit + if size % unit == 0 { 0 } else { 1 }
}

/// The smallest multiple of `align` that is at least `x`.
#[inline(always)]
pub const fn align_up(x: usize, align: usize) -> usize {
    match checked_align_up(x, align) {
        Some(value) => value,
        None => panic!("invalid alignment or alignment overflow"),
    }
}

/// The smallest multiple of `align` that is at least `x`, or `None` when it doesn't fit
/// in the type or the alignment is not a power of two.
#[inline(always)]
pub const fn checked_align_up(x: usize, align: usize) -> Option<usize> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match x.checked_add(mask) {
        Some(it) => Some(it & !mask),
        None => None,
    }
}

/// The largest multiple of `align` that is at most `x`.
#[inline(always)]
pub const fn align_down(x: usize, align: usize) -> usize {
    assert!(align.is_power_of_two());
    x & !(align - 1)
}

/// Whether `x` is a multiple of `align`.
#[inline(always)]
pub const fn is_aligned(x: usize, align: usize) -> bool {
    assert!(align.is_power_of_two());
    x & (align - 1) == 0
}

/// The bytes from `x` to the next multiple of `align` (0 when `x` is one). Never
/// overflows, even where aligning `x` up would.
#[inline(always)]
pub const fn padding_for(x: usize, align: usize) -> usize {
    assert!(align.is_power_of_two());
    // Complementing the preceding offset gives the remaining bytes in its block.
    match x.checked_sub(1) {
        Some(previous) => !previous & (align - 1),
        None => 0,
    }
}

/// The smallest range of whole `align`-sized blocks that covers `range`: its start
/// aligned down and its end up (the pages a write to `range` touches).
#[inline(always)]
pub const fn align_range(range: Range<usize>, align: usize) -> Range<usize> {
    align_down(range.start, align)..align_up(range.end, align)
}

/// The smallest multiple of `align` that is at least `x`.
#[inline(always)]
pub const fn align_up_u32(x: u32, align: u32) -> u32 {
    match checked_align_up_u32(x, align) {
        Some(value) => value,
        None => panic!("invalid alignment or alignment overflow"),
    }
}

/// The smallest multiple of `align` that is at least `x`, or `None` when it doesn't fit
/// in the type or the alignment is not a power of two.
#[inline(always)]
pub const fn checked_align_up_u32(x: u32, align: u32) -> Option<u32> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match x.checked_add(mask) {
        Some(it) => Some(it & !mask),
        None => None,
    }
}

/// The largest multiple of `align` that is at most `x`.
#[inline(always)]
pub const fn align_down_u32(x: u32, align: u32) -> u32 {
    assert!(align.is_power_of_two());
    x & !(align - 1)
}

/// Whether `x` is a multiple of `align`.
#[inline(always)]
pub const fn is_aligned_u32(x: u32, align: u32) -> bool {
    assert!(align.is_power_of_two());
    x & (align - 1) == 0
}

/// The bytes from `x` to the next multiple of `align` (0 when `x` is one). Never
/// overflows, even where aligning `x` up would.
#[inline(always)]
pub const fn padding_for_u32(x: u32, align: u32) -> u32 {
    assert!(align.is_power_of_two());
    // Complementing the preceding offset gives the remaining bytes in its block.
    match x.checked_sub(1) {
        Some(previous) => !previous & (align - 1),
        None => 0,
    }
}

/// The smallest range of whole `align`-sized blocks that covers `range`: its start
/// aligned down and its end up (the pages a write to `range` touches).
#[inline(always)]
pub const fn align_range_u32(range: Range<u32>, align: u32) -> Range<u32> {
    align_down_u32(range.start, align)..align_up_u32(range.end, align)
}

/// The smallest multiple of `align` that is at least `x`.
#[inline(always)]
pub const fn align_up_u64(x: u64, align: u64) -> u64 {
    match checked_align_up_u64(x, align) {
        Some(value) => value,
        None => panic!("invalid alignment or alignment overflow"),
    }
}

/// The smallest multiple of `align` that is at least `x`, or `None` when it doesn't fit
/// in the type or the alignment is not a power of two.
#[inline(always)]
pub const fn checked_align_up_u64(x: u64, align: u64) -> Option<u64> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match x.checked_add(mask) {
        Some(it) => Some(it & !mask),
        None => None,
    }
}

/// The largest multiple of `align` that is at most `x`.
#[inline(always)]
pub const fn align_down_u64(x: u64, align: u64) -> u64 {
    assert!(align.is_power_of_two());
    x & !(align - 1)
}

/// Whether `x` is a multiple of `align`.
#[inline(always)]
pub const fn is_aligned_u64(x: u64, align: u64) -> bool {
    assert!(align.is_power_of_two());
    x & (align - 1) == 0
}

/// The bytes from `x` to the next multiple of `align` (0 when `x` is one). Never
/// overflows, even where aligning `x` up would.
#[inline(always)]
pub const fn padding_for_u64(x: u64, align: u64) -> u64 {
    assert!(align.is_power_of_two());
    // Complementing the preceding offset gives the remaining bytes in its block.
    match x.checked_sub(1) {
        Some(previous) => !previous & (align - 1),
        None => 0,
    }
}

/// The smallest range of whole `align`-sized blocks that covers `range`: its start
/// aligned down and its end up (the pages a write to `range` touches).
#[inline(always)]
pub const fn align_range_u64(range: Range<u64>, align: u64) -> Range<u64> {
    align_down_u64(range.start, align)..align_up_u64(range.end, align)
}

#[cfg(all(test, not(blaze_check)))]
mod tests;
