//! Shared scalar conversions and bounds-checked table access for the emitters.

use blaze_own::{Alloc, Vec};

/// Round the quotient up without adding to a potentially maximal numerator.
#[inline]
#[blaze::pure]
pub(crate) const fn ceil_usize(n: usize, divisor: usize) -> usize {
    n / divisor + (n % divisor != 0) as usize
}

/// Round to any nonzero multiple, rejecting zero alignment and overflow.
#[inline]
#[blaze::pure]
pub(crate) const fn align_u64(n: u64, align: u64) -> Option<u64> {
    match n.checked_rem(align) {
        None => None,
        Some(0) => Some(n),
        Some(rem) => n.checked_add(align - rem),
    }
}

#[inline]
#[blaze::pure]
pub(crate) const fn align_u32(n: u32, align: u32) -> Option<u32> {
    match align_u64(n as u64, align as u64) {
        Some(aligned) if aligned <= u32::MAX as u64 => Some(aligned as u32),
        Some(_) | None => None,
    }
}

// Index and sentinel conversions keep the destination maximum on overflow.
#[inline]
pub(crate) fn to_idx<T>(n: T) -> usize
where
    usize: TryFrom<T>,
{
    usize::try_from(n).unwrap_or(usize::MAX)
}

#[inline]
pub(crate) fn u32_or_max<T>(n: T) -> u32
where
    u32: TryFrom<T>,
{
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[inline]
pub(crate) fn u8_or_max<T>(n: T) -> u8
where
    u8: TryFrom<T>,
{
    u8::try_from(n).unwrap_or(u8::MAX)
}

// Checked conversions report failure. Only trunc_u32 discards high bits.
#[inline]
pub(crate) fn u32_of(v: usize) -> Option<u32> {
    u32::try_from(v).ok()
}

#[inline]
pub(crate) fn u16_of(v: u32) -> Option<u16> {
    u16::try_from(v).ok()
}

#[inline]
pub(crate) fn u8_of(v: u32) -> Option<u8> {
    u8::try_from(v).ok()
}

#[inline]
pub(crate) const fn trunc_u32(v: u64) -> u32 {
    let b = v.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

pub(crate) fn vec_filled<'a, T: Copy>(len: usize, val: T, alloc: Alloc<'a>) -> Vec<T, Alloc<'a>> {
    let mut v = Vec::with_capacity_in(len, alloc);
    for _ in 0..len {
        v.push(val);
    }
    v
}

#[inline]
pub(crate) fn at<T: Copy>(s: &[T], i: usize, def: T) -> T {
    s.get(i).copied().unwrap_or(def)
}

#[inline]
pub(crate) fn at_bool(s: &[bool], i: usize) -> bool {
    at(s, i, false)
}

#[inline]
pub(crate) fn at_i32(s: &[i32], i: usize) -> i32 {
    at(s, i, 0)
}

#[inline]
pub(crate) fn at_opt<T: Copy>(s: &[Option<T>], i: usize) -> Option<T> {
    at(s, i, None)
}

#[inline]
pub(crate) fn at_u8(s: &[u8], i: usize) -> u8 {
    at(s, i, 0)
}

#[inline]
pub(crate) fn at_u32(s: &[u32], i: usize) -> u32 {
    at(s, i, 0)
}

#[inline]
pub(crate) fn at_u64(s: &[u64], i: usize) -> u64 {
    at(s, i, 0)
}

#[inline]
pub(crate) fn at_u128(s: &[u128], i: usize) -> u128 {
    at(s, i, 0)
}

#[inline]
pub(crate) fn at_usize(s: &[usize], i: usize) -> usize {
    at(s, i, 0)
}

#[inline]
pub(crate) fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

#[inline]
pub(crate) fn has_flag(flags: &[u8], i: usize, bit: u8) -> bool {
    (at_u8(flags, i) & bit) != 0
}

#[inline]
pub(crate) fn set_flag(flags: &mut [u8], i: usize, bit: u8, val: bool) {
    if let Some(slot) = flags.get_mut(i) {
        if val {
            *slot |= bit;
        } else {
            *slot &= !bit;
        }
    }
}
