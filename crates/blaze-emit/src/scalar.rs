//! Shared scalar conversions and bounds-checked table access for the emitters.

use blaze_own::{Alloc, Vec};

pub(crate) use blaze_cfg_layout::scalar::{
    at, at_bool, at_u8, at_u32, at_usize, ceil_usize, has_flag, set_at, set_flag, to_idx, trunc_u32,
    u32_of, u32_or_max,
};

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

#[inline]
pub(crate) fn u8_or_max<T>(n: T) -> u8
where
    u8: TryFrom<T>,
{
    u8::try_from(n).unwrap_or(u8::MAX)
}

#[inline]
pub(crate) fn u16_of(v: u32) -> Option<u16> {
    u16::try_from(v).ok()
}

#[inline]
pub(crate) fn u8_of(v: u32) -> Option<u8> {
    u8::try_from(v).ok()
}

pub(crate) fn vec_filled<'a, T: Copy>(len: usize, val: T, alloc: Alloc<'a>) -> Vec<T, Alloc<'a>> {
    let mut v = Vec::with_capacity_in(len, alloc);
    for _ in 0..len {
        v.push(val);
    }
    v
}

#[inline]
pub(crate) fn at_i32(s: &[i32], i: usize) -> i32 {
    at(s, i, 0)
}

#[inline]
pub(crate) fn at_opt<T: Copy>(s: &[Option<T>], i: usize) -> Option<T> {
    at(s, i, None)
}
