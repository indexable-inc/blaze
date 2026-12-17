//! Scalar conversions and bounds-checked table access shared by layout and code generation.

/// Round the quotient up without adding to a potentially maximal numerator.
/// A zero divisor has no finite quotient and returns the size sentinel.
#[inline]
#[blaze::pure]
pub const fn ceil_usize(n: usize, divisor: usize) -> usize {
    match n.checked_div(divisor) {
        Some(q) if n % divisor != 0 => q + 1,
        Some(q) => q,
        None => usize::MAX,
    }
}

// Index and sentinel conversions keep the destination maximum on overflow.
#[inline]
pub fn to_idx<T>(n: T) -> usize
where
    usize: TryFrom<T>,
{
    usize::try_from(n).unwrap_or(usize::MAX)
}

#[inline]
pub fn u32_or_max<T>(n: T) -> u32
where
    u32: TryFrom<T>,
{
    u32::try_from(n).unwrap_or(u32::MAX)
}

// Checked conversions report failure. Only trunc_u32 discards high bits.
#[inline]
pub fn u32_of(v: usize) -> Option<u32> {
    u32::try_from(v).ok()
}

#[inline]
pub const fn trunc_u32(v: u64) -> u32 {
    let [b0, b1, b2, b3, ..] = v.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

#[inline]
pub fn at<T: Copy>(s: &[T], i: usize, def: T) -> T {
    s.get(i).copied().unwrap_or(def)
}

#[inline]
pub fn at_bool(s: &[bool], i: usize) -> bool {
    at(s, i, false)
}

#[inline]
pub fn at_u8(s: &[u8], i: usize) -> u8 {
    at(s, i, 0)
}

#[inline]
pub fn at_u32(s: &[u32], i: usize) -> u32 {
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
pub fn at_usize(s: &[usize], i: usize) -> usize {
    at(s, i, 0)
}

#[inline]
pub fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

#[inline]
pub fn has_flag(flags: &[u8], i: usize, bit: u8) -> bool {
    (at_u8(flags, i) & bit) != 0
}

#[inline]
pub fn set_flag(flags: &mut [u8], i: usize, bit: u8, val: bool) {
    if let Some(slot) = flags.get_mut(i) {
        if val {
            *slot |= bit;
        } else {
            *slot &= !bit;
        }
    }
}
