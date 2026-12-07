/// Lossless widening `u32 -> usize` without `as` casts (blaze targets 32/64-bit platforms).
#[inline]
pub(crate) fn u32_to_usize(v: u32) -> usize {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    (usize::from(u16::from_le_bytes([b2, b3])) << 16) | usize::from(u16::from_le_bytes([b0, b1]))
}

/// Saturating `usize -> u32` conversion for table indices/lengths.
#[inline]
pub(crate) fn usize_to_u32_sat(v: usize) -> u32 {
    let Ok(n) = u32::try_from(v) else { return u32::MAX };
    n
}

/// Low 16 bits of a `u32`.
#[inline]
pub(crate) const fn u32_low_u16(v: u32) -> u16 {
    let [b0, b1, _, _] = v.to_le_bytes();
    u16::from_le_bytes([b0, b1])
}

/// Low 32 bits of a `u64`.
#[inline]
pub(crate) const fn u64_low_u32(v: u64) -> u32 {
    let [b0, b1, b2, b3, _, _, _, _] = v.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

/// High 32 bits of a `u64`.
#[inline]
pub(crate) const fn u64_high_u32(v: u64) -> u32 {
    let [_, _, _, _, b4, b5, b6, b7] = v.to_le_bytes();
    u32::from_le_bytes([b4, b5, b6, b7])
}

/// Low 8 bits of a `u64`.
#[inline]
pub(crate) const fn u64_low_u8(v: u64) -> u8 {
    let [b0, ..] = v.to_le_bytes();
    b0
}

/// Lossless `const` widening `u32 -> u64`.
#[inline]
pub(crate) const fn u64_from_u32(v: u32) -> u64 {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}
