//! Word extraction and Montgomery setup shared by the elliptic-curve and RSA implementations.

#[inline]
pub(crate) const fn u128_lo(x: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = x.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
pub(crate) const fn u128_hi(x: u128) -> u64 {
    let [.., b8, b9, b10, b11, b12, b13, b14, b15] = x.to_le_bytes();
    u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15])
}

/// Compute `-m0^(-1) mod 2^64` for odd `m0` via 6 Newton-Raphson iterations.
pub(crate) const fn compute_n0_inv(m0: u64) -> u64 {
    let mut inv = 1u64;
    let mut i = 0u8;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}
