//! Host conversions shared by the GPU examples.

#[track_caller]
pub fn u32_from_usize(value: usize) -> u32 {
    match u32::try_from(value) {
        Ok(n) => n,
        Err(error) => panic!("GPU dimension or index {value} exceeds u32: {error}"),
    }
}

pub fn f64_from_u64(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let hi = u32::from_le_bytes([e, f, g, h]);
    let lo = u32::from_le_bytes([a, b, c, d]);
    // Both terms are exact. Only the addition rounds.
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

pub fn f64_from_usize(value: usize) -> f64 {
    f64_from_u64(gpu::u64_from_usize(value))
}

pub fn f32_from_usize(value: usize) -> f32 {
    // Keep 32 significant bits and fold discarded bits into the low bit.
    // This preserves ties for the single rounding to 24 bits, even above 2^53.
    let shift = usize::BITS.saturating_sub(value.leading_zeros() + 32);
    let high = value >> shift;
    let sticky = usize::from(high << shift != value);
    let scale = f32::from_bits((127 + shift) << 23);
    gpu::math::to_f32(u32_from_usize(high | sticky)) * scale
}

/// Truncate toward zero, saturating at both endpoints and mapping NaN to zero.
pub fn u64_from_f64(value: f64) -> u64 {
    if value.is_nan() || value < 1.0 {
        return 0;
    }
    let bits = value.to_bits();
    let exponent = (bits >> 52) - 1023;
    if exponent >= 64 {
        return u64::MAX;
    }
    let significand = (bits & ((1 << 52) - 1)) | (1 << 52);
    if exponent >= 52 {
        significand << (exponent - 52)
    } else {
        significand >> (52 - exponent)
    }
}
