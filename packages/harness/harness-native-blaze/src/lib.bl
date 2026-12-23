//! blaze's wordmark set on fire ([`mark`]) and its soundtrack ([`sound`]), both from one timeline: the letters drop in one by
//! one, the fire catches from the `b` to the `e` on an A major chord, and on the way out the letters glow white hot, burn
//! down the fire's colours and crumble into embers. Ported from indexable-inc/anim (MIT parts credited where they sit).
#![forbid(unsafe_code)]

pub mod mark;
pub mod sound;

/// Numeric conversions shared by the wordmark, audio synthesizer and native renderer.
pub mod numeric {
    /// Include pointer-sized coordinates and sample offsets, which lack `From` for floats.
    pub trait Coordinate: Copy {
        fn wide(self) -> f64;

        #[inline]
        fn single(self) -> f32 {
            round_single(self.wide())
        }
    }

    // Restrict the blanket implementation to inputs representable exactly in binary64.
    trait Exact: Copy + Into<f64> {}
    impl Exact for u8 {}
    impl Exact for i8 {}
    impl Exact for u16 {}
    impl Exact for i16 {}
    impl Exact for u32 {}
    impl Exact for i32 {}
    impl Exact for f32 {}
    impl Exact for f64 {}

    impl<T: Exact> Coordinate for T {
        #[inline]
        fn wide(self) -> f64 { self.into() }
    }

    impl Coordinate for u64 {
        #[inline]
        fn single(self) -> f32 {
            // Preserve which side of a binary32 midpoint a large integer lies on.
            if self < 1 << 53 {
                return round_single(self.wide());
            }
            // Keep 52 high bits and one sticky bit, exactly representable in binary64.
            let sticky = u64::from(self & 0xfff != 0);
            round_single(((self & !0xfff) | (sticky << 11)).wide())
        }

        #[inline]
        fn wide(self) -> f64 {
            let [a, b, c, d, e, f, g, h] = self.to_le_bytes();
            f64::from(u32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
                + f64::from(u32::from_le_bytes([a, b, c, d]))
        }
    }

    impl Coordinate for i64 {
        #[inline]
        fn single(self) -> f32 {
            let magnitude = self.unsigned_abs().single();
            if self < 0 { -magnitude } else { magnitude }
        }

        #[inline]
        fn wide(self) -> f64 {
            let magnitude = self.unsigned_abs().wide();
            if self < 0 { -magnitude } else { magnitude }
        }
    }

    impl Coordinate for usize {
        #[inline]
        fn single(self) -> f32 { u64::try_from(self).unwrap_or(u64::MAX).single() }

        #[inline]
        fn wide(self) -> f64 { u64::try_from(self).unwrap_or(u64::MAX).wide() }
    }

    impl Coordinate for isize {
        #[inline]
        fn single(self) -> f32 {
            let magnitude = self.unsigned_abs().single();
            if self < 0 { -magnitude } else { magnitude }
        }

        #[inline]
        fn wide(self) -> f64 {
            let magnitude = self.unsigned_abs().wide();
            if self < 0 { -magnitude } else { magnitude }
        }
    }

    #[inline]
    pub fn to_f64(value: impl Coordinate) -> f64 {
        value.wide()
    }

    #[inline]
    pub fn to_f32(value: impl Coordinate) -> f32 {
        value.single()
    }

    /// Round to nearest, ties to even. For subnormals, adding 2^-97 makes the
    /// binary64 spacing 2^-149, exactly one binary32 step.
    #[inline]
    fn round_single(value: f64) -> f32 {
        let sign = if value.is_sign_negative() { 1_u32 << 31 } else { 0 };
        let x = value.abs();
        if x.is_nan() {
            return f32::NAN;
        }
        let bits = if x < f64::from(f32::MIN_POSITIVE) {
            let bias = f64::from_bits((1023 - 126 + 29) << 52);
            (x + bias).to_bits() - bias.to_bits()
        } else if x >= f64::from_bits((1023 + 128) << 52) {
            u64::from(f32::INFINITY.to_bits())
        } else {
            // Rebase the exponent, then discard the 29 extra fraction bits.
            let raw = x.to_bits() - ((1023 - 127) << 52);
            (raw + ((1 << 28) - 1) + ((raw >> 29) & 1)) >> 29
        };
        f32::from_bits(sign | u32::try_from(bits).unwrap_or(f32::INFINITY.to_bits()))
    }

    /// Truncate toward zero, saturating at the destination bounds. NaN maps to zero.
    #[inline]
    pub fn to_u64(value: impl Into<f64>) -> u64 {
        let x = value.into();
        if x.is_nan() || x < 1.0 {
            return 0;
        }
        if x >= 18_446_744_073_709_551_616.0 {
            return u64::MAX;
        }
        // The unbiased exponent is in 0..64. Align the leading one to bit 63.
        let bits = x.to_bits();
        let shift = 1086 - (bits >> 52);
        ((bits << 11) | (1 << 63)) >> shift
    }

    #[inline]
    pub fn to_usize(value: impl Into<f64>) -> usize {
        usize::try_from(to_u64(value)).unwrap_or(usize::MAX)
    }

    #[inline]
    pub fn to_u32(value: impl Into<f64>) -> u32 {
        u32::try_from(to_u64(value)).unwrap_or(u32::MAX)
    }

    #[inline]
    pub fn to_u8(value: impl Into<f64>) -> u8 {
        u8::try_from(to_u64(value)).unwrap_or(u8::MAX)
    }

    #[inline]
    pub fn to_i32(value: impl Into<f64>) -> i32 {
        let x = value.into();
        if x < 0.0 {
            i32::try_from(to_u64(-x)).map_or(i32::MIN, |n| -n)
        } else {
            i32::try_from(to_u64(x)).unwrap_or(i32::MAX)
        }
    }

    #[inline]
    pub fn to_i16(value: impl Into<f64>) -> i16 {
        let n = to_i32(value);
        i16::try_from(n).unwrap_or(if n < 0 { i16::MIN } else { i16::MAX })
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn rounds_once_at_midpoints() {
            let base = 1_u64 << 63;
            let half = 1_u64 << 39;
            assert_eq!(to_f32(base + half), to_f32(base));
            assert_eq!(to_f32(base + half + 1).to_bits(), to_f32(base).to_bits() + 1);
            let tiny = f64::from(f32::from_bits(1));
            assert_eq!(to_f32(tiny * 0.5).to_bits(), 0);
            assert_eq!(to_f32(tiny * 1.5).to_bits(), 2);
            assert_eq!(to_f32(-0.0_f64).to_bits(), (-0.0_f32).to_bits());
        }

        #[test]
        fn truncates_and_saturates() {
            assert_eq!(to_u64(f64::NAN), 0);
            assert_eq!(to_u64(f64::INFINITY), u64::MAX);
            assert_eq!(to_u64(-1.0), 0);
            assert_eq!(to_u64(3.75), 3);
            assert_eq!(to_usize(f64::INFINITY), usize::MAX);
            assert_eq!(to_u32(to_f64(u32::MAX) + 1.0), u32::MAX);
            assert_eq!(to_u8(256.0), u8::MAX);
            assert_eq!(to_i32(-3.75), -3);
            assert_eq!(to_i32(f64::NEG_INFINITY), i32::MIN);
            assert_eq!(to_i16(32_768.0), i16::MAX);
        }
    }
}
