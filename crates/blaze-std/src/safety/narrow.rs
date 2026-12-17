//! Fixed-target conveniences for the integer conversions in [`crate::int`].
#![forbid(unsafe_code)]

use crate::int::{Narrow, Narrowed, Saturate, Truncate};

/// Choose explicitly how to handle high bits when narrowing a `u64` or `usize`.
pub trait IntNarrowExt: Copy {
    /// Return the exact value if it fits in 32 bits.
    fn try_u32(self) -> Option<u32>;
    /// Return the exact value if it fits in 16 bits.
    fn try_u16(self) -> Option<u16>;
    /// Return the exact value if it fits in 8 bits.
    fn try_u8(self) -> Option<u8>;
    /// Keep only the low 32 bits.
    fn trunc_u32(self) -> u32;
    /// Clamp values above `u32::MAX` to that limit.
    fn sat_u32(self) -> u32;
}

#[blaze::pure]
fn exact<T>(value: Result<T, Narrowed>) -> Option<T> {
    match value {
        Ok(n) => Some(n),
        Err(_) => None,
    }
}

impl IntNarrowExt for u64 {
    #[blaze::pure]
    fn try_u32(self) -> Option<u32> {
        exact(Narrow::<u32>::narrowed(self))
    }

    #[blaze::pure]
    fn try_u16(self) -> Option<u16> {
        exact(Narrow::<u16>::narrowed(self))
    }

    #[blaze::pure]
    fn try_u8(self) -> Option<u8> {
        exact(Narrow::<u8>::narrowed(self))
    }

    #[blaze::pure]
    fn trunc_u32(self) -> u32 {
        self.truncated()
    }

    #[blaze::pure]
    fn sat_u32(self) -> u32 {
        self.saturated()
    }
}

impl IntNarrowExt for usize {
    #[blaze::pure]
    fn try_u32(self) -> Option<u32> {
        exact(Narrow::<u32>::narrowed(self))
    }

    #[blaze::pure]
    fn try_u16(self) -> Option<u16> {
        exact(Narrow::<u16>::narrowed(self))
    }

    #[blaze::pure]
    fn try_u8(self) -> Option<u8> {
        exact(Narrow::<u8>::narrowed(self))
    }

    #[blaze::pure]
    fn trunc_u32(self) -> u32 {
        self.truncated()
    }

    #[blaze::pure]
    fn sat_u32(self) -> u32 {
        self.saturated()
    }
}

#[cfg(test)]
mod tests {
    use super::IntNarrowExt;

    fn check(
        value: impl IntNarrowExt,
        byte: Option<u8>,
        short: Option<u16>,
        word32: Option<u32>,
        low: u32,
    ) {
        assert_eq!(value.try_u8(), byte);
        assert_eq!(value.try_u16(), short);
        assert_eq!(value.try_u32(), word32);
        assert_eq!(value.trunc_u32(), low);
        assert_eq!(value.sat_u32(), word32.unwrap_or(u32::MAX));
    }

    #[test]
    fn narrowing_at_unsigned_boundaries() {
        let max8 = u64::from(u8::MAX);
        let max16 = u64::from(u16::MAX);
        let max32 = u64::from(u32::MAX);
        for (value, byte, short, word32, low) in [
            (0, Some(0), Some(0), Some(0), 0),
            (max8, Some(255), Some(255), Some(255), 255),
            (max8 + 1, None, Some(256), Some(256), 256),
            (max16, None, Some(u16::MAX), Some(65_535), 65_535),
            (max16 + 1, None, None, Some(65_536), 65_536),
            (max32, None, None, Some(u32::MAX), u32::MAX),
            (max32 + 1, None, None, None, 0),
            (u64::MAX, None, None, None, u32::MAX),
        ] {
            check(value, byte, short, word32, low);
            if let Ok(word) = usize::try_from(value) {
                check(word, byte, short, word32, low);
            }
        }
        assert_eq!(usize::MAX.trunc_u32(), u32::MAX);
        assert_eq!(usize::MAX.sat_u32(), u32::MAX);
    }
}
