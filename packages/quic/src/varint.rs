//! RFC 9000 §16 QUIC variable-length integer codec (1, 2, 4, or 8 bytes; 62-bit unsigned range).

#![blaze::sans_io]

use core::fmt;

/// Maximum value representable in a QUIC variable-length integer (`2^62 - 1`).
pub const VARINT_MAX: u64 = (1u64 << 62) - 1;

/// Error returned when a value exceeds [`VARINT_MAX`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VarIntBoundsExceeded;

impl fmt::Display for VarIntBoundsExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("QUIC varint exceeds 2^62 - 1")
    }
}

impl core::error::Error for VarIntBoundsExceeded {}

/// RFC 9000 §16 62-bit unsigned variable-length integer.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarInt(u64);

impl VarInt {
    pub const ZERO: Self = Self(0);
    pub const MAX: Self = Self(VARINT_MAX);

    /// Construct from `u32` (infallible).
    #[inline]
    #[must_use]
    pub const fn from_u32(v: u32) -> Self {
        let [a, b, c, d] = v.to_be_bytes();
        Self(u64::from_be_bytes([0, 0, 0, 0, a, b, c, d]))
    }

    /// Construct from `u64`, refusing values `> 2^62 - 1`.
    #[inline]
    pub const fn from_u64(v: u64) -> Result<Self, VarIntBoundsExceeded> {
        if v <= VARINT_MAX { Ok(Self(v)) } else { Err(VarIntBoundsExceeded) }
    }

    /// Return the inner `u64` value (`<= 2^62 - 1`).
    #[inline]
    #[must_use]
    pub const fn into_inner(self) -> u64 {
        self.0
    }

    /// Encoded wire length in bytes (`1`, `2`, `4`, or `8`).
    #[inline]
    #[must_use]
    pub const fn encoded_len(self) -> usize {
        if self.0 < (1u64 << 6) {
            1
        } else if self.0 < (1u64 << 14) {
            2
        } else if self.0 < (1u64 << 30) {
            4
        } else {
            8
        }
    }

    /// Encode into `out`, returning the number of bytes written (or `None` if `out` is too small).
    #[inline]
    #[must_use]
    pub fn encode(self, out: &mut [u8]) -> Option<usize> {
        let len = self.encoded_len();
        let dst = out.get_mut(..len)?;
        let prefix = match len {
            1 => 0,
            2 => 0x40,
            4 => 0x80,
            8 => 0xc0,
            _ => return None,
        };
        for (byte, src) in dst.iter_mut().rev().zip(self.0.to_be_bytes().into_iter().rev()) {
            *byte = src;
        }
        *dst.first_mut()? |= prefix;
        Some(len)
    }

    /// Decode a QUIC variable-length integer from `bytes`, returning `(value, bytes_consumed)`.
    #[inline]
    #[must_use]
    pub fn decode(bytes: &[u8]) -> Option<(Self, usize)> {
        let &first = bytes.first()?;
        let tag = first.checked_shr(6)?;
        let len = 1usize.checked_shl(u32::from(tag))?;
        let mut val = u64::from(first & 0x3f);
        for &b in bytes.get(1..len)? {
            val = val.checked_mul(256)? | u64::from(b);
        }
        Some((Self(val), len))
    }
}

impl From<u32> for VarInt {
    #[inline]
    fn from(v: u32) -> Self {
        Self::from_u32(v)
    }
}

impl From<VarInt> for u64 {
    #[inline]
    fn from(v: VarInt) -> Self {
        v.0
    }
}

impl TryFrom<u64> for VarInt {
    type Error = VarIntBoundsExceeded;

    #[inline]
    fn try_from(v: u64) -> Result<Self, Self::Error> {
        Self::from_u64(v)
    }
}

impl fmt::Debug for VarInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

impl fmt::Display for VarInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}
