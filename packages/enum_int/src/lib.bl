//! Checked discriminant conversions and little-endian wire encoding for `bstd::archive`.

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]
#![blaze::sans_io]
#![blaze::wire_codec_impl]

use core::fmt;

mod sealed {
    pub trait Sealed: Sized {
        type Bytes: AsRef<[u8]> + for<'a> TryFrom<&'a [u8]>;
        const DECODE: fn(Self::Bytes) -> Self;
        const ENCODE: fn(Self) -> Self::Bytes;
    }
}

/// Lossless error returned when a raw integer does not match any declared variant of an
/// [`EnumInt`] type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InvalidDiscriminant<R> {
    /// The rejected raw integer discriminant.
    pub raw: R,
    /// Canonical name of the target enum type.
    pub enum_name: &'static str,
}

impl<R: fmt::Display> fmt::Display for InvalidDiscriminant<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid discriminant {} for enum `{}`", self.raw, self.enum_name)
    }
}

impl<R: fmt::Display + fmt::Debug> core::error::Error for InvalidDiscriminant<R> {}

/// Sealed integer representations for archived enum discriminants.
pub trait DiscriminantInt:
    sealed::Sealed + Copy + Eq + Ord + fmt::Display + fmt::Debug + 'static
{
    /// Fixed wire size in bytes of this integer representation (at most 8 bytes).
    const BYTE_SIZE: usize;

    /// Widens this discriminant losslessly into `i128` for uniform diagnostics (exact for all
    /// `u8`..`u64` and `i8`..`i64` values with zero saturation).
    fn to_diagnostic_i128(self) -> i128;

    /// Decodes one little-endian value from `bytes` (must have `bytes.len() >= Self::BYTE_SIZE`).
    fn read_le(bytes: &[u8]) -> Option<Self>;

    /// Encodes `self` in little-endian byte order into `dst` (`dst.len() >= Self::BYTE_SIZE`).
    fn write_le(self, dst: &mut [u8]) -> Option<()>;
}

impl sealed::Sealed for u8 {
    type Bytes = [u8; 1];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for u16 {
    type Bytes = [u8; 2];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for u32 {
    type Bytes = [u8; 4];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for u64 {
    type Bytes = [u8; 8];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for i8 {
    type Bytes = [u8; 1];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for i16 {
    type Bytes = [u8; 2];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for i32 {
    type Bytes = [u8; 4];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl sealed::Sealed for i64 {
    type Bytes = [u8; 8];
    const DECODE: fn(Self::Bytes) -> Self = Self::from_le_bytes;
    const ENCODE: fn(Self) -> Self::Bytes = Self::to_le_bytes;
}

impl<T> DiscriminantInt for T
where
    T: sealed::Sealed + Copy + Ord + fmt::Display + fmt::Debug + Into<i128> + 'static,
{
    const BYTE_SIZE: usize = core::mem::size_of::<Self::Bytes>();

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        self.into()
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let raw = bytes.get(..Self::BYTE_SIZE)?;
        match Self::Bytes::try_from(raw) {
            Ok(array) => Some(Self::DECODE(array)),
            Err(_) => None,
        }
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        dst.get_mut(..Self::BYTE_SIZE)?.copy_from_slice(Self::ENCODE(self).as_ref());
        Some(())
    }
}

/// Zero-`as`-cast integer-backed enum contract.
pub trait EnumInt: Copy + Eq + 'static {
    /// Underlying integer discriminant type (`u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`).
    type Repr: Copy + Eq;

    /// Converts `self` losslessly to its underlying integer discriminant.
    fn to_int(self) -> Self::Repr;

    /// Converts a raw integer discriminant into `Self`, or returns [`InvalidDiscriminant`] when
    /// `raw` does not match any variant.
    fn from_int(raw: Self::Repr) -> Result<Self, InvalidDiscriminant<Self::Repr>>;
}

#[cfg(test)]
mod tests {
    use super::DiscriminantInt;

    #[test]
    fn discriminant_wire_roundtrip() {
        let mut buf = [0u8; 4];
        assert!(DiscriminantInt::write_le(-42i32, &mut buf).is_some());
        assert_eq!(i32::read_le(&buf), Some(-42i32));
        assert_eq!(u64::MAX.to_diagnostic_i128(), i128::from(u64::MAX));
    }
}
