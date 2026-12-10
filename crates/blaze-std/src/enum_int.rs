//! Zero-`as`-cast integer-backed enum conversions (`bstd::enum_int`).
//!
//! Replaces `enum_val as u32` and `unsafe { transmute(raw) }` with checked, lossless,
//! `#![no_std]` / `#![forbid(unsafe_code)]` / `#![blaze::sans_io]` conversions:
//! - [`EnumInt`] exposes compile-time layout metadata (`COUNT`, `IS_CONTIGUOUS`, `MIN`, `MAX`,
//!   `VARIANTS`), lossless [`EnumInt::to_int`] / [`EnumInt::from_int`], and variant name lookup
//!   [`EnumInt::to_name`] / [`EnumInt::from_name`].
//! - [`from_int_contiguous`] performs an O(1) single bounds check + table lookup for contiguous
//!   discriminant ranges (`MIN..=MAX`).
//! - [`from_int_sparse`] performs an O(log N) binary search over a sorted `(Repr, Self)` table
//!   for sparse discriminants (such as HTTP status codes `200, 404, 500`).
//! - [`DiscriminantInt`] bridges every signed/unsigned integer representation (`u8`..`u64`,
//!   `i8`..`i64`) cleanly into [`crate::archive`] so `ArchivedEnum<E>` validates enum
//!   discriminants once during `archive::access`.

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![blaze::wire_codec_impl]

use core::fmt;

mod sealed {
    pub trait Sealed {}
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

impl<R> InvalidDiscriminant<R> {
    /// Constructs a new [`InvalidDiscriminant`] error carrying the rejected raw value and enum name.
    #[inline]
    #[must_use]
    pub const fn new(raw: R, enum_name: &'static str) -> Self {
        Self { raw, enum_name }
    }

    /// Returns the rejected raw integer value.
    #[inline]
    #[must_use]
    pub const fn raw(&self) -> R
    where
        R: Copy,
    {
        self.raw
    }

    /// Returns the target enum type name.
    #[inline]
    #[must_use]
    pub const fn enum_name(&self) -> &'static str {
        self.enum_name
    }
}

impl<R: fmt::Display> fmt::Display for InvalidDiscriminant<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid discriminant {} for enum `{}`", self.raw, self.enum_name)
    }
}

impl<R: fmt::Display + fmt::Debug> core::error::Error for InvalidDiscriminant<R> {}

/// Sealed integer representation contract for [`EnumInt::Repr`] supporting zero-`as`-cast
/// contiguous offset arithmetic and deterministic little-endian wire encoding for
/// [`crate::archive`].
pub trait DiscriminantInt:
    sealed::Sealed + Copy + Eq + Ord + fmt::Display + fmt::Debug + 'static
{
    /// Fixed wire size in bytes of this integer representation (at most 8 bytes).
    const BYTE_SIZE: usize;

    /// Computes the non-negative `usize` offset `self - base`, returning `None` if `self < base`
    /// or if the difference overflows `usize`.
    fn offset_from(self, base: Self) -> Option<usize>;

    /// Widens this discriminant losslessly into `i128` for uniform diagnostics (exact for all
    /// `u8`..`u64` and `i8`..`i64` values with zero saturation).
    fn to_diagnostic_i128(self) -> i128;

    /// Decodes one little-endian value from `bytes` (must have `bytes.len() >= Self::BYTE_SIZE`).
    fn read_le(bytes: &[u8]) -> Option<Self>;

    /// Encodes `self` in little-endian byte order into `dst` (`dst.len() >= Self::BYTE_SIZE`).
    fn write_le(self, dst: &mut [u8]) -> Option<()>;
}

impl sealed::Sealed for u8 {}
impl DiscriminantInt for u8 {
    const BYTE_SIZE: usize = 1;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        self.checked_sub(base).map(usize::from)
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        bytes.first().copied()
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slot = dst.first_mut()?;
        *slot = self;
        Some(())
    }
}

impl sealed::Sealed for u16 {}
impl DiscriminantInt for u16 {
    const BYTE_SIZE: usize = 2;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        self.checked_sub(base).map(usize::from)
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let (&raw, _) = bytes.split_first_chunk::<2>()?;
        Some(u16::from_le_bytes(raw))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..2)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

impl sealed::Sealed for u32 {}
impl DiscriminantInt for u32 {
    const BYTE_SIZE: usize = 4;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        let diff = self.checked_sub(base)?;
        if let Ok(idx) = usize::try_from(diff) {
            Some(idx)
        } else {
            None
        }
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let (&raw, _) = bytes.split_first_chunk::<4>()?;
        Some(u32::from_le_bytes(raw))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..4)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

impl sealed::Sealed for u64 {}
impl DiscriminantInt for u64 {
    const BYTE_SIZE: usize = 8;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        let diff = self.checked_sub(base)?;
        if let Ok(idx) = usize::try_from(diff) {
            Some(idx)
        } else {
            None
        }
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let (&raw, _) = bytes.split_first_chunk::<8>()?;
        Some(u64::from_le_bytes(raw))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..8)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

impl sealed::Sealed for i8 {}
impl DiscriminantInt for i8 {
    const BYTE_SIZE: usize = 1;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        if self < base {
            return None;
        }
        Some(usize::from(self.abs_diff(base)))
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let b = bytes.first().copied()?;
        Some(i8::from_le_bytes([b]))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..1)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

impl sealed::Sealed for i16 {}
impl DiscriminantInt for i16 {
    const BYTE_SIZE: usize = 2;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        if self < base {
            return None;
        }
        Some(usize::from(self.abs_diff(base)))
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let (&raw, _) = bytes.split_first_chunk::<2>()?;
        Some(i16::from_le_bytes(raw))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..2)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

impl sealed::Sealed for i32 {}
impl DiscriminantInt for i32 {
    const BYTE_SIZE: usize = 4;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        if self < base {
            return None;
        }
        if let Ok(idx) = usize::try_from(self.abs_diff(base)) {
            Some(idx)
        } else {
            None
        }
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let (&raw, _) = bytes.split_first_chunk::<4>()?;
        Some(i32::from_le_bytes(raw))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..4)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

impl sealed::Sealed for i64 {}
impl DiscriminantInt for i64 {
    const BYTE_SIZE: usize = 8;

    #[inline]
    fn offset_from(self, base: Self) -> Option<usize> {
        if self < base {
            return None;
        }
        if let Ok(idx) = usize::try_from(self.abs_diff(base)) {
            Some(idx)
        } else {
            None
        }
    }

    #[inline]
    fn to_diagnostic_i128(self) -> i128 {
        i128::from(self)
    }

    #[inline]
    fn read_le(bytes: &[u8]) -> Option<Self> {
        let (&raw, _) = bytes.split_first_chunk::<8>()?;
        Some(i64::from_le_bytes(raw))
    }

    #[inline]
    fn write_le(self, dst: &mut [u8]) -> Option<()> {
        let slice = dst.get_mut(..8)?;
        slice.copy_from_slice(&self.to_le_bytes());
        Some(())
    }
}

/// Zero-`as`-cast integer-backed enum contract.
///
/// Implementors declare their exact underlying representation [`Self::Repr`], compile-time
/// metadata (`COUNT`, `IS_CONTIGUOUS`, `MIN`, `MAX`, `VARIANTS`), lossless discriminant
/// conversions (`to_int` / `from_int`), and canonical variant name mappings
/// (`to_name` / `from_name`).
pub trait EnumInt: Copy + Eq + 'static {
    /// Underlying integer discriminant type (`u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`).
    type Repr: Copy + Eq;

    /// Total number of declared variants (`VARIANTS.len()`).
    const COUNT: usize;

    /// `true` iff variant discriminants form the dense contiguous range `MIN..=MAX` in exact
    /// ascending order inside [`Self::VARIANTS`].
    const IS_CONTIGUOUS: bool;

    /// Minimum declared discriminant value.
    const MIN: Self::Repr;

    /// Maximum declared discriminant value.
    const MAX: Self::Repr;

    /// All declared variants of `Self`. For contiguous enums (`IS_CONTIGUOUS == true`), ordered
    /// ascending by discriminant (`MIN..=MAX`) so [`from_int_contiguous`] indexes in O(1).
    const VARIANTS: &'static [Self];

    /// Canonical type name reported inside [`InvalidDiscriminant`].
    const ENUM_NAME: &'static str = core::any::type_name::<Self>();

    /// Converts `self` losslessly to its underlying integer discriminant.
    fn to_int(self) -> Self::Repr;

    /// Converts a raw integer discriminant into `Self`, or returns [`InvalidDiscriminant`] when
    /// `raw` does not match any variant.
    fn from_int(raw: Self::Repr) -> Result<Self, InvalidDiscriminant<Self::Repr>>;

    /// Returns the canonical variant name of `self`.
    fn to_name(self) -> &'static str;

    /// Parses a canonical variant name into `Self`, returning `None` if unknown.
    fn from_name(name: &str) -> Option<Self>;
}

/// O(1) single-bounds-check table lookup for contiguous [`EnumInt`] types whose [`EnumInt::VARIANTS`]
/// slice covers `E::MIN..=E::MAX` in ascending order.
#[inline]
pub fn from_int_contiguous<E>(raw: E::Repr) -> Result<E, InvalidDiscriminant<E::Repr>>
where
    E: EnumInt,
    E::Repr: DiscriminantInt,
{
    if !E::IS_CONTIGUOUS || raw < E::MIN || raw > E::MAX {
        return Err(InvalidDiscriminant::new(raw, E::ENUM_NAME));
    }
    let Some(idx) = raw.offset_from(E::MIN) else {
        return Err(InvalidDiscriminant::new(raw, E::ENUM_NAME));
    };
    let Some(&variant) = E::VARIANTS.get(idx) else {
        return Err(InvalidDiscriminant::new(raw, E::ENUM_NAME));
    };
    if variant.to_int() != raw {
        return Err(InvalidDiscriminant::new(raw, E::ENUM_NAME));
    }
    Ok(variant)
}

/// O(log N) binary search over a strictly ascending `(Repr, E)` lookup table for sparse
/// [`EnumInt`] types (such as HTTP status codes `200, 404, 500`).
#[inline]
pub fn from_int_sparse<E>(
    sorted_table: &[(E::Repr, E)],
    raw: E::Repr,
) -> Result<E, InvalidDiscriminant<E::Repr>>
where
    E: EnumInt,
    E::Repr: Ord,
{
    match sorted_table.binary_search_by_key(&raw, |&(disc, _)| disc) {
        Ok(idx) => match sorted_table.get(idx) {
            Some(&(_, variant)) => Ok(variant),
            None => Err(InvalidDiscriminant::new(raw, E::ENUM_NAME)),
        },
        Err(_) => Err(InvalidDiscriminant::new(raw, E::ENUM_NAME)),
    }
}

/// Linear scan over [`EnumInt::VARIANTS`] matching `name` against [`EnumInt::to_name`].
#[inline]
#[must_use]
pub fn from_name_table<E: EnumInt>(name: &str) -> Option<E> {
    for &variant in E::VARIANTS {
        if variant.to_name() == name {
            return Some(variant);
        }
    }
    None
}

/// Converts any [`EnumInt`] value losslessly to its integer discriminant.
#[inline]
#[must_use]
pub fn to_int<E: EnumInt>(value: E) -> E::Repr {
    value.to_int()
}

/// Converts a raw integer discriminant into `E`, returning [`InvalidDiscriminant`] on unknown tags.
#[inline]
pub fn from_int<E: EnumInt>(raw: E::Repr) -> Result<E, InvalidDiscriminant<E::Repr>> {
    E::from_int(raw)
}

/// Returns the canonical variant name of `value`.
#[inline]
#[must_use]
pub fn to_name<E: EnumInt>(value: E) -> &'static str {
    value.to_name()
}

/// Parses a canonical variant name into `E`.
#[inline]
#[must_use]
pub fn from_name<E: EnumInt>(name: &str) -> Option<E> {
    E::from_name(name)
}

#[cfg(test)]
mod tests {
    use super::{
        DiscriminantInt, EnumInt, InvalidDiscriminant, from_int, from_int_contiguous,
        from_int_sparse, from_name, from_name_table, to_int, to_name,
    };

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum LogLevel {
        Trace,
        Debug,
        Info,
        Warn,
        Error,
    }

    impl EnumInt for LogLevel {
        type Repr = u8;
        const COUNT: usize = 5;
        const IS_CONTIGUOUS: bool = true;
        const MIN: u8 = 0;
        const MAX: u8 = 4;
        const VARIANTS: &'static [Self] = &[
            Self::Trace,
            Self::Debug,
            Self::Info,
            Self::Warn,
            Self::Error,
        ];
        const ENUM_NAME: &'static str = "LogLevel";

        fn to_int(self) -> u8 {
            match self {
                Self::Trace => 0,
                Self::Debug => 1,
                Self::Info => 2,
                Self::Warn => 3,
                Self::Error => 4,
            }
        }

        fn from_int(raw: u8) -> Result<Self, InvalidDiscriminant<u8>> {
            from_int_contiguous(raw)
        }

        fn to_name(self) -> &'static str {
            match self {
                Self::Trace => "Trace",
                Self::Debug => "Debug",
                Self::Info => "Info",
                Self::Warn => "Warn",
                Self::Error => "Error",
            }
        }

        fn from_name(name: &str) -> Option<Self> {
            from_name_table(name)
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum HttpStatus {
        Ok,
        NotFound,
        InternalError,
    }

    const HTTP_STATUS_TABLE: &[(u16, HttpStatus)] = &[
        (200, HttpStatus::Ok),
        (404, HttpStatus::NotFound),
        (500, HttpStatus::InternalError),
    ];

    impl EnumInt for HttpStatus {
        type Repr = u16;
        const COUNT: usize = 3;
        const IS_CONTIGUOUS: bool = false;
        const MIN: u16 = 200;
        const MAX: u16 = 500;
        const VARIANTS: &'static [Self] =
            &[Self::Ok, Self::NotFound, Self::InternalError];
        const ENUM_NAME: &'static str = "HttpStatus";

        fn to_int(self) -> u16 {
            match self {
                Self::Ok => 200,
                Self::NotFound => 404,
                Self::InternalError => 500,
            }
        }

        fn from_int(raw: u16) -> Result<Self, InvalidDiscriminant<u16>> {
            from_int_sparse(HTTP_STATUS_TABLE, raw)
        }

        fn to_name(self) -> &'static str {
            match self {
                Self::Ok => "Ok",
                Self::NotFound => "NotFound",
                Self::InternalError => "InternalError",
            }
        }

        fn from_name(name: &str) -> Option<Self> {
            from_name_table(name)
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum SignedBias {
        NegTwo,
        NegOne,
        Zero,
        PosOne,
    }

    impl EnumInt for SignedBias {
        type Repr = i8;
        const COUNT: usize = 4;
        const IS_CONTIGUOUS: bool = true;
        const MIN: i8 = -2;
        const MAX: i8 = 1;
        const VARIANTS: &'static [Self] =
            &[Self::NegTwo, Self::NegOne, Self::Zero, Self::PosOne];
        const ENUM_NAME: &'static str = "SignedBias";

        fn to_int(self) -> i8 {
            match self {
                Self::NegTwo => -2,
                Self::NegOne => -1,
                Self::Zero => 0,
                Self::PosOne => 1,
            }
        }

        fn from_int(raw: i8) -> Result<Self, InvalidDiscriminant<i8>> {
            from_int_contiguous(raw)
        }

        fn to_name(self) -> &'static str {
            match self {
                Self::NegTwo => "NegTwo",
                Self::NegOne => "NegOne",
                Self::Zero => "Zero",
                Self::PosOne => "PosOne",
            }
        }

        fn from_name(name: &str) -> Option<Self> {
            from_name_table(name)
        }
    }

    #[test]
    fn contiguous_enum_roundtrips_and_rejects_out_of_range() {
        assert_eq!(LogLevel::COUNT, 5);
        assert!(LogLevel::IS_CONTIGUOUS);
        assert_eq!(LogLevel::MIN, 0);
        assert_eq!(LogLevel::MAX, 4);
        assert_eq!(LogLevel::VARIANTS.len(), 5);

        for (idx, &variant) in LogLevel::VARIANTS.iter().enumerate() {
            let expected_raw = u8::try_from(idx).expect("index fits u8");
            assert_eq!(to_int(variant), expected_raw);
            assert_eq!(from_int::<LogLevel>(expected_raw), Ok(variant));
            let name = to_name(variant);
            assert_eq!(from_name::<LogLevel>(name), Some(variant));
        }

        assert_eq!(
            from_int::<LogLevel>(5),
            Err(InvalidDiscriminant::new(5, "LogLevel"))
        );
        assert_eq!(
            from_int::<LogLevel>(255),
            Err(InvalidDiscriminant::new(255, "LogLevel"))
        );
        assert_eq!(from_name::<LogLevel>("Fatal"), None);
    }

    #[test]
    fn sparse_enum_binary_search_roundtrips_and_rejects_gaps() {
        assert_eq!(HttpStatus::COUNT, 3);
        assert!(!HttpStatus::IS_CONTIGUOUS);
        assert_eq!(HttpStatus::MIN, 200);
        assert_eq!(HttpStatus::MAX, 500);
        assert_eq!(HttpStatus::VARIANTS.len(), 3);

        assert_eq!(to_int(HttpStatus::Ok), 200);
        assert_eq!(to_int(HttpStatus::NotFound), 404);
        assert_eq!(to_int(HttpStatus::InternalError), 500);

        assert_eq!(from_int::<HttpStatus>(200), Ok(HttpStatus::Ok));
        assert_eq!(from_int::<HttpStatus>(404), Ok(HttpStatus::NotFound));
        assert_eq!(from_int::<HttpStatus>(500), Ok(HttpStatus::InternalError));

        // Gap values inside MIN..=MAX and values outside bounds are all rejected losslessly.
        for bad in [0u16, 199, 201, 302, 403, 405, 501, u16::MAX] {
            let err = from_int::<HttpStatus>(bad).unwrap_err();
            assert_eq!(err.raw(), bad);
            assert_eq!(err.enum_name(), "HttpStatus");
        }

        assert_eq!(to_name(HttpStatus::NotFound), "NotFound");
        assert_eq!(from_name::<HttpStatus>("InternalError"), Some(HttpStatus::InternalError));
        assert_eq!(from_name::<HttpStatus>("Teapot"), None);
    }

    #[test]
    fn signed_contiguous_enum_and_discriminant_wire_roundtrip() {
        assert_eq!(from_int::<SignedBias>(-2), Ok(SignedBias::NegTwo));
        assert_eq!(from_int::<SignedBias>(0), Ok(SignedBias::Zero));
        assert_eq!(from_int::<SignedBias>(1), Ok(SignedBias::PosOne));
        assert_eq!(
            from_int::<SignedBias>(-3),
            Err(InvalidDiscriminant::new(-3, "SignedBias"))
        );
        assert_eq!(
            from_int::<SignedBias>(2),
            Err(InvalidDiscriminant::new(2, "SignedBias"))
        );

        let mut buf = [0u8; 4];
        assert!(DiscriminantInt::write_le(-42i32, &mut buf).is_some());
        assert_eq!(i32::read_le(&buf), Some(-42i32));
        assert_eq!(i8::MAX.offset_from(i8::MIN), Some(255));
        assert_eq!(i8::MIN.offset_from(i8::MAX), None);
        // Lossless u64::MAX diagnostic widening (never saturates to i64::MAX).
        assert_eq!(u64::MAX.to_diagnostic_i128(), i128::from(u64::MAX));
    }
}
