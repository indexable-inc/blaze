//! Checked and saturating conversions share one range check per target.

use super::{Cast, Narrow, Narrowed, Saturate, Value, resize_le};

// Every target minimum fits in i128 and every maximum fits in u128.
// Compare negative values only to the minimum. Nonnegative signed values
// have the same representation in u128, even when the target is u128.
#[inline(always)]
const fn checked_bytes<const N: usize>(value: Value, min: i128, max: u128) -> Option<[u8; N]> {
    let bytes = match value {
        Value::Unsigned(wide) if wide <= max => wide.to_le_bytes(),
        Value::Signed(wide) if wide < 0 && wide >= min => wide.to_le_bytes(),
        Value::Signed(wide) if wide >= 0 && u128::from_le_bytes(wide.to_le_bytes()) <= max => wide.to_le_bytes(),
        Value::Unsigned(_) | Value::Signed(_) => return None,
    };
    Some(resize_le(&bytes, 0))
}

#[inline(always)]
const fn clamp<T: Copy>(result: Result<T, Narrowed>, min: T, max: T) -> T {
    match result {
        Ok(value) => value,
        Err(Narrowed { value: Value::Signed(wide), .. }) if wide < 0 => min,
        Err(_) => max,
    }
}

#[inline(always)]
const fn to_u8(value: Value, from: &'static str) -> Result<u8, Narrowed> {
    const MIN: i128 = 0;
    const MAX: u128 = Cast::<u8, u128>::widen(u8::MAX);
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(u8::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "u8" }),
    }
}

#[inline(always)]
const fn to_u16(value: Value, from: &'static str) -> Result<u16, Narrowed> {
    const MIN: i128 = 0;
    const MAX: u128 = Cast::<u16, u128>::widen(u16::MAX);
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(u16::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "u16" }),
    }
}

#[inline(always)]
const fn to_u32(value: Value, from: &'static str) -> Result<u32, Narrowed> {
    const MIN: i128 = 0;
    const MAX: u128 = Cast::<u32, u128>::widen(u32::MAX);
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(u32::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "u32" }),
    }
}

#[inline(always)]
const fn to_u64(value: Value, from: &'static str) -> Result<u64, Narrowed> {
    const MIN: i128 = 0;
    const MAX: u128 = Cast::<u64, u128>::widen(u64::MAX);
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(u64::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "u64" }),
    }
}

#[inline(always)]
const fn to_u128(value: Value, from: &'static str) -> Result<u128, Narrowed> {
    const MIN: i128 = 0;
    const MAX: u128 = u128::MAX;
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(u128::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "u128" }),
    }
}

#[inline(always)]
const fn to_usize(value: Value, from: &'static str) -> Result<usize, Narrowed> {
    const MIN: i128 = 0;
    const MAX: u128 = Cast::<usize, u128>::widen(usize::MAX);
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(usize::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "usize" }),
    }
}

#[inline(always)]
const fn to_i8(value: Value, from: &'static str) -> Result<i8, Narrowed> {
    const MIN: i128 = Cast::<i8, i128>::widen(i8::MIN);
    const MAX: u128 = u128::from_le_bytes(resize_le(&i8::MAX.to_le_bytes(), 0));
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(i8::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "i8" }),
    }
}

#[inline(always)]
const fn to_i16(value: Value, from: &'static str) -> Result<i16, Narrowed> {
    const MIN: i128 = Cast::<i16, i128>::widen(i16::MIN);
    const MAX: u128 = u128::from_le_bytes(resize_le(&i16::MAX.to_le_bytes(), 0));
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(i16::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "i16" }),
    }
}

#[inline(always)]
const fn to_i32(value: Value, from: &'static str) -> Result<i32, Narrowed> {
    const MIN: i128 = Cast::<i32, i128>::widen(i32::MIN);
    const MAX: u128 = u128::from_le_bytes(resize_le(&i32::MAX.to_le_bytes(), 0));
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(i32::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "i32" }),
    }
}

#[inline(always)]
const fn to_i64(value: Value, from: &'static str) -> Result<i64, Narrowed> {
    const MIN: i128 = Cast::<i64, i128>::widen(i64::MIN);
    const MAX: u128 = u128::from_le_bytes(resize_le(&i64::MAX.to_le_bytes(), 0));
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(i64::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "i64" }),
    }
}

#[inline(always)]
const fn to_i128(value: Value, from: &'static str) -> Result<i128, Narrowed> {
    const MIN: i128 = i128::MIN;
    const MAX: u128 = u128::from_le_bytes(resize_le(&i128::MAX.to_le_bytes(), 0));
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(i128::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "i128" }),
    }
}

#[inline(always)]
const fn to_isize(value: Value, from: &'static str) -> Result<isize, Narrowed> {
    const MIN: i128 = Cast::<isize, i128>::widen(isize::MIN);
    const MAX: u128 = u128::from_le_bytes(resize_le(&isize::MAX.to_le_bytes(), 0));
    match checked_bytes(value, MIN, MAX) {
        Some(bytes) => Ok(isize::from_le_bytes(bytes)),
        None => Err(Narrowed { value, from, to: "isize" }),
    }
}

impl Cast<u8, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u8) -> Result<i8, Narrowed> {
        to_i8(Value::Unsigned(Cast::<u8, u128>::widen(x)), "u8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u8) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u8) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u8 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for u8 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<u8, i8>::narrow(self)
    }
}

impl Saturate<i8> for u8 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<u8, i8>::saturate(self)
    }
}

impl Cast<u16, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u16) -> Result<u8, Narrowed> {
        to_u8(Value::Unsigned(Cast::<u16, u128>::widen(x)), "u16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u16) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u16) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u16 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for u16 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<u16, u8>::narrow(self)
    }
}

impl Saturate<u8> for u16 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<u16, u8>::saturate(self)
    }
}

impl Cast<u16, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u16) -> Result<i8, Narrowed> {
        to_i8(Value::Unsigned(Cast::<u16, u128>::widen(x)), "u16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u16) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u16) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u16 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for u16 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<u16, i8>::narrow(self)
    }
}

impl Saturate<i8> for u16 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<u16, i8>::saturate(self)
    }
}

impl Cast<u16, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u16) -> Result<i16, Narrowed> {
        to_i16(Value::Unsigned(Cast::<u16, u128>::widen(x)), "u16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u16) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u16) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u16 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for u16 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<u16, i16>::narrow(self)
    }
}

impl Saturate<i16> for u16 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<u16, i16>::saturate(self)
    }
}

impl Cast<u32, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u32) -> Result<u8, Narrowed> {
        to_u8(Value::Unsigned(Cast::<u32, u128>::widen(x)), "u32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u32) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u32) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u32 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for u32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<u32, u8>::narrow(self)
    }
}

impl Saturate<u8> for u32 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<u32, u8>::saturate(self)
    }
}

impl Cast<u32, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u32) -> Result<u16, Narrowed> {
        to_u16(Value::Unsigned(Cast::<u32, u128>::widen(x)), "u32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u32) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u32) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u32 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for u32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<u32, u16>::narrow(self)
    }
}

impl Saturate<u16> for u32 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<u32, u16>::saturate(self)
    }
}

impl Cast<u32, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u32) -> Result<i8, Narrowed> {
        to_i8(Value::Unsigned(Cast::<u32, u128>::widen(x)), "u32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u32) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u32) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u32 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for u32 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<u32, i8>::narrow(self)
    }
}

impl Saturate<i8> for u32 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<u32, i8>::saturate(self)
    }
}

impl Cast<u32, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u32) -> Result<i16, Narrowed> {
        to_i16(Value::Unsigned(Cast::<u32, u128>::widen(x)), "u32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u32) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u32) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u32 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for u32 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<u32, i16>::narrow(self)
    }
}

impl Saturate<i16> for u32 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<u32, i16>::saturate(self)
    }
}

impl Cast<u32, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u32) -> Result<i32, Narrowed> {
        to_i32(Value::Unsigned(Cast::<u32, u128>::widen(x)), "u32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u32) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u32) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u32 value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for u32 {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<u32, i32>::narrow(self)
    }
}

impl Saturate<i32> for u32 {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<u32, i32>::saturate(self)
    }
}

impl Cast<u32, isize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u32) -> Result<isize, Narrowed> {
        to_isize(Value::Unsigned(Cast::<u32, u128>::widen(x)), "u32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u32) -> isize {
        clamp(Self::narrow(x), isize::MIN, isize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u32) -> isize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u32 value does not fit in isize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<isize> for u32 {
    #[inline(always)]
    fn narrowed(self) -> Result<isize, Narrowed> {
        Cast::<u32, isize>::narrow(self)
    }
}

impl Saturate<isize> for u32 {
    #[inline(always)]
    fn saturated(self) -> isize {
        Cast::<u32, isize>::saturate(self)
    }
}

impl Cast<u64, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<u8, Narrowed> {
        to_u8(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<u64, u8>::narrow(self)
    }
}

impl Saturate<u8> for u64 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<u64, u8>::saturate(self)
    }
}

impl Cast<u64, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<u16, Narrowed> {
        to_u16(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<u64, u16>::narrow(self)
    }
}

impl Saturate<u16> for u64 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<u64, u16>::saturate(self)
    }
}

impl Cast<u64, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<u32, Narrowed> {
        to_u32(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<u64, u32>::narrow(self)
    }
}

impl Saturate<u32> for u64 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<u64, u32>::saturate(self)
    }
}

impl Cast<u64, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<usize, Narrowed> {
        to_usize(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<u64, usize>::narrow(self)
    }
}

impl Saturate<usize> for u64 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<u64, usize>::saturate(self)
    }
}

impl Cast<u64, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<i8, Narrowed> {
        to_i8(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<u64, i8>::narrow(self)
    }
}

impl Saturate<i8> for u64 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<u64, i8>::saturate(self)
    }
}

impl Cast<u64, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<i16, Narrowed> {
        to_i16(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<u64, i16>::narrow(self)
    }
}

impl Saturate<i16> for u64 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<u64, i16>::saturate(self)
    }
}

impl Cast<u64, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<i32, Narrowed> {
        to_i32(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<u64, i32>::narrow(self)
    }
}

impl Saturate<i32> for u64 {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<u64, i32>::saturate(self)
    }
}

impl Cast<u64, i64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<i64, Narrowed> {
        to_i64(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> i64 {
        clamp(Self::narrow(x), i64::MIN, i64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> i64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in i64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i64> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i64, Narrowed> {
        Cast::<u64, i64>::narrow(self)
    }
}

impl Saturate<i64> for u64 {
    #[inline(always)]
    fn saturated(self) -> i64 {
        Cast::<u64, i64>::saturate(self)
    }
}

impl Cast<u64, isize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u64) -> Result<isize, Narrowed> {
        to_isize(Value::Unsigned(Cast::<u64, u128>::widen(x)), "u64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u64) -> isize {
        clamp(Self::narrow(x), isize::MIN, isize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u64) -> isize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u64 value does not fit in isize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<isize> for u64 {
    #[inline(always)]
    fn narrowed(self) -> Result<isize, Narrowed> {
        Cast::<u64, isize>::narrow(self)
    }
}

impl Saturate<isize> for u64 {
    #[inline(always)]
    fn saturated(self) -> isize {
        Cast::<u64, isize>::saturate(self)
    }
}

impl Cast<u128, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<u8, Narrowed> {
        to_u8(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<u128, u8>::narrow(self)
    }
}

impl Saturate<u8> for u128 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<u128, u8>::saturate(self)
    }
}

impl Cast<u128, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<u16, Narrowed> {
        to_u16(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<u128, u16>::narrow(self)
    }
}

impl Saturate<u16> for u128 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<u128, u16>::saturate(self)
    }
}

impl Cast<u128, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<u32, Narrowed> {
        to_u32(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<u128, u32>::narrow(self)
    }
}

impl Saturate<u32> for u128 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<u128, u32>::saturate(self)
    }
}

impl Cast<u128, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<u64, Narrowed> {
        to_u64(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<u128, u64>::narrow(self)
    }
}

impl Saturate<u64> for u128 {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<u128, u64>::saturate(self)
    }
}

impl Cast<u128, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<usize, Narrowed> {
        to_usize(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<u128, usize>::narrow(self)
    }
}

impl Saturate<usize> for u128 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<u128, usize>::saturate(self)
    }
}

impl Cast<u128, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<i8, Narrowed> {
        to_i8(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<u128, i8>::narrow(self)
    }
}

impl Saturate<i8> for u128 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<u128, i8>::saturate(self)
    }
}

impl Cast<u128, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<i16, Narrowed> {
        to_i16(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<u128, i16>::narrow(self)
    }
}

impl Saturate<i16> for u128 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<u128, i16>::saturate(self)
    }
}

impl Cast<u128, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<i32, Narrowed> {
        to_i32(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<u128, i32>::narrow(self)
    }
}

impl Saturate<i32> for u128 {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<u128, i32>::saturate(self)
    }
}

impl Cast<u128, i64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<i64, Narrowed> {
        to_i64(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> i64 {
        clamp(Self::narrow(x), i64::MIN, i64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> i64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in i64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i64> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i64, Narrowed> {
        Cast::<u128, i64>::narrow(self)
    }
}

impl Saturate<i64> for u128 {
    #[inline(always)]
    fn saturated(self) -> i64 {
        Cast::<u128, i64>::saturate(self)
    }
}

impl Cast<u128, i128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<i128, Narrowed> {
        to_i128(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> i128 {
        clamp(Self::narrow(x), i128::MIN, i128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> i128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in i128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i128> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i128, Narrowed> {
        Cast::<u128, i128>::narrow(self)
    }
}

impl Saturate<i128> for u128 {
    #[inline(always)]
    fn saturated(self) -> i128 {
        Cast::<u128, i128>::saturate(self)
    }
}

impl Cast<u128, isize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: u128) -> Result<isize, Narrowed> {
        to_isize(Value::Unsigned(x), "u128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: u128) -> isize {
        clamp(Self::narrow(x), isize::MIN, isize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: u128) -> isize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a u128 value does not fit in isize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<isize> for u128 {
    #[inline(always)]
    fn narrowed(self) -> Result<isize, Narrowed> {
        Cast::<u128, isize>::narrow(self)
    }
}

impl Saturate<isize> for u128 {
    #[inline(always)]
    fn saturated(self) -> isize {
        Cast::<u128, isize>::saturate(self)
    }
}

impl Cast<usize, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<u8, Narrowed> {
        to_u8(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<usize, u8>::narrow(self)
    }
}

impl Saturate<u8> for usize {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<usize, u8>::saturate(self)
    }
}

impl Cast<usize, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<u16, Narrowed> {
        to_u16(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<usize, u16>::narrow(self)
    }
}

impl Saturate<u16> for usize {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<usize, u16>::saturate(self)
    }
}

impl Cast<usize, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<u32, Narrowed> {
        to_u32(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<usize, u32>::narrow(self)
    }
}

impl Saturate<u32> for usize {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<usize, u32>::saturate(self)
    }
}

impl Cast<usize, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<i8, Narrowed> {
        to_i8(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<usize, i8>::narrow(self)
    }
}

impl Saturate<i8> for usize {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<usize, i8>::saturate(self)
    }
}

impl Cast<usize, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<i16, Narrowed> {
        to_i16(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<usize, i16>::narrow(self)
    }
}

impl Saturate<i16> for usize {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<usize, i16>::saturate(self)
    }
}

impl Cast<usize, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<i32, Narrowed> {
        to_i32(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<usize, i32>::narrow(self)
    }
}

impl Saturate<i32> for usize {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<usize, i32>::saturate(self)
    }
}

impl Cast<usize, i64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<i64, Narrowed> {
        to_i64(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> i64 {
        clamp(Self::narrow(x), i64::MIN, i64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> i64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in i64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i64> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<i64, Narrowed> {
        Cast::<usize, i64>::narrow(self)
    }
}

impl Saturate<i64> for usize {
    #[inline(always)]
    fn saturated(self) -> i64 {
        Cast::<usize, i64>::saturate(self)
    }
}

impl Cast<usize, isize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: usize) -> Result<isize, Narrowed> {
        to_isize(Value::Unsigned(Cast::<usize, u128>::widen(x)), "usize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: usize) -> isize {
        clamp(Self::narrow(x), isize::MIN, isize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: usize) -> isize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a usize value does not fit in isize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<isize> for usize {
    #[inline(always)]
    fn narrowed(self) -> Result<isize, Narrowed> {
        Cast::<usize, isize>::narrow(self)
    }
}

impl Saturate<isize> for usize {
    #[inline(always)]
    fn saturated(self) -> isize {
        Cast::<usize, isize>::saturate(self)
    }
}

impl Cast<i8, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i8) -> Result<u8, Narrowed> {
        to_u8(Value::Signed(Cast::<i8, i128>::widen(x)), "i8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i8) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i8) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i8 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for i8 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<i8, u8>::narrow(self)
    }
}

impl Saturate<u8> for i8 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<i8, u8>::saturate(self)
    }
}

impl Cast<i8, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i8) -> Result<u16, Narrowed> {
        to_u16(Value::Signed(Cast::<i8, i128>::widen(x)), "i8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i8) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i8) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i8 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for i8 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<i8, u16>::narrow(self)
    }
}

impl Saturate<u16> for i8 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<i8, u16>::saturate(self)
    }
}

impl Cast<i8, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i8) -> Result<u32, Narrowed> {
        to_u32(Value::Signed(Cast::<i8, i128>::widen(x)), "i8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i8) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i8) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i8 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for i8 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<i8, u32>::narrow(self)
    }
}

impl Saturate<u32> for i8 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<i8, u32>::saturate(self)
    }
}

impl Cast<i8, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i8) -> Result<u64, Narrowed> {
        to_u64(Value::Signed(Cast::<i8, i128>::widen(x)), "i8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i8) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i8) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i8 value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for i8 {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<i8, u64>::narrow(self)
    }
}

impl Saturate<u64> for i8 {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<i8, u64>::saturate(self)
    }
}

impl Cast<i8, u128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i8) -> Result<u128, Narrowed> {
        to_u128(Value::Signed(Cast::<i8, i128>::widen(x)), "i8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i8) -> u128 {
        clamp(Self::narrow(x), u128::MIN, u128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i8) -> u128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i8 value does not fit in u128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u128> for i8 {
    #[inline(always)]
    fn narrowed(self) -> Result<u128, Narrowed> {
        Cast::<i8, u128>::narrow(self)
    }
}

impl Saturate<u128> for i8 {
    #[inline(always)]
    fn saturated(self) -> u128 {
        Cast::<i8, u128>::saturate(self)
    }
}

impl Cast<i8, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i8) -> Result<usize, Narrowed> {
        to_usize(Value::Signed(Cast::<i8, i128>::widen(x)), "i8")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i8) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i8) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i8 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for i8 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<i8, usize>::narrow(self)
    }
}

impl Saturate<usize> for i8 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<i8, usize>::saturate(self)
    }
}

impl Cast<i16, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<u8, Narrowed> {
        to_u8(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<i16, u8>::narrow(self)
    }
}

impl Saturate<u8> for i16 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<i16, u8>::saturate(self)
    }
}

impl Cast<i16, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<u16, Narrowed> {
        to_u16(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<i16, u16>::narrow(self)
    }
}

impl Saturate<u16> for i16 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<i16, u16>::saturate(self)
    }
}

impl Cast<i16, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<u32, Narrowed> {
        to_u32(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<i16, u32>::narrow(self)
    }
}

impl Saturate<u32> for i16 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<i16, u32>::saturate(self)
    }
}

impl Cast<i16, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<u64, Narrowed> {
        to_u64(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<i16, u64>::narrow(self)
    }
}

impl Saturate<u64> for i16 {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<i16, u64>::saturate(self)
    }
}

impl Cast<i16, u128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<u128, Narrowed> {
        to_u128(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> u128 {
        clamp(Self::narrow(x), u128::MIN, u128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> u128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in u128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u128> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<u128, Narrowed> {
        Cast::<i16, u128>::narrow(self)
    }
}

impl Saturate<u128> for i16 {
    #[inline(always)]
    fn saturated(self) -> u128 {
        Cast::<i16, u128>::saturate(self)
    }
}

impl Cast<i16, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<usize, Narrowed> {
        to_usize(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<i16, usize>::narrow(self)
    }
}

impl Saturate<usize> for i16 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<i16, usize>::saturate(self)
    }
}

impl Cast<i16, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i16) -> Result<i8, Narrowed> {
        to_i8(Value::Signed(Cast::<i16, i128>::widen(x)), "i16")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i16) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i16) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i16 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for i16 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<i16, i8>::narrow(self)
    }
}

impl Saturate<i8> for i16 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<i16, i8>::saturate(self)
    }
}

impl Cast<i32, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<u8, Narrowed> {
        to_u8(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<i32, u8>::narrow(self)
    }
}

impl Saturate<u8> for i32 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<i32, u8>::saturate(self)
    }
}

impl Cast<i32, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<u16, Narrowed> {
        to_u16(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<i32, u16>::narrow(self)
    }
}

impl Saturate<u16> for i32 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<i32, u16>::saturate(self)
    }
}

impl Cast<i32, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<u32, Narrowed> {
        to_u32(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<i32, u32>::narrow(self)
    }
}

impl Saturate<u32> for i32 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<i32, u32>::saturate(self)
    }
}

impl Cast<i32, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<u64, Narrowed> {
        to_u64(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<i32, u64>::narrow(self)
    }
}

impl Saturate<u64> for i32 {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<i32, u64>::saturate(self)
    }
}

impl Cast<i32, u128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<u128, Narrowed> {
        to_u128(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> u128 {
        clamp(Self::narrow(x), u128::MIN, u128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> u128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in u128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u128> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<u128, Narrowed> {
        Cast::<i32, u128>::narrow(self)
    }
}

impl Saturate<u128> for i32 {
    #[inline(always)]
    fn saturated(self) -> u128 {
        Cast::<i32, u128>::saturate(self)
    }
}

impl Cast<i32, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<usize, Narrowed> {
        to_usize(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<i32, usize>::narrow(self)
    }
}

impl Saturate<usize> for i32 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<i32, usize>::saturate(self)
    }
}

impl Cast<i32, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<i8, Narrowed> {
        to_i8(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<i32, i8>::narrow(self)
    }
}

impl Saturate<i8> for i32 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<i32, i8>::saturate(self)
    }
}

impl Cast<i32, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i32) -> Result<i16, Narrowed> {
        to_i16(Value::Signed(Cast::<i32, i128>::widen(x)), "i32")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i32) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i32) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i32 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for i32 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<i32, i16>::narrow(self)
    }
}

impl Saturate<i16> for i32 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<i32, i16>::saturate(self)
    }
}

impl Cast<i64, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<u8, Narrowed> {
        to_u8(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<i64, u8>::narrow(self)
    }
}

impl Saturate<u8> for i64 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<i64, u8>::saturate(self)
    }
}

impl Cast<i64, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<u16, Narrowed> {
        to_u16(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<i64, u16>::narrow(self)
    }
}

impl Saturate<u16> for i64 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<i64, u16>::saturate(self)
    }
}

impl Cast<i64, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<u32, Narrowed> {
        to_u32(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<i64, u32>::narrow(self)
    }
}

impl Saturate<u32> for i64 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<i64, u32>::saturate(self)
    }
}

impl Cast<i64, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<u64, Narrowed> {
        to_u64(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<i64, u64>::narrow(self)
    }
}

impl Saturate<u64> for i64 {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<i64, u64>::saturate(self)
    }
}

impl Cast<i64, u128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<u128, Narrowed> {
        to_u128(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> u128 {
        clamp(Self::narrow(x), u128::MIN, u128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> u128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in u128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u128> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<u128, Narrowed> {
        Cast::<i64, u128>::narrow(self)
    }
}

impl Saturate<u128> for i64 {
    #[inline(always)]
    fn saturated(self) -> u128 {
        Cast::<i64, u128>::saturate(self)
    }
}

impl Cast<i64, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<usize, Narrowed> {
        to_usize(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<i64, usize>::narrow(self)
    }
}

impl Saturate<usize> for i64 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<i64, usize>::saturate(self)
    }
}

impl Cast<i64, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<i8, Narrowed> {
        to_i8(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<i64, i8>::narrow(self)
    }
}

impl Saturate<i8> for i64 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<i64, i8>::saturate(self)
    }
}

impl Cast<i64, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<i16, Narrowed> {
        to_i16(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<i64, i16>::narrow(self)
    }
}

impl Saturate<i16> for i64 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<i64, i16>::saturate(self)
    }
}

impl Cast<i64, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<i32, Narrowed> {
        to_i32(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<i64, i32>::narrow(self)
    }
}

impl Saturate<i32> for i64 {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<i64, i32>::saturate(self)
    }
}

impl Cast<i64, isize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i64) -> Result<isize, Narrowed> {
        to_isize(Value::Signed(Cast::<i64, i128>::widen(x)), "i64")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i64) -> isize {
        clamp(Self::narrow(x), isize::MIN, isize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i64) -> isize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i64 value does not fit in isize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<isize> for i64 {
    #[inline(always)]
    fn narrowed(self) -> Result<isize, Narrowed> {
        Cast::<i64, isize>::narrow(self)
    }
}

impl Saturate<isize> for i64 {
    #[inline(always)]
    fn saturated(self) -> isize {
        Cast::<i64, isize>::saturate(self)
    }
}

impl Cast<i128, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<u8, Narrowed> {
        to_u8(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<i128, u8>::narrow(self)
    }
}

impl Saturate<u8> for i128 {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<i128, u8>::saturate(self)
    }
}

impl Cast<i128, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<u16, Narrowed> {
        to_u16(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<i128, u16>::narrow(self)
    }
}

impl Saturate<u16> for i128 {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<i128, u16>::saturate(self)
    }
}

impl Cast<i128, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<u32, Narrowed> {
        to_u32(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<i128, u32>::narrow(self)
    }
}

impl Saturate<u32> for i128 {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<i128, u32>::saturate(self)
    }
}

impl Cast<i128, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<u64, Narrowed> {
        to_u64(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<i128, u64>::narrow(self)
    }
}

impl Saturate<u64> for i128 {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<i128, u64>::saturate(self)
    }
}

impl Cast<i128, u128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<u128, Narrowed> {
        to_u128(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> u128 {
        clamp(Self::narrow(x), u128::MIN, u128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> u128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in u128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u128> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<u128, Narrowed> {
        Cast::<i128, u128>::narrow(self)
    }
}

impl Saturate<u128> for i128 {
    #[inline(always)]
    fn saturated(self) -> u128 {
        Cast::<i128, u128>::saturate(self)
    }
}

impl Cast<i128, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<usize, Narrowed> {
        to_usize(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<i128, usize>::narrow(self)
    }
}

impl Saturate<usize> for i128 {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<i128, usize>::saturate(self)
    }
}

impl Cast<i128, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<i8, Narrowed> {
        to_i8(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<i128, i8>::narrow(self)
    }
}

impl Saturate<i8> for i128 {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<i128, i8>::saturate(self)
    }
}

impl Cast<i128, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<i16, Narrowed> {
        to_i16(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<i128, i16>::narrow(self)
    }
}

impl Saturate<i16> for i128 {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<i128, i16>::saturate(self)
    }
}

impl Cast<i128, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<i32, Narrowed> {
        to_i32(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<i128, i32>::narrow(self)
    }
}

impl Saturate<i32> for i128 {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<i128, i32>::saturate(self)
    }
}

impl Cast<i128, i64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<i64, Narrowed> {
        to_i64(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> i64 {
        clamp(Self::narrow(x), i64::MIN, i64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> i64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in i64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i64> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<i64, Narrowed> {
        Cast::<i128, i64>::narrow(self)
    }
}

impl Saturate<i64> for i128 {
    #[inline(always)]
    fn saturated(self) -> i64 {
        Cast::<i128, i64>::saturate(self)
    }
}

impl Cast<i128, isize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: i128) -> Result<isize, Narrowed> {
        to_isize(Value::Signed(x), "i128")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: i128) -> isize {
        clamp(Self::narrow(x), isize::MIN, isize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: i128) -> isize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a i128 value does not fit in isize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<isize> for i128 {
    #[inline(always)]
    fn narrowed(self) -> Result<isize, Narrowed> {
        Cast::<i128, isize>::narrow(self)
    }
}

impl Saturate<isize> for i128 {
    #[inline(always)]
    fn saturated(self) -> isize {
        Cast::<i128, isize>::saturate(self)
    }
}

impl Cast<isize, u8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<u8, Narrowed> {
        to_u8(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> u8 {
        clamp(Self::narrow(x), u8::MIN, u8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> u8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in u8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u8> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<u8, Narrowed> {
        Cast::<isize, u8>::narrow(self)
    }
}

impl Saturate<u8> for isize {
    #[inline(always)]
    fn saturated(self) -> u8 {
        Cast::<isize, u8>::saturate(self)
    }
}

impl Cast<isize, u16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<u16, Narrowed> {
        to_u16(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> u16 {
        clamp(Self::narrow(x), u16::MIN, u16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> u16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in u16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u16> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<u16, Narrowed> {
        Cast::<isize, u16>::narrow(self)
    }
}

impl Saturate<u16> for isize {
    #[inline(always)]
    fn saturated(self) -> u16 {
        Cast::<isize, u16>::saturate(self)
    }
}

impl Cast<isize, u32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<u32, Narrowed> {
        to_u32(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> u32 {
        clamp(Self::narrow(x), u32::MIN, u32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> u32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in u32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u32> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<u32, Narrowed> {
        Cast::<isize, u32>::narrow(self)
    }
}

impl Saturate<u32> for isize {
    #[inline(always)]
    fn saturated(self) -> u32 {
        Cast::<isize, u32>::saturate(self)
    }
}

impl Cast<isize, u64> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<u64, Narrowed> {
        to_u64(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> u64 {
        clamp(Self::narrow(x), u64::MIN, u64::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> u64 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in u64 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u64> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<u64, Narrowed> {
        Cast::<isize, u64>::narrow(self)
    }
}

impl Saturate<u64> for isize {
    #[inline(always)]
    fn saturated(self) -> u64 {
        Cast::<isize, u64>::saturate(self)
    }
}

impl Cast<isize, u128> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<u128, Narrowed> {
        to_u128(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> u128 {
        clamp(Self::narrow(x), u128::MIN, u128::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> u128 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in u128 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<u128> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<u128, Narrowed> {
        Cast::<isize, u128>::narrow(self)
    }
}

impl Saturate<u128> for isize {
    #[inline(always)]
    fn saturated(self) -> u128 {
        Cast::<isize, u128>::saturate(self)
    }
}

impl Cast<isize, usize> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<usize, Narrowed> {
        to_usize(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> usize {
        clamp(Self::narrow(x), usize::MIN, usize::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> usize {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in usize (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<usize> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<usize, Narrowed> {
        Cast::<isize, usize>::narrow(self)
    }
}

impl Saturate<usize> for isize {
    #[inline(always)]
    fn saturated(self) -> usize {
        Cast::<isize, usize>::saturate(self)
    }
}

impl Cast<isize, i8> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<i8, Narrowed> {
        to_i8(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> i8 {
        clamp(Self::narrow(x), i8::MIN, i8::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> i8 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in i8 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i8> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<i8, Narrowed> {
        Cast::<isize, i8>::narrow(self)
    }
}

impl Saturate<i8> for isize {
    #[inline(always)]
    fn saturated(self) -> i8 {
        Cast::<isize, i8>::saturate(self)
    }
}

impl Cast<isize, i16> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<i16, Narrowed> {
        to_i16(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> i16 {
        clamp(Self::narrow(x), i16::MIN, i16::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> i16 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in i16 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i16> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<i16, Narrowed> {
        Cast::<isize, i16>::narrow(self)
    }
}

impl Saturate<i16> for isize {
    #[inline(always)]
    fn saturated(self) -> i16 {
        Cast::<isize, i16>::saturate(self)
    }
}

impl Cast<isize, i32> {
    /// The same value, or a [`Narrowed`] naming it.
    #[inline(always)]
    pub const fn narrow(x: isize) -> Result<i32, Narrowed> {
        to_i32(Value::Signed(Cast::<isize, i128>::widen(x)), "isize")
    }

    /// The value clamped to the target's range.
    #[inline(always)]
    pub const fn saturate(x: isize) -> i32 {
        clamp(Self::narrow(x), i32::MIN, i32::MAX)
    }

    /// Panics at the caller if the value does not fit.
    #[inline(always)]
    #[track_caller]
    pub const fn narrow_or_stop(x: isize) -> i32 {
        match Self::narrow(x) {
            Ok(value) => value,
            Err(_) => panic!(
                "blaze_int: narrow_or_stop: a isize value does not fit in i32 (an invariant the caller states was broken)"
            ),
        }
    }
}

impl Narrow<i32> for isize {
    #[inline(always)]
    fn narrowed(self) -> Result<i32, Narrowed> {
        Cast::<isize, i32>::narrow(self)
    }
}

impl Saturate<i32> for isize {
    #[inline(always)]
    fn saturated(self) -> i32 {
        Cast::<isize, i32>::saturate(self)
    }
}
