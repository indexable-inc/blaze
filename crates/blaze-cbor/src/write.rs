//! Heads appended in their shortest form (moved from blaze-watch's `cbor`).

use core::alloc::Allocator;

use blaze_data::Int;
use blaze_own::{Int as _, Vec};

use crate::{major, wide};

pub(crate) const FALSE: u8 = 0xf4;
pub(crate) const TRUE: u8 = 0xf5;
pub(crate) const NULL: u8 = 0xf6;
pub(crate) const HALF: u8 = 0xf9;
pub(crate) const SINGLE: u8 = 0xfa;
pub(crate) const DOUBLE: u8 = 0xfb;
/// The one NaN written, as a half.
pub(crate) const NAN_HALF: u16 = 0x7e00;

/// A head of `major` and `n` in its shortest form, for a sink that is not a blaze-own `Vec`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Head {
    bytes: HeadBytes,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum HeadBytes {
    Inline([u8; 1]),
    Byte([u8; 2]),
    Short([u8; 3]),
    Word([u8; 5]),
    Long([u8; 9]),
}

impl Head {
    pub fn new(major: u8, n: u64) -> Head {
        let major = major << 5;
        let [a, b, c, d, e, f, g, h] = n.to_be_bytes();
        let bytes = match n {
            0..=23 => HeadBytes::Inline([major | h]),
            24..=0xff => HeadBytes::Byte([major | 24, h]),
            0x100..=0xffff => HeadBytes::Short([major | 25, g, h]),
            0x1_0000..=0xffff_ffff => HeadBytes::Word([major | 26, e, f, g, h]),
            _ => HeadBytes::Long([major | 27, a, b, c, d, e, f, g, h]),
        };
        Head { bytes }
    }

    pub fn as_bytes(&self) -> &[u8] {
        match &self.bytes {
            HeadBytes::Inline(bytes) => bytes,
            HeadBytes::Byte(bytes) => bytes,
            HeadBytes::Short(bytes) => bytes,
            HeadBytes::Word(bytes) => bytes,
            HeadBytes::Long(bytes) => bytes,
        }
    }
}

/// The bytes a head of `n` takes: what a writer that sizes a frame before it writes adds up.
pub const fn head_len(n: u64) -> usize {
    match n {
        0..=23 => 1,
        24..=0xff => 2,
        0x100..=0xffff => 3,
        0x1_0000..=0xffff_ffff => 5,
        _ => 9,
    }
}

fn head<A: Allocator>(out: &mut Vec<u8, A>, major: u8, n: u64) {
    out.extend_from_slice(Head::new(major, n).as_bytes());
}

pub fn uint<A: Allocator>(out: &mut Vec<u8, A>, n: u64) {
    head(out, major::UINT, n);
}

/// The negative integer `-1 - n`.
pub fn negative<A: Allocator>(out: &mut Vec<u8, A>, n: u64) {
    head(out, major::NEGATIVE, n);
}

/// An integer of either sign.
pub fn int<A: Allocator>(out: &mut Vec<u8, A>, n: Int) {
    // Int ranges from i64::MIN to u64::MAX. For negatives, !v = -1 - v.
    let v = n.as_i128();
    if v < 0 {
        negative(out, (!v).truncate_to::<u64>());
    } else {
        uint(out, v.truncate_to::<u64>());
    }
}

pub fn bytes<A: Allocator>(out: &mut Vec<u8, A>, bytes: &[u8]) {
    head(out, major::BYTES, wide(bytes.len()));
    out.extend_from_slice(bytes);
}

/// The head of a byte string of `len` bytes, which the caller appends (from parts).
pub fn bytes_head<A: Allocator>(out: &mut Vec<u8, A>, len: usize) {
    head(out, major::BYTES, wide(len));
}

pub fn text<A: Allocator>(out: &mut Vec<u8, A>, text: &str) {
    head(out, major::TEXT, wide(text.len()));
    out.extend_from_slice(text.as_bytes());
}

pub fn boolean<A: Allocator>(out: &mut Vec<u8, A>, value: bool) {
    out.push(if value { TRUE } else { FALSE });
}

pub fn null<A: Allocator>(out: &mut Vec<u8, A>) {
    out.push(NULL);
}

/// The head of an array of `len` items, which follow it.
pub fn array<A: Allocator>(out: &mut Vec<u8, A>, len: u64) {
    head(out, major::ARRAY, len);
}

/// The head of a map of `len` entries, whose keys and values follow, keys in order.
pub fn map<A: Allocator>(out: &mut Vec<u8, A>, len: u64) {
    head(out, major::MAP, len);
}

/// `x` in the shortest of half, single and double precision that holds it exactly; every NaN
/// as `f9 7e00`.
pub fn float<A: Allocator>(out: &mut Vec<u8, A>, x: f64) {
    if x.is_nan() {
        out.push(HALF);
        out.extend_from_slice(&NAN_HALF.to_be_bytes());
    } else if let Some(half) = to_half(x) {
        out.push(HALF);
        out.extend_from_slice(&half.to_be_bytes());
    } else if let Some(single) = to_single(x) {
        out.push(SINGLE);
        out.extend_from_slice(&single.to_bits().to_be_bytes());
    } else {
        out.push(DOUBLE);
        out.extend_from_slice(&x.to_bits().to_be_bytes());
    }
}

/// `x` as a single if that is exact.
pub(crate) fn to_single(x: f64) -> Option<f32> {
    exact_bits(x, 23, 127, 0x8000_0000).map(f32::from_bits)
}

/// `x` as a half's bits if that is exact.
pub(crate) fn to_half(x: f64) -> Option<u16> {
    let bits = exact_bits(x, 10, 15, 0x8000)?;
    let Ok(half) = u16::try_from(bits) else { return None };
    Some(half)
}

/// Rebase a double into binary16 or binary32 without rounding. NaNs have
/// their own canonical encoding and never enter the numeric path.
fn exact_bits(x: f64, fraction: u32, bias: i64, sign_bit: u32) -> Option<u32> {
    let sign = if x.is_sign_negative() { sign_bit } else { 0 };
    let bits = x.to_bits();
    let exp = (bits >> 52) & 0x7ff;
    let mantissa = bits & ((1 << 52) - 1);
    if exp == 0x7ff {
        return (mantissa == 0).then_some(sign | (sign_bit - (1 << fraction)));
    }
    if exp == 0 {
        // A double subnormal is smaller than either format's least value.
        return (mantissa == 0).then_some(sign);
    }
    // The 11-bit exponent has a clear sign bit. Keep Stage-0's native-byte conversion.
    let biased = i64::from_ne_bytes(exp.to_ne_bytes()) - 1023 + bias;
    if biased > 2 * bias {
        return None;
    }
    // Subnormals store the leading one explicitly at exponent 1 - bias.
    let (exponent, significand, extra) = if biased < 1 {
        let Ok(extra) = u32::try_from(1 - biased) else { return None };
        (0, (1u64 << 52) | mantissa, extra)
    } else {
        let Ok(exponent) = u32::try_from(biased) else { return None };
        (exponent, mantissa, 0)
    };
    let shift = 52 - fraction + extra;
    if significand.trailing_zeros() < shift {
        return None;
    }
    let Ok(field) = u32::try_from(significand.checked_shr(shift)?) else { return None };
    Some(sign | (exponent << fraction) | field)
}

/// A half's bits as the double it is.
pub(crate) fn from_half(half: u16) -> f64 {
    let sign = if half & 0x8000 != 0 { -1.0 } else { 1.0 };
    let exp = (half >> 10) & 0x1f;
    let mantissa = f64::from(half & 0x3ff);
    let magnitude = match exp {
        0 => mantissa * (1.0 / 16_777_216.0),
        31 if mantissa == 0.0 => f64::INFINITY,
        // The one NaN, its bits fixed rather than left to the sign's multiplication.
        31 => return f64::NAN,
        _ => {
            // 2^(exp - 25), built from its bits: core has no `powi`.
            let scale = f64::from_bits(u64::from(exp + 1023 - 25) << 52);
            (1024.0 + mantissa) * scale
        }
    };
    sign * magnitude
}
