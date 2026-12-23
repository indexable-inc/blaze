//! Integers as text: decimal two digits at a time from a 200-byte table, written backwards into
//! a stack buffer; hex and binary from their bits.
//!
//! [`Integer`] is implemented for every primitive integer and sealed. Hex and binary of a
//! signed value are its two's-complement bits at its own width, as `core::fmt`'s `{:x}` and
//! `{:b}` are.

use blaze_int::{Int as _, idx};
use blaze_own::planted::{NoPlant, Planted};

use blaze_hex::{LOWER, UPPER};

use crate::ascii::Ascii;
use crate::parse::{self, IntSyntax, Parse, ParseError, ParseInt};
use crate::plant::TextPlant;

/// Room for any integer in any form here: 128 binary digits.
pub(crate) const ROOM: usize = 128;

pub(crate) type Digits = Ascii<ROOM>;

/// Room for any integer in decimal with its sign: `i128::MIN` is 40 bytes. Small, so a call
/// zeroes five words, not sixteen.
pub(crate) type Decimal = Ascii<40>;

mod sealed {
    pub trait Sealed {}
}

/// A primitive integer.
pub trait Integer: Copy + sealed::Sealed {
    /// Its width in bits.
    #[doc(hidden)]
    const BITS: u32;
    /// Whether it is below zero.
    #[doc(hidden)]
    fn negative(self) -> bool;
    /// Its magnitude: `|self|`, which fits the unsigned type of its width.
    #[doc(hidden)]
    fn magnitude(self) -> u128;
    /// Its bits, two's complement at its own width, zero-extended.
    #[doc(hidden)]
    fn bits(self) -> u128;
    /// Its decimal digits (no sign) before the first of `out`, under a control's plant
    /// ([`NoPlant`] where it ships).
    #[doc(hidden)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P);
    /// Its decimal digits (no sign) before the first of `out`.
    #[doc(hidden)]
    #[inline(always)]
    fn decimal_into(self, out: &mut Decimal) {
        self.decimal_into_planted(out, NoPlant);
    }
}

/// `n`'s decimal digits before the first of `out`, two at a time.
#[inline]
pub(crate) fn u64_into<const N: usize>(n: u64, out: &mut Ascii<N>) {
    u64_into_planted(n, out, NoPlant);
}

/// [`u64_into`] under a control's plant, which reaches every two-digit table read.
#[inline]
pub(crate) fn u64_into_planted<const N: usize, P: Planted<TextPlant>>(mut n: u64, out: &mut Ascii<N>, plant: P) {
    // Past eight digits, the low eight at a time: one 64-bit division, then 32-bit arithmetic
    // on two independent halves of four, which the core overlaps.
    while n >= 100_000_000 {
        let low = (n % 100_000_000).truncate_to::<u32>();
        n /= 100_000_000;
        eight_into(low, out, plant);
    }
    let mut m = n.truncate_to::<u32>();
    while m >= 100 {
        let r = m % 100;
        m /= 100;
        out.front_pair(idx(r), plant);
    }
    if m >= 10 {
        out.front_pair(idx(m), plant);
    } else {
        out.front_digit(LOWER, idx(m));
    }
}

/// Exactly eight digits of `n` (below 10^8), zeros kept.
#[inline(always)]
fn eight_into<const N: usize, P: Planted<TextPlant>>(n: u32, out: &mut Ascii<N>, plant: P) {
    let (high, low) = (n / 10_000, n % 10_000);
    out.front_pair(idx(low % 100), plant);
    out.front_pair(idx(low / 100), plant);
    out.front_pair(idx(high % 100), plant);
    out.front_pair(idx(high / 100), plant);
}

const TEN_19: u64 = 10_000_000_000_000_000_000;

/// `n`'s decimal digits before the first of `out`: 19 digits at a time through `u64`.
#[inline]
pub(crate) fn u128_into<const N: usize>(n: u128, out: &mut Ascii<N>) {
    u128_into_planted(n, out, NoPlant);
}

/// [`u128_into`] under a control's plant.
#[inline]
pub(crate) fn u128_into_planted<const N: usize, P: Planted<TextPlant>>(mut n: u128, out: &mut Ascii<N>, plant: P) {
    loop {
        if let Ok(small) = n.narrow::<u64>() {
            u64_into_planted(small, out, plant);
            return;
        }
        let chunk = (n % u128::from(TEN_19)).truncate_to::<u64>();
        n /= u128::from(TEN_19);
        let before = out.len();
        u64_into_planted(chunk, out, plant);
        // Each chunk below the top one is exactly 19 digits.
        for _ in out.len() - before..19 {
            out.front_digit(LOWER, 0);
        }
    }
}

/// `bits`' digits in base `1 << shift` (1 binary, 4 hex), at least `width` of them (zero
/// padded), before the first of `out`.
#[inline]
pub(crate) fn radix_pow2_into(mut bits: u128, shift: u32, table: &[u8; 16], width: usize, out: &mut Digits) {
    let mask = (1u128 << shift) - 1;
    let start = out.len();
    loop {
        out.front_digit(table, (bits & mask).truncate_to::<usize>());
        bits >>= shift;
        if bits == 0 {
            break;
        }
    }
    let width = width.min(ROOM);
    while out.len() - start < width {
        out.front_digit(table, 0);
    }
}

pub(crate) fn table(upper: bool) -> &'static [u8; 16] {
    match upper {
        true => UPPER,
        false => LOWER,
    }
}

#[inline]
fn parse_unsigned_int<'a, U: Copy + From<u8> + TryFrom<u64>>(
    text: &'a str,
    syntax: IntSyntax,
    expected: &'static str,
    mul: impl Fn(U, U) -> Option<U>,
    add: impl Fn(U, U) -> Option<U>,
) -> Result<(U, &'a str), ParseError> {
    let over = ParseError { at: 0, expected };
    let (n, _, rest) = parse::magnitude(text, syntax, false, over, mul, add)?;
    Ok((n, rest))
}

// Apply the sign while the magnitude is still unsigned so the minimum value fits.
#[inline]
fn parse_signed_int<'a, U: Copy + From<u8> + TryFrom<u64>, I>(
    text: &'a str,
    syntax: IntSyntax,
    expected: &'static str,
    mul: impl Fn(U, U) -> Option<U>,
    add: impl Fn(U, U) -> Option<U>,
    apply_sign: impl FnOnce(U, bool) -> Option<I>,
) -> Result<(I, &'a str), ParseError> {
    let over = ParseError { at: 0, expected };
    let (n, negative, rest) = parse::magnitude(text, syntax, true, over, mul, add)?;
    Ok((apply_sign(n, negative).ok_or(over)?, rest))
}

impl<'a> Parse<'a> for u8 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for u8 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<u8> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for u8 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_unsigned_int(
            text,
            syntax,
            "an integer that fits in u8",
            u8::checked_mul,
            u8::checked_add,
        )
    }
}

impl sealed::Sealed for u8 {}
impl Integer for u8 {
    const BITS: u32 = u8::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        false
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self), out, plant);
    }
}

impl<'a> Parse<'a> for i8 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for i8 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<i8> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for i8 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_signed_int(
            text,
            syntax,
            "an integer that fits in i8",
            u8::checked_mul,
            u8::checked_add,
            |n, negative| match negative {
                true => 0i8.checked_sub_unsigned(n),
                false => 0i8.checked_add_unsigned(n),
            },
        )
    }
}

impl sealed::Sealed for i8 {}
impl Integer for i8 {
    const BITS: u32 = i8::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        self < 0
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.unsigned_abs().widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        u8::from_ne_bytes(self.to_ne_bytes()).widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self.unsigned_abs()), out, plant);
    }
}

impl<'a> Parse<'a> for u16 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for u16 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<u16> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for u16 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_unsigned_int(
            text,
            syntax,
            "an integer that fits in u16",
            u16::checked_mul,
            u16::checked_add,
        )
    }
}

impl sealed::Sealed for u16 {}
impl Integer for u16 {
    const BITS: u32 = u16::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        false
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self), out, plant);
    }
}

impl<'a> Parse<'a> for i16 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for i16 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<i16> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for i16 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_signed_int(
            text,
            syntax,
            "an integer that fits in i16",
            u16::checked_mul,
            u16::checked_add,
            |n, negative| match negative {
                true => 0i16.checked_sub_unsigned(n),
                false => 0i16.checked_add_unsigned(n),
            },
        )
    }
}

impl sealed::Sealed for i16 {}
impl Integer for i16 {
    const BITS: u32 = i16::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        self < 0
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.unsigned_abs().widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        u16::from_ne_bytes(self.to_ne_bytes()).widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self.unsigned_abs()), out, plant);
    }
}

impl<'a> Parse<'a> for u32 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for u32 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<u32> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for u32 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_unsigned_int(
            text,
            syntax,
            "an integer that fits in u32",
            u32::checked_mul,
            u32::checked_add,
        )
    }
}

impl sealed::Sealed for u32 {}
impl Integer for u32 {
    const BITS: u32 = u32::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        false
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self), out, plant);
    }
}

impl<'a> Parse<'a> for i32 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for i32 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<i32> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for i32 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_signed_int(
            text,
            syntax,
            "an integer that fits in i32",
            u32::checked_mul,
            u32::checked_add,
            |n, negative| match negative {
                true => 0i32.checked_sub_unsigned(n),
                false => 0i32.checked_add_unsigned(n),
            },
        )
    }
}

impl sealed::Sealed for i32 {}
impl Integer for i32 {
    const BITS: u32 = i32::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        self < 0
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.unsigned_abs().widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        u32::from_ne_bytes(self.to_ne_bytes()).widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self.unsigned_abs()), out, plant);
    }
}

impl<'a> Parse<'a> for u64 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for u64 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<u64> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for u64 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_unsigned_int(
            text,
            syntax,
            "an integer that fits in u64",
            u64::checked_mul,
            u64::checked_add,
        )
    }
}

impl sealed::Sealed for u64 {}
impl Integer for u64 {
    const BITS: u32 = u64::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        false
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self), out, plant);
    }
}

impl<'a> Parse<'a> for i64 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for i64 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<i64> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for i64 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_signed_int(
            text,
            syntax,
            "an integer that fits in i64",
            u64::checked_mul,
            u64::checked_add,
            |n, negative| match negative {
                true => 0i64.checked_sub_unsigned(n),
                false => 0i64.checked_add_unsigned(n),
            },
        )
    }
}

impl sealed::Sealed for i64 {}
impl Integer for i64 {
    const BITS: u32 = i64::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        self < 0
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.unsigned_abs().widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        u64::from_ne_bytes(self.to_ne_bytes()).widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(u64::from(self.unsigned_abs()), out, plant);
    }
}

impl<'a> Parse<'a> for usize {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for usize {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<usize> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for usize {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_unsigned_int(
            text,
            syntax,
            "an integer that fits in usize",
            usize::checked_mul,
            usize::checked_add,
        )
    }
}

impl sealed::Sealed for usize {}
impl Integer for usize {
    const BITS: u32 = usize::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        false
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        self.widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(blaze_int::Cast::<usize, u64>::widen(self), out, plant);
    }
}

impl<'a> Parse<'a> for isize {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for isize {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<isize> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for isize {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_signed_int(
            text,
            syntax,
            "an integer that fits in isize",
            usize::checked_mul,
            usize::checked_add,
            |n, negative| match negative {
                true => 0isize.checked_sub_unsigned(n),
                false => 0isize.checked_add_unsigned(n),
            },
        )
    }
}

impl sealed::Sealed for isize {}
impl Integer for isize {
    const BITS: u32 = isize::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        self < 0
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.unsigned_abs().widen_to::<u128>()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        usize::from_ne_bytes(self.to_ne_bytes()).widen_to::<u128>()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u64_into_planted(blaze_int::Cast::<usize, u64>::widen(self.unsigned_abs()), out, plant);
    }
}

impl<'a> Parse<'a> for u128 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for u128 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<u128> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for u128 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_unsigned_int(
            text,
            syntax,
            "an integer that fits in u128",
            u128::checked_mul,
            u128::checked_add,
        )
    }
}

impl<'a> Parse<'a> for i128 {
    #[inline]
    fn parse(text: &'a str) -> Result<(Self, &'a str), ParseError> {
        Self::parse_with(text, IntSyntax::DECIMAL)
    }

    #[inline]
    fn parse_whole(text: &'a str) -> Result<Self, ParseError> {
        parse::whole_integer(text)
    }
}

impl crate::Show for i128 {
    #[inline]
    fn show<P: crate::Put + ?Sized>(&self, out: &mut P) {
        crate::Writes::int(out, *self);
    }
}

impl crate::DebugForm for core::num::NonZero<i128> {
    fn debug_form(&self, out: &mut dyn crate::Put) {
        crate::Writes::int(out, self.get());
    }
}

impl ParseInt for i128 {
    #[inline]
    fn parse_with(text: &str, syntax: IntSyntax) -> Result<(Self, &str), ParseError> {
        parse_signed_int(
            text,
            syntax,
            "an integer that fits in i128",
            u128::checked_mul,
            u128::checked_add,
            |n, negative| match negative {
                true => 0i128.checked_sub_unsigned(n),
                false => 0i128.checked_add_unsigned(n),
            },
        )
    }
}

impl sealed::Sealed for u128 {}
impl Integer for u128 {
    const BITS: u32 = u128::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        false
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        self
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u128_into_planted(self, out, plant);
    }
}

impl sealed::Sealed for i128 {}
impl Integer for i128 {
    const BITS: u32 = i128::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        self < 0
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        self.unsigned_abs()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        u128::from_ne_bytes(self.to_ne_bytes())
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        u128_into_planted(self.unsigned_abs(), out, plant);
    }
}

/// A reference to an integer is that integer, so `.int(x)` takes an argument bound by
/// reference (`for x in &v`, `|&x|` not written) as `{}` did.
impl<I: Integer> sealed::Sealed for &I {}
impl<I: Integer> Integer for &I {
    const BITS: u32 = I::BITS;
    #[inline(always)]
    fn negative(self) -> bool {
        (*self).negative()
    }
    #[inline(always)]
    fn magnitude(self) -> u128 {
        (*self).magnitude()
    }
    #[inline(always)]
    fn bits(self) -> u128 {
        (*self).bits()
    }
    #[inline(always)]
    fn decimal_into_planted<P: Planted<TextPlant>>(self, out: &mut Decimal, plant: P) {
        (*self).decimal_into_planted(out, plant);
    }
}

/// `x` in decimal with its sign.
#[inline(always)]
pub(crate) fn decimal<I: Integer>(x: I) -> Decimal {
    decimal_planted(x, NoPlant)
}

/// [`decimal`] under a control's plant: the path every decimal writer takes.
#[inline(always)]
pub(crate) fn decimal_planted<I: Integer, P: Planted<TextPlant>>(x: I, plant: P) -> Decimal {
    let mut out = Decimal::at_end();
    x.decimal_into_planted(&mut out, plant);
    if x.negative() {
        out.front(b'-');
    }
    out
}

/// The hex digit count of a width: `BITS / 4`.
pub(crate) fn nibbles<I: Integer>() -> usize {
    idx(I::BITS / 4)
}
