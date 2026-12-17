//! The draws blaze's tests need beyond the tape's own: booleans, options, arrays, bytes,
//! characters, text, floats, 128-bit integers, weighted picks and maps, and [`Any`], a draw by
//! type (what `#[blaze::contract_test]` draws a function's arguments with).
//!
//! Everything here is built from [`Tape`]'s public draws, so it replays and shrinks with no code
//! of its own. Each draw arranges its kinds so the calm choice (0) is the first kind, and the
//! all-zero tape gives the simplest value everywhere: `false`, `None`, a range's start, 0.0, a
//! space, an alphabet's first character, the least size, the first alternative with a weight.
//! Each element of a list, array or map is drawn in a span, so the shrinker deletes it whole.

#![blaze::sans_io]

use core::ops::RangeInclusive;
// std's map: what `Tape::btree_map` hands the test (the crate's `implicit_allocator` note).
use std::collections::BTreeMap;

use blaze_own::{Alloc, DropWith, LinearGuard, cap};

#[cfg(feature = "edge-first")]
use crate::edge_text;
use crate::edge_text::{Leak, NAME_ALPHABET};
use crate::tape::Tape;

#[cfg(test)]
mod tests;

/// The surrogate code points, which are no `char`: a draw of a code point is mapped past them.
const SURROGATES: RangeInclusive<u64> = 0xD800..=0xDFFF;
/// How many surrogate code points there are.
const SURROGATE_COUNT: u64 = 0x800;
/// The printable ASCII characters, from the space.
const PRINTABLE_FROM: u64 = 0x20;
const PRINTABLE_COUNT: u64 = 0x7F - 0x20;
/// The basic plane's scalar values.
const BASIC_COUNT: u64 = 0x1_0000 - SURROGATE_COUNT;
/// Every scalar value.
const SCALAR_COUNT: u64 = 0x11_0000 - SURROGATE_COUNT;

/// How many draws in a row may give a key a map already holds before `btree_map` refuses.
const SAME_KEYS: u32 = 64;

/// Why a map draw could not produce the requested number of entries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapError {
    EmptyRange { label: &'static str, least: usize, most: usize },
    DuplicateKeys { label: &'static str, entries: usize, attempts: u32 },
}

/// The kinds `option` picks among: kind 0 (the calm one) is `None` and the other three are
/// `Some`, so a seeded `option` is `Some` three times in four, enough to reach the inner draw
/// often while `None` still turns up in every few cases.
const OPTION_KINDS: u64 = 4;

/// The kinds `f64_in` and `f32_in` pick among: the start (the calm one), the end, and two kinds
/// uniform between them, so each end turns up once in four, where an off-by-one at a bound hides.
const IN_RANGE_KINDS: u64 = 4;

/// How many values a byte has: `bytes` draws each byte uniform below this.
const BYTE_VALUES: u64 = 1 << u8::BITS;

/// The eighths `char` splits its kinds into: five for printable ASCII (`0..=4`), two for the rest
/// of the basic plane (`5 | 6`) and one for any scalar value, so most characters are readable
/// and a multi-byte or astral one still turns up in every few draws.
const CHAR_KINDS: u64 = 8;

/// The kinds `f64` and `f32` pick among, the calm one first: a small whole number, a small
/// integer over a power of two, uniform in `[0, 1)` of either sign, any bit pattern, and one of
/// the special values.
const FLOAT_KINDS: u64 = 5;

/// The base of `f64`'s exponent: a whole number times a power of it is exact while it fits the
/// significand, so the second float kind gives exact fractions.
const BINARY_BASE_F64: f64 = 2.0;

/// [`BINARY_BASE_F64`] as an `f32`.
const BINARY_BASE_F32: f32 = 2.0;

/// The most elements `Any for Vec<T>` and characters `Any for String` draw: the most a contract
/// test's argument needs to show a case, while each case stays small to run and to read.
const ANY_LONGEST: usize = crate::any_in::LONGEST;

/// The whole numbers a float's first kind draws, as zigzag offsets: magnitudes up to 2^53 (2^24
/// for `f32`), where every whole number is exact.
const WHOLE_F64: u64 = 1 << 54;
const WHOLE_F32: u64 = 1 << 25;

/// The `f64` values tests break on, 0.0 first (the calm one). The least subnormal is here so a
/// subnormal is as likely as any other special value; a bit pattern gives one only once in 2,048.
const SPECIAL_F64: [f64; 12] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    f64::MIN_POSITIVE,
    f64::EPSILON,
    f64::MAX,
    f64::MIN,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    f64::from_bits(1),
];

/// [`SPECIAL_F64`] as `f32`s.
const SPECIAL_F32: [f32; 12] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    f32::MIN_POSITIVE,
    f32::EPSILON,
    f32::MAX,
    f32::MIN,
    f32::INFINITY,
    f32::NEG_INFINITY,
    f32::NAN,
    f32::from_bits(1),
];

/// 0, -1, 1, -2, 2, ..: small canonical values are small magnitudes of either sign.
fn zigzag_64(u: u64) -> i64 {
    let magnitude = i64::from_ne_bytes((u >> 1).to_ne_bytes());
    magnitude ^ -i64::from(u & 1 != 0)
}

/// [`zigzag_64`] over 128 bits.
fn zigzag_128(u: u128) -> i128 {
    let magnitude = i128::from_ne_bytes((u >> 1).to_ne_bytes());
    magnitude ^ -i128::from(u & 1 != 0)
}

/// A zigzag whole number of magnitude at most 2^53, as the `f64` of that value: the first float
/// kind, and the numerator of the second.
fn whole_f64(tape: &Tape, label: &'static str) -> f64 {
    // The signed upper word counts multiples of 2^32. Both terms and the sum are exact.
    let [a, b, c, d, e, f, g, h] = zigzag_64(tape.int_in::<u64>(0..=WHOLE_F64, label)).to_le_bytes();
    let high = i32::from_le_bytes([e, f, g, h]);
    let low = u32::from_le_bytes([a, b, c, d]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// [`whole_f64`] for `f32`: magnitude at most 2^24.
fn whole_f32(tape: &Tape, label: &'static str) -> f32 {
    exact_f32(zigzag_64(tape.int_in::<u64>(0..=WHOLE_F32, label)))
}

/// Both float draws supply a signed integer in -2^24..=2^24, so the top 32 bits
/// repeat the sign and the sum of the two 16-bit parts fits the significand.
fn exact_f32(n: i64) -> f32 {
    let [a, b, c, d, ..] = n.to_le_bytes();
    let high = i16::from_le_bytes([c, d]);
    let low = u16::from_le_bytes([a, b]);
    f32::from(high) * 65_536.0 + f32::from(low)
}

/// How many times the second float kind halves its whole number: from 1 to `fraction_bits`
/// (the float's fraction width), so the result keeps every bit of a small numerator.
fn halvings(tape: &Tape, fraction_bits: u32, label: &'static str) -> i32 {
    i32::try_from(1 + tape.below(u64::from(fraction_bits), label)).unwrap_or(i32::MAX)
}

/// Where a float lies for `f64_finite` and `f32_finite`: finite, or past one end of the finite
/// values (a NaN counts as past the top).
enum Reach {
    Finite,
    AboveMax,
    BelowMin,
}

impl Reach {
    /// Where `x` lies; an `f32` is asked as its `f64`, which keeps its finiteness and sign.
    fn of(x: f64) -> Reach {
        if x.is_finite() {
            Reach::Finite
        } else if x.is_nan() || x > 0.0 {
            Reach::AboveMax
        } else {
            Reach::BelowMin
        }
    }
}

/// A count of non-surrogate code points from 0, as the code point it names.
fn past_surrogates(at: u64) -> u64 {
    match at >= *SURROGATES.start() {
        true => at + SURROGATE_COUNT,
        false => at,
    }
}

impl Tape {
    /// `coin` by its other name: calm is false.
    pub fn bool(&self, label: &'static str) -> bool {
        self.coin(label)
    }

    /// Calm is `None`; seeded, `Some` three times in four. `some`'s draws are one span.
    pub fn option<T>(&self, label: &'static str, some: impl FnOnce(&Tape) -> T) -> Option<T> {
        match self.below(OPTION_KINDS, label) {
            0 => None,
            _ => Some(self.span(label, some)),
        }
    }

    /// One of `items`; calm is the first. An empty `items` panics, naming the label.
    pub fn one_of<'a, T>(&self, items: &'a [T], label: &'static str) -> &'a T {
        match self.pick(items, label) {
            Some(item) => item,
            None => panic!("one of nothing (`{label}`)"),
        }
    }

    /// `N` elements, each one's draws a span.
    pub fn array<T, const N: usize>(
        &self,
        label: &'static str,
        mut element: impl FnMut(&Tape) -> T,
    ) -> [T; N] {
        core::array::from_fn(|_| self.span(label, &mut element))
    }

    /// `sizes` bytes, each uniform and its own span; calm is the least size of zeros. With
    /// `edge-first`, a gate first (calm: the draw above) and about one draw in four a shape of
    /// src/edge_text.rs `BYTE_SHAPES` of a size in `sizes`.
    pub fn bytes(&self, sizes: RangeInclusive<usize>, label: &'static str) -> Vec<u8> {
        #[cfg(feature = "edge-first")]
        {
            // The return below fixes `out`'s type; `Default` allocates nothing.
            let mut out = Default::default();
            if edge_text::bytes(self, &sizes, label, &mut out).is_some() {
                return out;
            }
        }
        self.vec(sizes, label, |tape| {
            u8::try_from(tape.below(BYTE_VALUES, label)).unwrap_or(u8::MAX)
        })
    }

    /// Any character: printable ASCII most often (five times in eight), then the rest of the
    /// basic plane (twice in eight), then any scalar value; calm is a space. Never a surrogate:
    /// the draw counts scalar values only.
    pub fn char(&self, label: &'static str) -> char {
        // With `edge-first`: a gate first (calm: the draw below), then one of `EDGE_CHARS`.
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::char(self, label) {
                return edge;
            }
        }
        let code = match self.below(CHAR_KINDS, label) {
            0..=4 => PRINTABLE_FROM + self.below(PRINTABLE_COUNT, label),
            5 | 6 => past_surrogates(self.below(BASIC_COUNT, label)),
            _ => past_surrogates(self.below(SCALAR_COUNT, label)),
        };
        char::from_u32(u32::try_from(code).unwrap_or(u32::MAX)).unwrap_or(char::REPLACEMENT_CHARACTER)
    }

    /// `sizes` characters of `char`, each its own span; calm is the least size of spaces.
    pub fn text(&self, sizes: RangeInclusive<usize>, label: &'static str) -> String {
        let mut out = String::new();
        self.text_into(sizes, label, &mut out);
        out
    }

    /// Both string allocators must take the same edge gate and record the same choices.
    pub(crate) fn text_into(
        &self,
        sizes: RangeInclusive<usize>,
        label: &'static str,
        out: &mut impl Extend<char>,
    ) {
        // With `edge-first`: a gate first (calm: the draw below), then a shape of `TEXT_SHAPES`
        // of a count of characters in `sizes`.
        #[cfg(feature = "edge-first")]
        {
            if edge_text::text(self, &sizes, label, out).is_some() {
                return;
            }
        }
        // The elements are pushed as they are drawn, so `vec` decides the length and the spans
        // and its own list holds only `()`, which allocates nothing.
        let _drawn: Vec<()> = self.vec(sizes, label, |tape| out.extend([tape.char(label)]));
    }

    /// `sizes` characters, each one of `alphabet`'s and its own span; calm is its first. An
    /// empty alphabet panics, naming the label. With `edge-first`, about one draw in four a
    /// shape the alphabet allows (`FROM_SHAPES`: empty, one character repeated, only its first
    /// and last), never a character outside it.
    pub fn text_from(
        &self,
        alphabet: &str,
        sizes: RangeInclusive<usize>,
        label: &'static str,
    ) -> String {
        let mut out = String::new();
        self.text_from_into(alphabet, sizes, label, Leak::None, &mut |c| out.push(c));
        out
    }

    /// A text used as a file or item name, in `alloc` (the caller's): `sizes` characters of
    /// `NAME_ALPHABET` (ASCII letters, digits, `_`, `-`) as `text_from` draws them; calm is the
    /// least size of `a`s. With `edge-first`, a gate first (calm: the draw above) and about one
    /// draw in four a shape of `NAME_SHAPES` the sizes allow: `.`, `..`, a leading or trailing
    /// space or dot, `/`, `\` or a NUL inside, a name of 255 or of 256 UTF-8 bytes; always
    /// `sizes` characters.
    pub fn name(
        &self,
        sizes: RangeInclusive<usize>,
        label: &'static str,
    ) -> cap::String using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(cap::String::new(), |v| v.drop_with(alloc));
        #[cfg(feature = "edge-first")]
        {
            if edge_text::name(self, &sizes, label, &mut |c| out.push(c)).is_some() {
                return LinearGuard::dismiss(out);
            }
        }
        self.text_from_into(NAME_ALPHABET, sizes, label, Leak::None, &mut |c| out.push(c));
        LinearGuard::dismiss(out)
    }

    /// `text_from`'s draw, written to `out`. Only the edge-first control plants an alphabet leak.
    /// Panics on an empty alphabet, naming the label.
    pub(crate) fn text_from_into(
        &self,
        alphabet: &str,
        sizes: RangeInclusive<usize>,
        label: &'static str,
        _leak: Leak,
        out: &mut impl FnMut(char),
    ) {
        let mut rest = alphabet.chars();
        let Some(first) = rest.next() else {
            panic!("`{label}`: text_from with an empty alphabet: there is no character to draw");
        };
        let count = 1 + rest.clone().count();
        #[cfg(feature = "edge-first")]
        {
            if edge_text::text_from(self, alphabet, count, &sizes, label, out, _leak).is_some() {
                return;
            }
        }
        // As in `text`: `vec` decides the length and the spans; the characters go straight in.
        let _drawn: Vec<()> = self.vec(sizes, label, |tape| {
            let at = tape.index(count, label);
            out(rest.clone().take(at).fold(first, |_, letter| letter));
        });
    }

    /// Any `f64`, NaN and the infinities among them; calm is 0.0. A kind first, the calm one
    /// first: a small whole number; a small integer over a power of two; uniform in `[0, 1)` of
    /// either sign; any bit pattern; one of the special values. With `edge-first`, a gate first
    /// (calm: that draw) and about one draw in four one of `EDGE_FLOATS`.
    pub fn f64(&self, label: &'static str) -> f64 {
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::float::<f64>(self, label) {
                return edge;
            }
        }
        self.f64_plain(label)
    }

    /// `f64` as it was before `edge-first`.
    fn f64_plain(&self, label: &'static str) -> f64 {
        match self.below(FLOAT_KINDS, label) {
            0 => whole_f64(self, label),
            1 => {
                let whole = whole_f64(self, label);
                let power = halvings(self, f64::MANTISSA_DIGITS - 1, label);
                whole * BINARY_BASE_F64.powi(-power)
            }
            2 => {
                let negative = self.coin(label);
                let unit = self.unit_f64(label);
                match negative {
                    true => -unit,
                    false => unit,
                }
            }
            3 => f64::from_bits(self.next_u64(label)),
            _ => *self.one_of(&SPECIAL_F64, label),
        }
    }

    /// Any finite `f64`; calm is 0.0. `f64`'s draw with a NaN or infinite result replaced by
    /// `MAX` of the result's sign (a NaN counts as positive).
    pub fn f64_finite(&self, label: &'static str) -> f64 {
        // With `edge-first`: a gate first (calm: the draw below), then a finite `EDGE_FLOATS`.
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::float_finite::<f64>(self, label) {
                return edge;
            }
        }
        let x = self.f64_plain(label);
        match Reach::of(x) {
            Reach::Finite => x,
            Reach::AboveMax => f64::MAX,
            Reach::BelowMin => f64::MIN,
        }
    }

    /// A finite `f64` in `range`; calm is its start, either end once in four, else uniform
    /// between them. A range that is empty or has a NaN or infinite end panics, naming the label.
    pub fn f64_in(&self, range: RangeInclusive<f64>, label: &'static str) -> f64 {
        let (lo, hi) = range.into_inner();
        assert!(
            lo.is_finite() && hi.is_finite(),
            "`{label}`: f64_in over {lo}..={hi}: an end is NaN or infinite, and the draw is of finite values"
        );
        assert!(lo <= hi, "`{label}`: f64_in over {lo}..={hi}: the range is empty");
        // With `edge-first`: a gate first (calm: the draw below), then an edge of the range: an
        // end, an end's neighbour, or a zero of either sign when the range holds zero.
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::float_in(self, lo, hi, label) {
                return edge;
            }
        }
        match self.below(IN_RANGE_KINDS, label) {
            0 => lo,
            1 => hi,
            _ => {
                let unit = self.unit_f64(label);
                // Weighted ends, not `lo + unit * (hi - lo)`: `hi - lo` overflows to infinity
                // over a range wider than `MAX`; each term here stays finite.
                (lo * (1.0 - unit) + hi * unit).clamp(lo, hi)
            }
        }
    }

    /// Any `f32`, NaN and the infinities among them; calm is 0.0. `f64`'s kinds, drawn as `f32`
    /// (never an `f64` narrowed, which would miss `f32`'s own subnormals and bit patterns). With
    /// `edge-first`, a gate first (calm: that draw) and about one draw in four one of
    /// `EDGE_FLOATS` read as `f32`.
    pub fn f32(&self, label: &'static str) -> f32 {
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::float::<f32>(self, label) {
                return edge;
            }
        }
        self.f32_plain(label)
    }

    /// `f32` as it was before `edge-first`.
    fn f32_plain(&self, label: &'static str) -> f32 {
        match self.below(FLOAT_KINDS, label) {
            0 => whole_f32(self, label),
            1 => {
                let whole = whole_f32(self, label);
                let power = halvings(self, f32::MANTISSA_DIGITS - 1, label);
                whole * BINARY_BASE_F32.powi(-power)
            }
            2 => {
                let negative = self.coin(label);
                let unit = unit_f32(self, label);
                match negative {
                    true => -unit,
                    false => unit,
                }
            }
            3 => f32::from_bits(self.next_u32(label)),
            _ => *self.one_of(&SPECIAL_F32, label),
        }
    }

    /// Any finite `f32`; calm is 0.0. As `f64_finite`.
    pub fn f32_finite(&self, label: &'static str) -> f32 {
        // As `f64_finite`.
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::float_finite::<f32>(self, label) {
                return edge;
            }
        }
        let x = self.f32_plain(label);
        match Reach::of(f64::from(x)) {
            Reach::Finite => x,
            Reach::AboveMax => f32::MAX,
            Reach::BelowMin => f32::MIN,
        }
    }

    /// A finite `f32` in `range`; calm is its start. As `f64_in`.
    pub fn f32_in(&self, range: RangeInclusive<f32>, label: &'static str) -> f32 {
        let (lo, hi) = range.into_inner();
        assert!(
            lo.is_finite() && hi.is_finite(),
            "`{label}`: f32_in over {lo}..={hi}: an end is NaN or infinite, and the draw is of finite values"
        );
        assert!(lo <= hi, "`{label}`: f32_in over {lo}..={hi}: the range is empty");
        // As `f64_in`.
        #[cfg(feature = "edge-first")]
        {
            if let Some(edge) = edge_text::float_in(self, lo, hi, label) {
                return edge;
            }
        }
        match self.below(IN_RANGE_KINDS, label) {
            0 => lo,
            1 => hi,
            _ => {
                let unit = unit_f32(self, label);
                // As in `f64_in`: each term stays finite where `hi - lo` would not.
                (lo * (1.0 - unit) + hi * unit).clamp(lo, hi)
            }
        }
    }

    /// Two `int::<u64>` halves, the high one first; calm is 0.
    pub fn u128(&self, label: &'static str) -> u128 {
        let high = self.int::<u64>(label);
        let low = self.int::<u64>(label);
        (u128::from(high) << u64::BITS) | u128::from(low)
    }

    /// `u128`, zigzag-decoded (0, -1, 1, -2, ..); calm is 0.
    pub fn i128(&self, label: &'static str) -> i128 {
        zigzag_128(self.u128(label))
    }

    /// Which of `weights.len()` alternatives, each as likely as its weight; calm is the first
    /// with a weight above 0, and an alternative of weight 0 is never the result. No weights, or
    /// all 0, panics naming the label.
    pub fn weighted(&self, weights: &[u32], label: &'static str) -> usize {
        assert!(
            !weights.is_empty(),
            "`{label}`: weighted with no weights: there is no alternative to pick"
        );
        // A slice may hold more than 2^32 weights. Even usize::MAX u32s fit in a u128 sum.
        let total: u128 = weights.iter().map(|&weight| u128::from(weight)).sum();
        assert!(
            total > 0,
            "`{label}`: weighted with every one of {} weights 0: no alternative can be picked",
            weights.len()
        );
        // Each alternative owns a stretch of `0..total` as long as its weight, in order, so 0
        // falls in the first one with a weight and an empty stretch is never hit.
        let mut left = self.below_wide(Some(total), label);
        let mut chosen = 0;
        for (at, &weight) in weights.iter().enumerate() {
            let weight = u128::from(weight);
            if weight > 0 {
                chosen = at;
            }
            if left < weight {
                break;
            }
            left -= weight;
        }
        chosen
    }

    /// A map of `sizes` entries, each entry's draws a span (a key that is already in the map is
    /// drawn again in the same span): keys are drawn until they are distinct, or 64 draws in a
    /// row gave a key already there. Invalid sizes and duplicate exhaustion return `MapError`.
    pub fn btree_map<K: Ord, V>(
        &self,
        sizes: RangeInclusive<usize>,
        label: &'static str,
        mut key: impl FnMut(&Tape) -> K,
        mut value: impl FnMut(&Tape) -> V,
    ) -> Result<BTreeMap<K, V>, MapError> {
        if sizes.is_empty() {
            let (least, most) = sizes.into_inner();
            return Err(MapError::EmptyRange { label, least, most });
        }
        let mut map = BTreeMap::new();
        let entry = |tape: &Tape| {
            for _ in 0..SAME_KEYS {
                let drawn = key(tape);
                if !map.contains_key(&drawn) {
                    map.insert(drawn, value(tape));
                    return Ok(());
                }
            }
            Err(MapError::DuplicateKeys { label, entries: map.len(), attempts: SAME_KEYS })
        };
        #[cfg(feature = "edge-first")]
        crate::shape::try_shaped(
            self, sizes, label, entry, crate::shape::Elements::Free,
            crate::shape::Repetition::On, core::convert::identity,
        )?;
        #[cfg(not(feature = "edge-first"))]
        self.try_list(sizes, label, entry, core::convert::identity)?;
        Ok(map)
    }

    /// A `T` by its own rule.
    #[blaze::nonblocking]
    pub fn any<T: Any>(&self, label: &'static str) -> T {
        T::any(self, label)
    }
}

/// Uniform in `[0, 1)` on `f32`'s 24-bit grid; calm is 0.0.
fn unit_f32(tape: &Tape, label: &'static str) -> f32 {
    let numerator = tape.below(1 << f32::MANTISSA_DIGITS, label);
    exact_f32(i64::from_ne_bytes(numerator.to_ne_bytes())) * (1.0 / 16_777_216.0)
}

/// A type with a draw of its own: what `#[blaze::contract_test]` draws a function's arguments
/// with. Calm is the type's simplest value (0, false, empty, `None`).
pub trait Any: Sized {
    #[blaze::nonblocking]
    fn any(tape: &Tape, label: &'static str) -> Self;
}

impl Any for bool {
    fn any(tape: &Tape, label: &'static str) -> bool {
        tape.bool(label)
    }
}

impl Any for char {
    fn any(tape: &Tape, label: &'static str) -> char {
        tape.char(label)
    }
}

/// The integers `Tape::int` draws.
impl Any for u8 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for u16 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for u32 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for u64 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for usize {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for i8 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for i16 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for i32 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for i64 {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for isize {
    fn any(tape: &Tape, label: &'static str) -> Self {
        tape.int(label)
    }
}

impl Any for u128 {
    fn any(tape: &Tape, label: &'static str) -> u128 {
        tape.u128(label)
    }
}

impl Any for i128 {
    fn any(tape: &Tape, label: &'static str) -> i128 {
        tape.i128(label)
    }
}

impl Any for f32 {
    fn any(tape: &Tape, label: &'static str) -> f32 {
        tape.f32(label)
    }
}

impl Any for f64 {
    fn any(tape: &Tape, label: &'static str) -> f64 {
        tape.f64(label)
    }
}

impl Any for () {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn any(_tape: &Tape, _label: &'static str) {}
}

/// Tuples: each element by its own rule, in order.
impl<A: Any> Any for (A,) {
    fn any(tape: &Tape, label: &'static str) -> Self {
        (
            A::any(tape, label),
        )
    }
}

impl<A: Any, B: Any> Any for (A, B) {
    fn any(tape: &Tape, label: &'static str) -> Self {
        (
            A::any(tape, label),
            B::any(tape, label),
        )
    }
}

impl<A: Any, B: Any, C: Any> Any for (A, B, C) {
    fn any(tape: &Tape, label: &'static str) -> Self {
        (
            A::any(tape, label),
            B::any(tape, label),
            C::any(tape, label),
        )
    }
}

impl<A: Any, B: Any, C: Any, D: Any> Any for (A, B, C, D) {
    fn any(tape: &Tape, label: &'static str) -> Self {
        (
            A::any(tape, label),
            B::any(tape, label),
            C::any(tape, label),
            D::any(tape, label),
        )
    }
}

impl<A: Any, B: Any, C: Any, D: Any, E: Any> Any for (A, B, C, D, E) {
    fn any(tape: &Tape, label: &'static str) -> Self {
        (
            A::any(tape, label),
            B::any(tape, label),
            C::any(tape, label),
            D::any(tape, label),
            E::any(tape, label),
        )
    }
}

impl<A: Any, B: Any, C: Any, D: Any, E: Any, F: Any> Any for (A, B, C, D, E, F) {
    fn any(tape: &Tape, label: &'static str) -> Self {
        (
            A::any(tape, label),
            B::any(tape, label),
            C::any(tape, label),
            D::any(tape, label),
            E::any(tape, label),
            F::any(tape, label),
        )
    }
}

impl<T: Any, const N: usize> Any for [T; N] {
    fn any(tape: &Tape, label: &'static str) -> [T; N] {
        tape.array(label, |tape| T::any(tape, label))
    }
}

impl<T: Any> Any for Option<T> {
    fn any(tape: &Tape, label: &'static str) -> Option<T> {
        tape.option(label, |tape| T::any(tape, label))
    }
}

/// Up to [`ANY_LONGEST`] elements.
impl<T: Any> Any for Vec<T> {
    fn any(tape: &Tape, label: &'static str) -> Vec<T> {
        tape.vec(0..=ANY_LONGEST, label, |tape| T::any(tape, label))
    }
}

/// Up to [`ANY_LONGEST`] characters of `Tape::char`.
impl Any for String {
    fn any(tape: &Tape, label: &'static str) -> String {
        tape.text(0..=ANY_LONGEST, label)
    }
}

impl<T: Any> Any for Box<T> {
    #[blaze::nonblocking]
    fn any(tape: &Tape, label: &'static str) -> Box<T> {
        Box::new(T::any(tape, label))
    }
}
