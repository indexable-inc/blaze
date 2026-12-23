//! FNV-1a (Fowler, Noll, Vo; draft-eastlake-fnv), the one home of it: a seedless, stable hash of
//! bytes that a `const fn` can compute, for a fingerprint that must be equal on every machine
//! and in every process (rule 25) where a table's [`FixedState`](crate::FixedState) is not
//! reachable (a `const` item, a build script, a name in a file path).
//!
//! It is not a hasher for tables (each byte is a dependent multiply, and it is weak on short
//! keys: [`FixedState`](crate::FixedState) is the table hasher) and it is no content id
//! (64 bits collide where content ids must not: blaze-ids' `ContentId`).
//!
//! - One shot: [`fnv1a_64`], [`fnv1a_32`].
//! - In parts, `const`: [`Fnv1a64::new`] then [`Fnv1a64::bytes`], [`Fnv1a64::u64_le`], ... and
//!   [`Fnv1a64::get`]; [`Fnv1a64::from_state`] continues a chain from a hash already made (or
//!   starts a seeded one: `from_state(FNV64_OFFSET ^ seed)`); [`Fnv1a32`] the same at 32 bits.
//! - Over whole 64-bit words, one step a word: [`Fnv1a64::word`] (a different hash from
//!   [`Fnv1a64::u64_le`] of the same value).
//! - As a [`core::hash::Hasher`] and a [`core::fmt::Write`]: every integer is written
//!   little-endian at its own width (`usize` and `isize` as 64 bits), so the hash of a value is
//!   the same on every target, which `Hasher`'s defaults (native order, native `usize`) are not.

#![blaze::sans_io]

use core::fmt;
use core::hash::Hasher;

/// FNV-1a's 64-bit offset basis: the hash of no bytes.
pub const FNV64_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
/// FNV's 64-bit prime, 2^40 + 2^8 + 0xb3.
pub const FNV64_PRIME: u64 = 0x0000_0100_0000_01b3;
/// FNV-1a's 32-bit offset basis: the hash of no bytes.
pub const FNV32_OFFSET: u32 = 0x811c_9dc5;
/// FNV's 32-bit prime, 2^24 + 2^8 + 0x93.
pub const FNV32_PRIME: u32 = 0x0100_0193;

/// The 64-bit FNV-1a of `bytes`.
#[must_use]
pub const fn fnv1a_64(bytes: &[u8]) -> u64 {
    Fnv1a64::new().bytes(bytes).get()
}

/// The 32-bit FNV-1a of `bytes`.
#[must_use]
pub const fn fnv1a_32(bytes: &[u8]) -> u32 {
    Fnv1a32::new().bytes(bytes).get()
}

/// A 32-bit FNV-1a of bytes given in parts: the same as [`fnv1a_32`] of them joined. A value, as
/// [`Fnv1a64`] is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fnv1a32 {
    state: u32,
}

impl Fnv1a32 {
    /// The hash of no bytes (the offset basis).
    #[expect(clippy::new_without_default, reason = "a hash's start is named, not defaulted")]
    #[must_use]
    pub const fn new() -> Fnv1a32 {
        Fnv1a32 { state: FNV32_OFFSET }
    }

    /// After one byte.
    #[must_use]
    pub const fn byte(self, byte: u8) -> Fnv1a32 {
        let word = u32::from_le_bytes([byte, 0, 0, 0]);
        Self { state: (self.state ^ word).wrapping_mul(FNV32_PRIME) }
    }

    /// After `bytes`.
    #[must_use]
    pub const fn bytes(self, bytes: &[u8]) -> Fnv1a32 {
        let mut hash = self;
        let mut rest = bytes;
        while let Some((byte, tail)) = rest.split_first() {
            hash = hash.byte(*byte);
            rest = tail;
        }
        hash
    }

    /// The hash of everything given so far.
    #[must_use]
    pub const fn get(self) -> u32 {
        self.state
    }
}

/// A 64-bit FNV-1a of bytes given in parts: the same as [`fnv1a_64`] of them joined. A value,
/// not a place: each step returns the next state, so a `const fn` can chain it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fnv1a64 {
    state: u64,
}

impl Fnv1a64 {
    /// The hash of no bytes (the offset basis).
    #[expect(clippy::new_without_default, reason = "a hash's start is named, not defaulted")]
    #[must_use]
    pub const fn new() -> Fnv1a64 {
        Fnv1a64 { state: FNV64_OFFSET }
    }

    /// The hash continued from `state`, a hash this type made before (a chain kept as a `u64`).
    #[must_use]
    pub const fn from_state(state: u64) -> Fnv1a64 {
        Fnv1a64 { state }
    }

    /// After one byte.
    #[must_use]
    pub const fn byte(self, byte: u8) -> Fnv1a64 {
        let word = u64::from_le_bytes([byte, 0, 0, 0, 0, 0, 0, 0]);
        Self { state: (self.state ^ word).wrapping_mul(FNV64_PRIME) }
    }

    /// After `bytes`.
    #[must_use]
    pub const fn bytes(self, bytes: &[u8]) -> Fnv1a64 {
        let mut hash = self;
        let mut rest = bytes;
        while let Some((byte, tail)) = rest.split_first() {
            hash = hash.byte(*byte);
            rest = tail;
        }
        hash
    }

    /// The hash of everything given so far.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.state
    }

    /// After the UTF-8 bytes of `text` (no length, no terminator: `"ab"` then `"c"` hashes as
    /// `"abc"`; a caller joining fields writes a separator byte).
    #[must_use]
    pub const fn str(self, text: &str) -> Fnv1a64 {
        self.bytes(text.as_bytes())
    }

    /// After `value`'s two bytes, little-endian.
    #[must_use]
    pub const fn u16_le(self, value: u16) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `value`'s four bytes, little-endian.
    #[must_use]
    pub const fn u32_le(self, value: u32) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `value`'s eight bytes, little-endian.
    #[must_use]
    pub const fn u64_le(self, value: u64) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `value`'s sixteen bytes, little-endian.
    #[must_use]
    pub const fn u128_le(self, value: u128) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `word` folded whole: one xor of all 64 bits and one multiply, FNV-1a's step over a
    /// 64-bit symbol. NOT [`Fnv1a64::u64_le`] (eight byte steps): a different hash of the same
    /// value, for hot keys over words (a layout's inputs, a solver key's `u32`s widened, a
    /// trace of sizes) where one step a word is the point.
    #[inline]
    #[must_use]
    pub const fn word(self, word: u64) -> Fnv1a64 {
        Fnv1a64 { state: (self.state ^ word).wrapping_mul(FNV64_PRIME) }
    }
}

/// Every integer little-endian at its own width, `usize` and `isize` as 64 bits.
impl Hasher for Fnv1a64 {
    fn finish(&self) -> u64 {
        self.state
    }

    fn write(&mut self, bytes: &[u8]) {
        *self = self.bytes(bytes);
    }

    #[inline]
    fn write_u8(&mut self, it: u8) {
        self.write(&[it]);
    }

    #[inline]
    fn write_u16(&mut self, it: u16) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_u32(&mut self, it: u32) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_u64(&mut self, it: u64) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_u128(&mut self, it: u128) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_usize(&mut self, it: usize) {
        #[cfg(target_pointer_width = "64")]
        self.write(&it.to_le_bytes());
        #[cfg(target_pointer_width = "32")]
        self.write(&u64::from(u32::from_ne_bytes(it.to_ne_bytes())).to_le_bytes());
    }

    #[inline]
    fn write_i8(&mut self, it: i8) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_i16(&mut self, it: i16) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_i32(&mut self, it: i32) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_i64(&mut self, it: i64) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_i128(&mut self, it: i128) {
        self.write(&it.to_le_bytes());
    }

    #[inline]
    fn write_isize(&mut self, it: isize) {
        #[cfg(target_pointer_width = "64")]
        self.write(&it.to_le_bytes());
        #[cfg(target_pointer_width = "32")]
        self.write(&i64::from(i32::from_ne_bytes(it.to_ne_bytes())).to_le_bytes());
    }
}

/// Text written with `write!` is hashed as its UTF-8 bytes, with nothing allocated.
impl fmt::Write for Fnv1a64 {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        *self = self.str(text);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;
    use core::hash::Hasher as _;

    use super::{FNV64_OFFSET, FNV64_PRIME, Fnv1a32, Fnv1a64, fnv1a_32, fnv1a_64};

    /// The vectors of draft-eastlake-fnv's test suite (section 7, "FNV1a" rows) and of Noll's
    /// `test_fnv.c`.
    #[test]
    fn known_hashes() {
        let cases64: [(&[u8], u64); 5] = [
            (b"", 0xcbf2_9ce4_8422_2325),
            (b"a", 0xaf63_dc4c_8601_ec8c),
            (b"foobar", 0x8594_4171_f739_67e8),
            (b"\0", 0xaf63_bd4c_8601_b7df),
            (b"chongo was here!\n", 0x4681_0940_eff5_f915),
        ];
        for (input, want) in cases64 {
            assert_eq!(fnv1a_64(input), want, "{input:?}");
        }
        let cases32: [(&[u8], u32); 4] = [
            (b"", 0x811c_9dc5),
            (b"a", 0xe40c_292c),
            (b"foobar", 0xbf9c_f968),
            (b"\0", 0x050c_5d1f),
        ];
        for (input, want) in cases32 {
            assert_eq!(fnv1a_32(input), want, "{input:?}");
        }
    }

    /// A `const` item can hold a hash, and a constant folds the same as at run time.
    #[test]
    fn const_hashes_equal_run_time_ones() {
        const FOOBAR: u64 = fnv1a_64(b"foobar");
        const PARTS: u64 = Fnv1a64::new().str("foo").bytes(b"ba").byte(b'r').get();
        assert_eq!(FOOBAR, 0x8594_4171_f739_67e8);
        assert_eq!(PARTS, FOOBAR);
    }

    #[test]
    fn parts_hash_as_the_whole() {
        let whole = fnv1a_64(b"chongo was here!\n");
        for cut in 0..=17 {
            let (head, tail) = b"chongo was here!\n".split_at(cut);
            let chained = Fnv1a64::from_state(fnv1a_64(head)).bytes(tail).get();
            assert_eq!(chained, whole, "cut at {cut}");
        }
    }

    /// Integers are little-endian at their width on every target, through every door.
    #[test]
    fn integers_are_little_endian() {
        let value = 0x0102_0304_0506_0708_u64;
        let want = fnv1a_64(&[8, 7, 6, 5, 4, 3, 2, 1]);
        assert_eq!(Fnv1a64::new().u64_le(value).get(), want);
        let mut hasher = Fnv1a64::new();
        hasher.write_u64(value);
        assert_eq!(hasher.finish(), want);
        let mut hasher = Fnv1a64::new();
        hasher.write_usize(0x0506_0708);
        assert_eq!(hasher.finish(), fnv1a_64(&[8, 7, 6, 5, 0, 0, 0, 0]));
        let mut hasher = Fnv1a64::new();
        hasher.write_i32(-1);
        assert_eq!(hasher.finish(), fnv1a_64(&[0xff; 4]));
    }

    /// A word is one step, as the copies it replaced wrote it (`(h ^ w) * prime`), and is not
    /// the hash of its eight bytes.
    #[test]
    fn a_word_is_one_step() {
        let h = Fnv1a64::new();
        assert_eq!(h.word(0x0102_0304_0506_0708).get(), (FNV64_OFFSET ^ 0x0102_0304_0506_0708).wrapping_mul(FNV64_PRIME));
        assert_eq!(h.word(u64::from(b'a')).get(), fnv1a_64(b"a"));
        assert_ne!(h.word(0x0102_0304_0506_0708).get(), h.u64_le(0x0102_0304_0506_0708).get());
        const WORDS: u64 = Fnv1a64::new().word(1).word(2).get();
        assert_eq!(WORDS, ((FNV64_OFFSET ^ 1).wrapping_mul(FNV64_PRIME) ^ 2).wrapping_mul(FNV64_PRIME));
    }

    #[test]
    fn parts_hash_as_the_whole_at_32_bits() {
        let whole = fnv1a_32(b"chongo was here!\n");
        for cut in 0..=17 {
            let (head, tail) = b"chongo was here!\n".split_at(cut);
            assert_eq!(Fnv1a32::new().bytes(head).bytes(tail).get(), whole, "cut at {cut}");
        }
        const PARTS: u32 = Fnv1a32::new().bytes(b"fooba").byte(b'r').get();
        assert_eq!(PARTS, 0xbf9c_f968);
    }

    #[test]
    fn formatted_text_hashes_as_its_bytes() {
        let mut hasher = Fnv1a64::new();
        assert_eq!(write!(hasher, "{}{}", "foo", 42), Ok(()));
        assert_eq!(hasher.get(), fnv1a_64(b"foo42"));
    }
}
