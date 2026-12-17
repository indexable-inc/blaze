//! base64 (RFC 4648, sections 4 and 5), in place of the `base64` crate (docs/plan/third-party.md:
//! blaze-http's proxy credentials, blaze-pg's SCRAM).
//!
//! An [`Engine`] is an alphabet and a padding rule: [`STANDARD`], [`STANDARD_NO_PAD`],
//! [`URL_SAFE`] and [`URL_SAFE_NO_PAD`] are the four RFC 4648 names. Encoding writes into the
//! caller's buffer ([`Engine::encode_into`], sized by [`Engine::encoded_len`]) or appends to a
//! [`String<A>`](blaze_own::String) in the allocator the caller names; nothing allocates
//! otherwise.
//!
//! Decoding is canonical, so one text has one meaning: a padded engine requires the padding and
//! an unpadded one refuses it; bits past the last whole byte must be zero; a byte outside the
//! alphabet, a length no encoding has, and padding anywhere but the end are each a
//! [`DecodeError`] naming the byte offset. Line breaks are not skipped (MIME's form is not
//! read): a caller that has them removes them first.
//!
//! [`Forgiving`] ([`STANDARD_FORGIVING`]) is the one non-canonical reading, for input a third
//! party specifies so (WHATWG forgiving-base64, simdutf's loose `base64_to_binary`): whitespace
//! skipped, padding optional, trailing bits dropped, decoded in place.
//!
//! The tables and the quantum loop are adapted from makepad/relax (MIT), `libs/base64/src/base64.rs`;
//! its decoder read `=` as a zero symbol anywhere and did not check the trailing bits, both of
//! which are refused here.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{
    String, Vec,
    planted::{NoPlant, Planted},
};

mod plant;
#[cfg(test)]
mod tests;

pub use plant::Base64Plant;

/// The value of a byte that is no symbol of an alphabet.
const NOT_A_SYMBOL: u8 = 0xFF;
const INITIAL_BYTES: usize = 4096;

/// An alphabet of 64 symbols and the table back from a byte to its value.
#[derive(Debug)]
pub struct Alphabet {
    symbols: [u8; 64],
    values: [u8; 256],
}

impl Alphabet {
    /// The alphabet of `symbols`, in value order. Panics if a symbol is outside ASCII,
    /// repeats, or is `=`. Constant alphabets are checked at compile time.
    pub const fn new(symbols: &[u8; 64]) -> Alphabet {
        let mut values = [NOT_A_SYMBOL; 256];
        let mut remaining: &[u8] = symbols;
        let mut i = 0u8;
        while let [symbol, rest @ ..] = remaining {
            assert!(symbol.is_ascii(), "base64 symbols must be ASCII");
            assert!(*symbol != b'=', "`=` is the padding, never a symbol");
            // Zero-extend in const evaluation, where usize::from is unavailable.
            let mut index = 0usize.to_le_bytes();
            let [low, ..] = &mut index;
            *low = *symbol;
            let (_, tail) = values.split_at_mut(usize::from_le_bytes(index));
            if let [slot, ..] = tail {
                assert!(*slot == NOT_A_SYMBOL, "a base64 symbol repeats");
                *slot = i;
            }
            i += 1;
            remaining = rest;
        }
        Alphabet { symbols: *symbols, values }
    }

    /// The symbol for the value `v` (its low six bits).
    #[inline]
    fn symbol(&self, v: u8) -> u8 {
        self.symbols.get(usize::from(v & 0x3f)).copied().unwrap_or_default()
    }

    #[inline]
    fn value(&self, byte: u8, at: usize) -> Result<u8, DecodeError> {
        match self.values.get(usize::from(byte)).copied() {
            Some(NOT_A_SYMBOL) if byte == b'=' => Err(DecodeError::Padding { at }),
            Some(NOT_A_SYMBOL) | None => Err(DecodeError::NotASymbol { at, byte }),
            Some(v) => Ok(v),
        }
    }
}

/// RFC 4648 section 4: `A`-`Z`, `a`-`z`, `0`-`9`, `+`, `/`.
pub const STANDARD_ALPHABET: Alphabet =
    Alphabet::new(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/");

/// RFC 4648 section 5: as the standard one with `-` and `_` for `+` and `/`.
pub const URL_SAFE_ALPHABET: Alphabet =
    Alphabet::new(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_");

/// Whether an encoding ends in `=` up to a multiple of four symbols.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Padding {
    /// Written on encode, required on decode.
    Padded,
    /// Never written, refused on decode.
    Unpadded,
}

/// An alphabet and a padding rule.
#[derive(Clone, Copy, Debug)]
pub struct Engine {
    alphabet: &'static Alphabet,
    padding: Padding,
}

static STANDARD_TABLE: Alphabet = STANDARD_ALPHABET;
static URL_SAFE_TABLE: Alphabet = URL_SAFE_ALPHABET;

/// The standard alphabet, padded: what HTTP Basic credentials and SCRAM use.
pub const STANDARD: Engine = Engine::new(&STANDARD_TABLE, Padding::Padded);
/// The standard alphabet, unpadded.
pub const STANDARD_NO_PAD: Engine = Engine::new(&STANDARD_TABLE, Padding::Unpadded);
/// The URL-safe alphabet, padded.
pub const URL_SAFE: Engine = Engine::new(&URL_SAFE_TABLE, Padding::Padded);
/// The URL-safe alphabet, unpadded: what a name in a URL or a path uses.
pub const URL_SAFE_NO_PAD: Engine = Engine::new(&URL_SAFE_TABLE, Padding::Unpadded);

/// The forgiving reading of an alphabet: WHATWG Infra's forgiving-base64 decode, which is
/// simdutf's `base64_to_binary` with its loose last chunk (the kitty graphics protocol's payload,
/// as ghostty reads it). Decode only: an encoding is written by an [`Engine`].
///
/// ASCII whitespace (space, tab, LF, FF, CR) is skipped anywhere; padding is optional, but when
/// present it is at most two `=` at the end (whitespace between them allowed) and completes the
/// symbols to a multiple of four; bits past the last whole byte are dropped unchecked. So several
/// texts mean the same bytes: this is the form for a third party's input that is specified so,
/// never for blaze's own records.
#[derive(Clone, Copy, Debug)]
pub struct Forgiving {
    alphabet: &'static Alphabet,
}

/// The standard alphabet, read forgivingly.
pub const STANDARD_FORGIVING: Forgiving = Forgiving { alphabet: &STANDARD_TABLE };

impl Forgiving {
    /// Decodes `buf` in place into its own start (the decoded bytes are never more than the
    /// symbols already read); the bytes written. On an error, what `buf` holds is unspecified.
    /// Offsets in the error are into `buf`; `Length`'s `len` counts the symbols, whitespace
    /// and padding left out.
    pub fn decode_in_place(&self, buf: &mut [u8]) -> Result<usize, DecodeError> {
        let is_space = |b: u8| matches!(b, b' ' | b'\t' | b'\n' | b'\x0c' | b'\r');
        // The padding off the end, through whitespace: `end` is past the last symbol.
        let mut end = buf.len();
        let mut pads = 0usize;
        let mut first_pad = end;
        for (at, &byte) in buf.iter().enumerate().rev() {
            match byte {
                b if is_space(b) => {}
                b'=' if pads == 2 => return Err(DecodeError::Padding { at }),
                b'=' => {
                    pads += 1;
                    first_pad = at;
                }
                _ => break,
            }
            end = at;
        }
        let (mut acc, mut held, mut o, mut symbols) = (0u32, 0usize, 0usize, 0usize);
        for at in 0..end {
            let byte = *buf.get(at).ok_or(DecodeError::Length { len: end })?;
            if is_space(byte) {
                continue;
            }
            let v = self.alphabet.value(byte, at)?;
            acc = (acc << 6) | u32::from(v);
            held += 1;
            symbols += 1;
            if held == 4 {
                // Four symbols are 24 bits; the output index trails the input's, so this writes
                // only bytes already read.
                let [_, b0, b1, b2] = acc.to_be_bytes();
                buf.get_mut(o..o + 3).ok_or(DecodeError::Length { len: symbols })?
                    .copy_from_slice(&[b0, b1, b2]);
                o += 3;
                (acc, held) = (0, 0);
            }
        }
        match held {
            0 => {}
            // 12 bits: one byte, four bits dropped.
            2 => {
                let [.., b0] = (acc >> 4).to_be_bytes();
                *buf.get_mut(o).ok_or(DecodeError::Length { len: symbols })? = b0;
                o += 1;
            }
            // 18 bits: two bytes, two bits dropped.
            3 => {
                let [.., b0, b1] = (acc >> 2).to_be_bytes();
                buf.get_mut(o..o + 2).ok_or(DecodeError::Length { len: symbols })?
                    .copy_from_slice(&[b0, b1]);
                o += 2;
            }
            _ => return Err(DecodeError::Length { len: symbols }),
        }
        if pads > 0 && (symbols + pads) % 4 != 0 {
            return Err(DecodeError::Padding { at: first_pad });
        }
        Ok(o)
    }
}

/// The caller's buffer is shorter than the output.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OutputTooSmall {
    /// The bytes the output needs.
    pub need: usize,
    /// The bytes the buffer has.
    pub have: usize,
}

impl fmt::Display for OutputTooSmall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "base64 output needs {} bytes, the buffer has {}", self.need, self.have)
    }
}

impl core::error::Error for OutputTooSmall {}

/// Why a text is no canonical base64 of an engine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DecodeError {
    /// The byte at `at` is no symbol of the alphabet.
    NotASymbol { at: usize, byte: u8 },
    /// No encoding is `len` bytes long: a padded one is a multiple of four, an unpadded one is
    /// never one more than a multiple of four.
    Length { len: usize },
    /// `=` at `at`: inside the text, more than two, or in an unpadded engine's input. (A
    /// padded engine's text missing its padding has a length no multiple of four: `Length`.)
    Padding { at: usize },
    /// The symbol at `at` carries bits past the last whole byte that are not zero: another
    /// text means the same bytes, so this one is not canonical.
    TrailingBits { at: usize },
    /// The caller's buffer is shorter than the decoded bytes.
    OutputTooSmall(OutputTooSmall),
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DecodeError::NotASymbol { at, byte } => {
                write!(f, "byte {byte:#04x} at offset {at} is no base64 symbol of this alphabet")
            }
            DecodeError::Length { len } => write!(f, "no base64 text of this engine is {len} bytes long"),
            DecodeError::Padding { at } => write!(f, "`=` at offset {at} is not padding this engine allows"),
            DecodeError::TrailingBits { at } => write!(
                f,
                "the base64 symbol at offset {at} sets bits past the last byte (not canonical)"
            ),
            DecodeError::OutputTooSmall(small) => small.fmt(f),
        }
    }
}

impl core::error::Error for DecodeError {}

impl Engine {
    /// An engine of `alphabet` and `padding`.
    pub const fn new(alphabet: &'static Alphabet, padding: Padding) -> Engine {
        Engine { alphabet, padding }
    }

    /// The padding rule.
    pub const fn padding(&self) -> Padding {
        self.padding
    }

    /// The length of the encoding of `len` bytes; `None` past `usize`.
    pub const fn encoded_len(&self, len: usize) -> Option<usize> {
        let Some(full) = (len / 3).checked_mul(4) else { return None };
        let tail = match (len % 3, self.padding) {
            (0, Padding::Padded | Padding::Unpadded) => 0,
            (_, Padding::Padded) => 4,
            (1, Padding::Unpadded) => 2,
            (_, Padding::Unpadded) => 3,
        };
        full.checked_add(tail)
    }

    /// The most bytes a text of `len` bytes decodes to.
    pub const fn decoded_len_most(&self, len: usize) -> usize {
        len / 4 * 3 + match len % 4 {
            2 => 1,
            3 => 2,
            _ => 0,
        }
    }

    /// Writes the encoding of `input` to the start of `out`; the bytes written.
    pub fn encode_into(&self, input: &[u8], out: &mut [u8]) -> Result<usize, OutputTooSmall> {
        self.encode_into_planted(input, out, NoPlant)
    }

    /// [`Engine::encode_into`] with its plant seam: `plant` is [`NoPlant`] where it ships and a
    /// [`Base64Plant`] under the round trip's control (D165).
    pub fn encode_into_planted(
        &self,
        input: &[u8],
        out: &mut [u8],
        plant: impl Planted<Base64Plant>,
    ) -> Result<usize, OutputTooSmall> {
        let need = match self.encoded_len(input.len()) {
            Some(need) => need,
            None => return Err(OutputTooSmall { need: usize::MAX, have: out.len() }),
        };
        let Some(out) = out.get_mut(..need) else {
            return Err(OutputTooSmall { need, have: out.len() });
        };
        let mut slots = out.iter_mut();
        self.encode_quanta(input, plant, |bytes| {
            for (&byte, slot) in bytes.iter().zip(slots.by_ref()) {
                *slot = byte;
            }
        });
        Ok(need)
    }

    /// Emit a whole quantum per call, with padding confined to the last quantum.
    fn encode_quanta(
        &self,
        mut input: &[u8],
        plant: impl Planted<Base64Plant>,
        mut write: impl FnMut(&[u8]),
    ) {
        let a = self.alphabet;
        while let &[b0, b1, b2, ref rest @ ..] = input {
            write(&[
                a.symbol(b0 >> 2),
                a.symbol((b0 << 4) | (b1 >> 4)),
                a.symbol((b1 << 2) | (b2 >> 6)),
                a.symbol(b2),
            ]);
            input = rest;
        }
        match *input {
            [] => {}
            [b0] => {
                let (x, y) = (a.symbol(b0 >> 2), a.symbol(b0 << 4));
                match self.padding {
                    Padding::Padded => write(&[x, y, b'=', b'=']),
                    Padding::Unpadded => write(&[x, y]),
                }
            }
            [b0, b1, ..] => {
                let third = b1 << 2;
                let third = if plant.has(Base64Plant::TailSetsBit) { third | 1 } else { third };
                let x = a.symbol(b0 >> 2);
                let y = a.symbol((b0 << 4) | (b1 >> 4));
                let z = a.symbol(third);
                match self.padding {
                    Padding::Padded => write(&[x, y, z, b'=']),
                    Padding::Unpadded => write(&[x, y, z]),
                }
            }
        }
    }

    /// Appends the encoding of `input` to `out`.
    pub fn encode_append<A: Allocator>(&self, input: &[u8], out: &mut String<A>) {
        if let Some(need) = self.encoded_len(input.len()) {
            out.reserve(need.min(INITIAL_BYTES));
        }
        self.encode_quanta(input, NoPlant, |symbols| {
            for &byte in symbols {
                out.push(char::from(byte));
            }
        });
    }

    /// Appends `input` encoded to `out`, bytes in the caller's allocator: [`Engine::encode_append`]
    /// for a writer that builds a wire message (an HTTP header, a protocol frame) as bytes.
    pub fn encode_append_bytes<A: Allocator>(&self, input: &[u8], out: &mut Vec<u8, A>) {
        if let Some(need) = self.encoded_len(input.len()) {
            out.reserve(need.min(INITIAL_BYTES));
        }
        self.encode_quanta(input, NoPlant, |symbols| out.extend_from_slice(symbols));
    }

    /// The encoding of `input`, in `alloc`.
    pub fn encode_in<A: Allocator>(&self, input: &[u8], alloc: A) -> String<A> {
        let mut out = String::new_in(alloc);
        self.encode_append(input, &mut out);
        out
    }

    /// Decodes `input` into the start of `out`; the bytes written. Nothing is written past
    /// them; on an error, what `out` holds is unspecified.
    pub fn decode_into(&self, input: &[u8], out: &mut [u8]) -> Result<usize, DecodeError> {
        let symbols = self.symbols_of(input)?;
        let need = self.decoded_len_most(symbols);
        let have = out.len();
        if have < need {
            return Err(DecodeError::OutputTooSmall(OutputTooSmall { need, have }));
        }
        let mut slots = out.iter_mut();
        self.decode_symbols(input, symbols, |byte| {
            let slot = slots.next().ok_or(DecodeError::OutputTooSmall(OutputTooSmall {
                need: have + 1,
                have,
            }))?;
            *slot = byte;
            Ok(())
        })
    }

    /// The same canonical checks apply when validating before allocation and when writing.
    fn decode_symbols(
        &self,
        input: &[u8],
        symbols: usize,
        mut write: impl FnMut(u8) -> Result<(), DecodeError>,
    ) -> Result<usize, DecodeError> {
        let value = |at: usize| -> Result<u8, DecodeError> {
            let byte = *input.get(at).ok_or(DecodeError::Length { len: input.len() })?;
            self.alphabet.value(byte, at)
        };
        let full = symbols / 4 * 4;
        let mut o = 0;
        let mut i = 0;
        while i < full {
            let (v0, v1, v2, v3) = (value(i)?, value(i + 1)?, value(i + 2)?, value(i + 3)?);
            write((v0 << 2) | (v1 >> 4))?;
            write((v1 << 4) | (v2 >> 2))?;
            write((v2 << 6) | v3)?;
            i += 4;
            o += 3;
        }
        match symbols - full {
            0 => {}
            2 => {
                let (v0, v1) = (value(i)?, value(i + 1)?);
                if v1 & 0x0F != 0 {
                    return Err(DecodeError::TrailingBits { at: i + 1 });
                }
                write((v0 << 2) | (v1 >> 4))?;
                o += 1;
            }
            3 => {
                let (v0, v1, v2) = (value(i)?, value(i + 1)?, value(i + 2)?);
                if v2 & 0x03 != 0 {
                    return Err(DecodeError::TrailingBits { at: i + 2 });
                }
                write((v0 << 2) | (v1 >> 4))?;
                write((v1 << 4) | (v2 >> 2))?;
                o += 2;
            }
            _ => return Err(DecodeError::Length { len: input.len() }),
        }
        Ok(o)
    }

    /// The decoding of `input`, in `alloc`. Invalid input allocates nothing.
    pub fn decode_in<A: Allocator>(&self, input: &[u8], alloc: A) -> Result<Vec<u8, A>, DecodeError> {
        let symbols = self.symbols_of(input)?;
        let need = self.decode_symbols(input, symbols, |_| Ok(()))?;
        let mut out = Vec::with_capacity_in(need.min(INITIAL_BYTES), alloc);
        self.decode_symbols(input, symbols, |byte| {
            out.push(byte);
            Ok(())
        })?;
        Ok(out)
    }

    /// How many of `input`'s bytes are symbols, the padding checked off the end.
    fn symbols_of(&self, input: &[u8]) -> Result<usize, DecodeError> {
        let len = input.len();
        let symbols = match self.padding {
            Padding::Unpadded => len,
            Padding::Padded => {
                if len % 4 != 0 {
                    return Err(DecodeError::Length { len });
                }
                let pads = input.iter().rev().take(2).take_while(|&&b| b == b'=').count();
                len - pads
            }
        };
        match symbols % 4 {
            1 => Err(DecodeError::Length { len }),
            _ => Ok(symbols),
        }
    }
}
