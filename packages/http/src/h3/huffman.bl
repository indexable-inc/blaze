//! HPACK's Huffman code (RFC 7541, appendix B), which QPACK's string literals use (RFC 9204,
//! 4.1.2). Only decoding: the core writes its strings without Huffman.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_own::AllocFailure;
use crate::Scratch;

/// The codes of RFC 7541's Appendix B, by length: each length's (code, symbol) pairs sorted by
/// code, symbol 256 being EOS. Generated from the RFC's table; a test checks it is prefix-free
/// and round-trips every byte.
pub(super) const BY_LEN: [&[(u32, u16)]; 31] = [
    &[],
    &[],
    &[],
    &[],
    &[],
    &[
        (0x0, 48),
        (0x1, 49),
        (0x2, 50),
        (0x3, 97),
        (0x4, 99),
        (0x5, 101),
        (0x6, 105),
        (0x7, 111),
        (0x8, 115),
        (0x9, 116),
    ],
    &[
        (0x14, 32),
        (0x15, 37),
        (0x16, 45),
        (0x17, 46),
        (0x18, 47),
        (0x19, 51),
        (0x1a, 52),
        (0x1b, 53),
        (0x1c, 54),
        (0x1d, 55),
        (0x1e, 56),
        (0x1f, 57),
        (0x20, 61),
        (0x21, 65),
        (0x22, 95),
        (0x23, 98),
        (0x24, 100),
        (0x25, 102),
        (0x26, 103),
        (0x27, 104),
        (0x28, 108),
        (0x29, 109),
        (0x2a, 110),
        (0x2b, 112),
        (0x2c, 114),
        (0x2d, 117),
    ],
    &[
        (0x5c, 58),
        (0x5d, 66),
        (0x5e, 67),
        (0x5f, 68),
        (0x60, 69),
        (0x61, 70),
        (0x62, 71),
        (0x63, 72),
        (0x64, 73),
        (0x65, 74),
        (0x66, 75),
        (0x67, 76),
        (0x68, 77),
        (0x69, 78),
        (0x6a, 79),
        (0x6b, 80),
        (0x6c, 81),
        (0x6d, 82),
        (0x6e, 83),
        (0x6f, 84),
        (0x70, 85),
        (0x71, 86),
        (0x72, 87),
        (0x73, 89),
        (0x74, 106),
        (0x75, 107),
        (0x76, 113),
        (0x77, 118),
        (0x78, 119),
        (0x79, 120),
        (0x7a, 121),
        (0x7b, 122),
    ],
    &[(0xf8, 38), (0xf9, 42), (0xfa, 44), (0xfb, 59), (0xfc, 88), (0xfd, 90)],
    &[],
    &[(0x3f8, 33), (0x3f9, 34), (0x3fa, 40), (0x3fb, 41), (0x3fc, 63)],
    &[(0x7fa, 39), (0x7fb, 43), (0x7fc, 124)],
    &[(0xffa, 35), (0xffb, 62)],
    &[(0x1ff8, 0), (0x1ff9, 36), (0x1ffa, 64), (0x1ffb, 91), (0x1ffc, 93), (0x1ffd, 126)],
    &[(0x3ffc, 94), (0x3ffd, 125)],
    &[(0x7ffc, 60), (0x7ffd, 96), (0x7ffe, 123)],
    &[],
    &[],
    &[],
    &[(0x7fff0, 92), (0x7fff1, 195), (0x7fff2, 208)],
    &[
        (0xfffe6, 128),
        (0xfffe7, 130),
        (0xfffe8, 131),
        (0xfffe9, 162),
        (0xfffea, 184),
        (0xfffeb, 194),
        (0xfffec, 224),
        (0xfffed, 226),
    ],
    &[
        (0x1fffdc, 153),
        (0x1fffdd, 161),
        (0x1fffde, 167),
        (0x1fffdf, 172),
        (0x1fffe0, 176),
        (0x1fffe1, 177),
        (0x1fffe2, 179),
        (0x1fffe3, 209),
        (0x1fffe4, 216),
        (0x1fffe5, 217),
        (0x1fffe6, 227),
        (0x1fffe7, 229),
        (0x1fffe8, 230),
    ],
    &[
        (0x3fffd2, 129),
        (0x3fffd3, 132),
        (0x3fffd4, 133),
        (0x3fffd5, 134),
        (0x3fffd6, 136),
        (0x3fffd7, 146),
        (0x3fffd8, 154),
        (0x3fffd9, 156),
        (0x3fffda, 160),
        (0x3fffdb, 163),
        (0x3fffdc, 164),
        (0x3fffdd, 169),
        (0x3fffde, 170),
        (0x3fffdf, 173),
        (0x3fffe0, 178),
        (0x3fffe1, 181),
        (0x3fffe2, 185),
        (0x3fffe3, 186),
        (0x3fffe4, 187),
        (0x3fffe5, 189),
        (0x3fffe6, 190),
        (0x3fffe7, 196),
        (0x3fffe8, 198),
        (0x3fffe9, 228),
        (0x3fffea, 232),
        (0x3fffeb, 233),
    ],
    &[
        (0x7fffd8, 1),
        (0x7fffd9, 135),
        (0x7fffda, 137),
        (0x7fffdb, 138),
        (0x7fffdc, 139),
        (0x7fffdd, 140),
        (0x7fffde, 141),
        (0x7fffdf, 143),
        (0x7fffe0, 147),
        (0x7fffe1, 149),
        (0x7fffe2, 150),
        (0x7fffe3, 151),
        (0x7fffe4, 152),
        (0x7fffe5, 155),
        (0x7fffe6, 157),
        (0x7fffe7, 158),
        (0x7fffe8, 165),
        (0x7fffe9, 166),
        (0x7fffea, 168),
        (0x7fffeb, 174),
        (0x7fffec, 175),
        (0x7fffed, 180),
        (0x7fffee, 182),
        (0x7fffef, 183),
        (0x7ffff0, 188),
        (0x7ffff1, 191),
        (0x7ffff2, 197),
        (0x7ffff3, 231),
        (0x7ffff4, 239),
    ],
    &[
        (0xffffea, 9),
        (0xffffeb, 142),
        (0xffffec, 144),
        (0xffffed, 145),
        (0xffffee, 148),
        (0xffffef, 159),
        (0xfffff0, 171),
        (0xfffff1, 206),
        (0xfffff2, 215),
        (0xfffff3, 225),
        (0xfffff4, 236),
        (0xfffff5, 237),
    ],
    &[(0x1ffffec, 199), (0x1ffffed, 207), (0x1ffffee, 234), (0x1ffffef, 235)],
    &[
        (0x3ffffe0, 192),
        (0x3ffffe1, 193),
        (0x3ffffe2, 200),
        (0x3ffffe3, 201),
        (0x3ffffe4, 202),
        (0x3ffffe5, 205),
        (0x3ffffe6, 210),
        (0x3ffffe7, 213),
        (0x3ffffe8, 218),
        (0x3ffffe9, 219),
        (0x3ffffea, 238),
        (0x3ffffeb, 240),
        (0x3ffffec, 242),
        (0x3ffffed, 243),
        (0x3ffffee, 255),
    ],
    &[
        (0x7ffffde, 203),
        (0x7ffffdf, 204),
        (0x7ffffe0, 211),
        (0x7ffffe1, 212),
        (0x7ffffe2, 214),
        (0x7ffffe3, 221),
        (0x7ffffe4, 222),
        (0x7ffffe5, 223),
        (0x7ffffe6, 241),
        (0x7ffffe7, 244),
        (0x7ffffe8, 245),
        (0x7ffffe9, 246),
        (0x7ffffea, 247),
        (0x7ffffeb, 248),
        (0x7ffffec, 250),
        (0x7ffffed, 251),
        (0x7ffffee, 252),
        (0x7ffffef, 253),
        (0x7fffff0, 254),
    ],
    &[
        (0xfffffe2, 2),
        (0xfffffe3, 3),
        (0xfffffe4, 4),
        (0xfffffe5, 5),
        (0xfffffe6, 6),
        (0xfffffe7, 7),
        (0xfffffe8, 8),
        (0xfffffe9, 11),
        (0xfffffea, 12),
        (0xfffffeb, 14),
        (0xfffffec, 15),
        (0xfffffed, 16),
        (0xfffffee, 17),
        (0xfffffef, 18),
        (0xffffff0, 19),
        (0xffffff1, 20),
        (0xffffff2, 21),
        (0xffffff3, 23),
        (0xffffff4, 24),
        (0xffffff5, 25),
        (0xffffff6, 26),
        (0xffffff7, 27),
        (0xffffff8, 28),
        (0xffffff9, 29),
        (0xffffffa, 30),
        (0xffffffb, 31),
        (0xffffffc, 127),
        (0xffffffd, 220),
        (0xffffffe, 249),
    ],
    &[],
    &[(0x3ffffffc, 10), (0x3ffffffd, 13), (0x3ffffffe, 22), (0x3fffffff, 256)],
];

/// Each symbol's (code, length), for the test's encoder.
#[cfg(test)]
pub(super) const CODES: [(u32, u8); 257] = [
    (0x1ff8, 13),
    (0x7fffd8, 23),
    (0xfffffe2, 28),
    (0xfffffe3, 28),
    (0xfffffe4, 28),
    (0xfffffe5, 28),
    (0xfffffe6, 28),
    (0xfffffe7, 28),
    (0xfffffe8, 28),
    (0xffffea, 24),
    (0x3ffffffc, 30),
    (0xfffffe9, 28),
    (0xfffffea, 28),
    (0x3ffffffd, 30),
    (0xfffffeb, 28),
    (0xfffffec, 28),
    (0xfffffed, 28),
    (0xfffffee, 28),
    (0xfffffef, 28),
    (0xffffff0, 28),
    (0xffffff1, 28),
    (0xffffff2, 28),
    (0x3ffffffe, 30),
    (0xffffff3, 28),
    (0xffffff4, 28),
    (0xffffff5, 28),
    (0xffffff6, 28),
    (0xffffff7, 28),
    (0xffffff8, 28),
    (0xffffff9, 28),
    (0xffffffa, 28),
    (0xffffffb, 28),
    (0x14, 6),
    (0x3f8, 10),
    (0x3f9, 10),
    (0xffa, 12),
    (0x1ff9, 13),
    (0x15, 6),
    (0xf8, 8),
    (0x7fa, 11),
    (0x3fa, 10),
    (0x3fb, 10),
    (0xf9, 8),
    (0x7fb, 11),
    (0xfa, 8),
    (0x16, 6),
    (0x17, 6),
    (0x18, 6),
    (0x0, 5),
    (0x1, 5),
    (0x2, 5),
    (0x19, 6),
    (0x1a, 6),
    (0x1b, 6),
    (0x1c, 6),
    (0x1d, 6),
    (0x1e, 6),
    (0x1f, 6),
    (0x5c, 7),
    (0xfb, 8),
    (0x7ffc, 15),
    (0x20, 6),
    (0xffb, 12),
    (0x3fc, 10),
    (0x1ffa, 13),
    (0x21, 6),
    (0x5d, 7),
    (0x5e, 7),
    (0x5f, 7),
    (0x60, 7),
    (0x61, 7),
    (0x62, 7),
    (0x63, 7),
    (0x64, 7),
    (0x65, 7),
    (0x66, 7),
    (0x67, 7),
    (0x68, 7),
    (0x69, 7),
    (0x6a, 7),
    (0x6b, 7),
    (0x6c, 7),
    (0x6d, 7),
    (0x6e, 7),
    (0x6f, 7),
    (0x70, 7),
    (0x71, 7),
    (0x72, 7),
    (0xfc, 8),
    (0x73, 7),
    (0xfd, 8),
    (0x1ffb, 13),
    (0x7fff0, 19),
    (0x1ffc, 13),
    (0x3ffc, 14),
    (0x22, 6),
    (0x7ffd, 15),
    (0x3, 5),
    (0x23, 6),
    (0x4, 5),
    (0x24, 6),
    (0x5, 5),
    (0x25, 6),
    (0x26, 6),
    (0x27, 6),
    (0x6, 5),
    (0x74, 7),
    (0x75, 7),
    (0x28, 6),
    (0x29, 6),
    (0x2a, 6),
    (0x7, 5),
    (0x2b, 6),
    (0x76, 7),
    (0x2c, 6),
    (0x8, 5),
    (0x9, 5),
    (0x2d, 6),
    (0x77, 7),
    (0x78, 7),
    (0x79, 7),
    (0x7a, 7),
    (0x7b, 7),
    (0x7ffe, 15),
    (0x7fc, 11),
    (0x3ffd, 14),
    (0x1ffd, 13),
    (0xffffffc, 28),
    (0xfffe6, 20),
    (0x3fffd2, 22),
    (0xfffe7, 20),
    (0xfffe8, 20),
    (0x3fffd3, 22),
    (0x3fffd4, 22),
    (0x3fffd5, 22),
    (0x7fffd9, 23),
    (0x3fffd6, 22),
    (0x7fffda, 23),
    (0x7fffdb, 23),
    (0x7fffdc, 23),
    (0x7fffdd, 23),
    (0x7fffde, 23),
    (0xffffeb, 24),
    (0x7fffdf, 23),
    (0xffffec, 24),
    (0xffffed, 24),
    (0x3fffd7, 22),
    (0x7fffe0, 23),
    (0xffffee, 24),
    (0x7fffe1, 23),
    (0x7fffe2, 23),
    (0x7fffe3, 23),
    (0x7fffe4, 23),
    (0x1fffdc, 21),
    (0x3fffd8, 22),
    (0x7fffe5, 23),
    (0x3fffd9, 22),
    (0x7fffe6, 23),
    (0x7fffe7, 23),
    (0xffffef, 24),
    (0x3fffda, 22),
    (0x1fffdd, 21),
    (0xfffe9, 20),
    (0x3fffdb, 22),
    (0x3fffdc, 22),
    (0x7fffe8, 23),
    (0x7fffe9, 23),
    (0x1fffde, 21),
    (0x7fffea, 23),
    (0x3fffdd, 22),
    (0x3fffde, 22),
    (0xfffff0, 24),
    (0x1fffdf, 21),
    (0x3fffdf, 22),
    (0x7fffeb, 23),
    (0x7fffec, 23),
    (0x1fffe0, 21),
    (0x1fffe1, 21),
    (0x3fffe0, 22),
    (0x1fffe2, 21),
    (0x7fffed, 23),
    (0x3fffe1, 22),
    (0x7fffee, 23),
    (0x7fffef, 23),
    (0xfffea, 20),
    (0x3fffe2, 22),
    (0x3fffe3, 22),
    (0x3fffe4, 22),
    (0x7ffff0, 23),
    (0x3fffe5, 22),
    (0x3fffe6, 22),
    (0x7ffff1, 23),
    (0x3ffffe0, 26),
    (0x3ffffe1, 26),
    (0xfffeb, 20),
    (0x7fff1, 19),
    (0x3fffe7, 22),
    (0x7ffff2, 23),
    (0x3fffe8, 22),
    (0x1ffffec, 25),
    (0x3ffffe2, 26),
    (0x3ffffe3, 26),
    (0x3ffffe4, 26),
    (0x7ffffde, 27),
    (0x7ffffdf, 27),
    (0x3ffffe5, 26),
    (0xfffff1, 24),
    (0x1ffffed, 25),
    (0x7fff2, 19),
    (0x1fffe3, 21),
    (0x3ffffe6, 26),
    (0x7ffffe0, 27),
    (0x7ffffe1, 27),
    (0x3ffffe7, 26),
    (0x7ffffe2, 27),
    (0xfffff2, 24),
    (0x1fffe4, 21),
    (0x1fffe5, 21),
    (0x3ffffe8, 26),
    (0x3ffffe9, 26),
    (0xffffffd, 28),
    (0x7ffffe3, 27),
    (0x7ffffe4, 27),
    (0x7ffffe5, 27),
    (0xfffec, 20),
    (0xfffff3, 24),
    (0xfffed, 20),
    (0x1fffe6, 21),
    (0x3fffe9, 22),
    (0x1fffe7, 21),
    (0x1fffe8, 21),
    (0x7ffff3, 23),
    (0x3fffea, 22),
    (0x3fffeb, 22),
    (0x1ffffee, 25),
    (0x1ffffef, 25),
    (0xfffff4, 24),
    (0xfffff5, 24),
    (0x3ffffea, 26),
    (0x7ffff4, 23),
    (0x3ffffeb, 26),
    (0x7ffffe6, 27),
    (0x3ffffec, 26),
    (0x3ffffed, 26),
    (0x7ffffe7, 27),
    (0x7ffffe8, 27),
    (0x7ffffe9, 27),
    (0x7ffffea, 27),
    (0x7ffffeb, 27),
    (0xffffffe, 28),
    (0x7ffffec, 27),
    (0x7ffffed, 27),
    (0x7ffffee, 27),
    (0x7ffffef, 27),
    (0x7fffff0, 27),
    (0x3ffffee, 26),
    (0x3fffffff, 30),
];

/// Why bytes are not a Huffman string (RFC 7541, 5.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HuffmanError {
    Allocation(AllocFailure),
    /// Another symbol would exceed the decoded field section's remaining budget.
    OutputLimit,
    /// A code ran past 30 bits, the longest the table has.
    CodePast30Bits,
    /// The string holds EOS, which only padding may begin.
    Eos,
    /// The padding after the last symbol is longer than 7 bits.
    LongPadding,
    /// The padding is not EOS's leading ones.
    PaddingNotOnes,
}

impl fmt::Display for HuffmanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            HuffmanError::Allocation(why) => return write!(f, "allocating Huffman output: {why}"),
            HuffmanError::OutputLimit => "decoded Huffman text exceeds the field section limit",
            HuffmanError::CodePast30Bits => "a Huffman code is longer than 30 bits",
            HuffmanError::Eos => "a Huffman string holds EOS",
            HuffmanError::LongPadding => "a Huffman string's padding is longer than 7 bits",
            HuffmanError::PaddingNotOnes => "a Huffman string's padding is not EOS's leading ones",
        })
    }
}

impl core::error::Error for HuffmanError {}

/// Appends the decoding of `input` to `out`, or says why it is not a Huffman string: EOS inside
/// it, a code longer than 30 bits, or padding that is longer than 7 bits or not all ones
/// (RFC 7541, 5.2). On an error, `out` holds the symbols decoded before it.
pub(crate) fn decode(
    input: &[u8],
    out: &mut Scratch<'_, u8>,
    limit: usize,
) -> Result<(), HuffmanError> {
    let mut code: u32 = 0;
    let mut len = 0u8;
    for &byte in input {
        for mask in [128u8, 64, 32, 16, 8, 4, 2, 1] {
            len = len.checked_add(1).ok_or(HuffmanError::CodePast30Bits)?;
            let codes = BY_LEN.get(usize::from(len)).ok_or(HuffmanError::CodePast30Bits)?;
            code = code.checked_shl(1).ok_or(HuffmanError::CodePast30Bits)?
                | u32::from(byte & mask != 0);
            if let Ok(at) = codes.binary_search_by_key(&code, |&(it, _)| it) {
                let symbol = codes.get(at).ok_or(HuffmanError::CodePast30Bits)?.1;
                let Ok(byte) = u8::try_from(symbol) else { return Err(HuffmanError::Eos) };
                if out.len() >= limit {
                    return Err(HuffmanError::OutputLimit);
                }
                out.try_push(byte).map_err(HuffmanError::Allocation)?;
                code = 0;
                len = 0;
            }
        }
    }
    if len > 7 {
        return Err(HuffmanError::LongPadding);
    }
    // Only the low `len` bits have been shifted in since the last symbol.
    if code.count_ones() != u32::from(len) {
        return Err(HuffmanError::PaddingNotOnes);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::{SharedAlloc, testing};

    use super::{CODES, HuffmanError, Scratch, decode};
    use crate::{must_ok, must_some};

    fn encode(input: &[u8], alloc: SharedAlloc<'static>) -> Scratch<'static, u8> {
        let (mut acc, mut bits, mut out) = (0u64, 0u32, Scratch::new(alloc));
        for byte in input {
            let &(code, len) = must_some(CODES.get(usize::from(*byte)), "byte symbol");
            acc = (acc << len) | u64::from(code);
            bits += u32::from(len);
            while bits >= 8 {
                bits -= 8;
                let [byte, ..] = (acc >> bits).to_le_bytes();
                out.push(byte);
            }
        }
        if bits > 0 {
            let [byte, ..] = (acc << (8 - bits)).to_le_bytes();
            out.push(byte | (0xff >> bits));
        }
        out
    }

    /// RFC 7541, C.4.1 to C.4.3: request strings with Huffman.
    #[test]
    fn the_rfc_vectors_decode() {
        let cases: [(&[u8], &str); 3] = [
            (
                &[0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff],
                "www.example.com",
            ),
            (&[0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf], "no-cache"),
            (&[0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d, 0x7f], "custom-key"),
        ];
        let alloc = testing::heap().shared();
        for (bytes, text) in cases {
            let mut out = Scratch::new(alloc);
            must_ok(decode(bytes, &mut out, text.len()), "decode RFC vector");
            assert_eq!(out.as_slice(), text.as_bytes());
            assert_eq!(encode(text.as_bytes(), alloc).as_slice(), bytes);
        }
    }

    #[test]
    fn every_byte_round_trips_and_the_table_is_prefix_free() {
        let alloc = testing::heap().shared();
        let all: [u8; 256] = core::array::from_fn(|it| must_ok(u8::try_from(it), "byte index"));
        let mut out = Scratch::new(alloc);
        must_ok(decode(encode(&all, alloc).as_slice(), &mut out, all.len()), "decode all bytes");
        assert_eq!(out.as_slice(), all);
        for (a, &(code_a, len_a)) in CODES.iter().enumerate() {
            for &(code_b, len_b) in CODES.iter().skip(a + 1) {
                let shorter = len_a.min(len_b);
                assert_ne!(
                    code_a >> (len_a - shorter),
                    code_b >> (len_b - shorter),
                    "a prefix of another code"
                );
            }
        }
    }

    #[test]
    fn output_limit_stops_before_the_next_symbol() {
        let alloc = testing::heap().shared();
        let mut out = Scratch::new(alloc);
        let bytes = encode(b"000", alloc);
        assert_eq!(decode(bytes.as_slice(), &mut out, 2), Err(HuffmanError::OutputLimit));
        assert_eq!(out.as_slice(), b"00");
    }

    #[test]
    fn bad_padding_and_eos_are_refused() {
        let mut out = Scratch::new(testing::heap().shared());
        // '0' is 00000; padded with zeros instead of ones.
        assert_eq!(decode(&[0b0000_0000], &mut out, 8), Err(HuffmanError::PaddingNotOnes));
        // Eight bits of ones past a whole symbol: padding longer than 7 bits (no code is all
        // ones short of EOS, which is a prefix of none).
        assert_eq!(decode(&[0b0000_0111, 0xff], &mut out, 8), Err(HuffmanError::LongPadding));
        // EOS, 30 ones, then padding.
        assert_eq!(decode(&[0xff, 0xff, 0xff, 0xff], &mut out, 8), Err(HuffmanError::Eos));
    }
}
