//! Why a bzip2 stream was refused: where (the stream, the block, the bit of input) and what was
//! wrong (rule 19). Every refusal of the crate is one of these; none is a panic.

use core::fmt;

use blaze_own::AllocFailure;
use blaze_text::{Put, PutDisplay as _, Show, Shown, Writes as _};

/// Where a fault was found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct At {
    /// The stream's index among the concatenated streams of the input, from 0.
    pub stream: u32,
    /// The block's index in its stream, from 0: the block being read, or the one after the last
    /// for a fault in the stream's header or trailer.
    pub block: u32,
    /// Bits of the whole input read before the fault: the fault is in the field that starts
    /// there (for a Huffman code, the code; for a CRC, the CRC's field).
    pub bit: u64,
}

/// What was wrong.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// A stream that does not start with `BZh`: the three bytes found.
    Magic { got: [u8; 3] },
    /// A stream whose level byte is not `1` to `9`.
    Level { byte: u8 },
    /// A stream whose level (its block size in units of 100,000 bytes) is past the most the
    /// caller allows ([`crate::Limits::most_level`]): it can need up to `level * 400 KB`.
    LevelOver { level: u8, most: u8 },
    /// A 48-bit word that is neither a block's magic (0x314159265359) nor the stream's end
    /// (0x177245385090).
    BlockMagic { got: u64 },
    /// A block with its randomised bit set: written only by bzip2 0.9.0 and earlier (before
    /// 1999), and refused here rather than supported.
    Randomised,
    /// A block whose symbol map uses no byte at all.
    NoSymbols,
    /// A block that says it has a number of Huffman tables other than 2 to 6.
    Tables { tables: u8 },
    /// A block that says it has no selectors.
    NoSelectors,
    /// A selector whose move-to-front index is not below the number of tables.
    Selector { selector: u16, tables: u8 },
    /// A code length that leaves 1 to 20 while being read: the table and symbol it is of, and the
    /// length reached (0 or 21, or a starting length of 0 or 21 to 31).
    CodeLength { table: u8, symbol: u16, length: u8 },
    /// A table, picked by a selector, whose lengths give more codes than the code space holds
    /// (no encoder writes one; its decoding would be ambiguous).
    Oversubscribed { table: u8 },
    /// Bits that are no code of the table in use (an incomplete table's unused codes).
    BadCode { table: u8 },
    /// A block whose symbols run past its selectors: group `group` (of 50 symbols) has none.
    SelectorsShort { group: u32, selectors: u16 },
    /// A block that decodes to more bytes than its stream's level allows (`level * 100,000`),
    /// by a byte or by a run (RUNA/RUNB) of `run` bytes.
    BlockOver { most: u32, run: u32 },
    /// A block whose original pointer is not below its length.
    OrigPtr { orig_ptr: u32, len: u32 },
    /// A block whose run-length code ends with four equal bytes and no count byte after them.
    RunWithoutCount,
    /// A block whose CRC is not that of its bytes.
    BlockCrc { stored: u32, computed: u32 },
    /// A stream whose combined CRC is not that of its blocks.
    StreamCrc { stored: u32, computed: u32 },
    /// Output past the most the caller allows ([`crate::Limits::most_out`]): a decompression
    /// bomb, or simply too large.
    OutputOver { most: u64 },
    /// The input ended inside a stream (or held no stream at all).
    Truncated,
    /// A buffer could not be had: the block array of up to `level * 400 KB`, the selectors, the tables.
    Alloc(AllocFailure),
    /// The inverse transform reached a position outside the block. Unreachable for any input
    /// (each link is made from a count the block's bytes add up to); kept so the walk has no
    /// unchecked index.
    Link { pos: u32, len: u32 },
}

/// A refused stream.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bzip2Error {
    pub at: At,
    pub why: Why,
}

impl Show for Why {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Why::Magic { got } => {
                out.str("the stream starts with ").hex_bytes(&got).str(", not BZh (42 5a 68)");
            }
            Why::Level { byte } => _ = out.str("the level byte is 0x").hex_fixed(byte, 2).str(", not 1 to 9"),
            Why::LevelOver { level, most } => {
                out.str("the stream's level is ").int(level).str(" (").int(u32::from(level) * 400).str(" KB maximum block storage), past the most allowed, ").int(most);
            }
            Why::BlockMagic { got } => {
                out.str("0x").hex_fixed(got, 12).str(" is neither a block's magic (0x314159265359) nor the stream's end (0x177245385090)");
            }
            Why::Randomised => _ = out.str("the block is randomised, which only bzip2 0.9.0 and earlier wrote; refused"),
            Why::NoSymbols => _ = out.str("the block's symbol map uses no byte"),
            Why::Tables { tables } => _ = out.str("the block says it has ").int(tables).str(" Huffman tables, not 2 to 6"),
            Why::NoSelectors => _ = out.str("the block says it has no selectors"),
            Why::Selector { selector, tables } => {
                out.str("selector ").int(selector).str(" names a table at or past the block's ").int(tables);
            }
            Why::CodeLength { table, symbol, length } => {
                out.str("table ").int(table).str("'s code length for symbol ").int(symbol).str(" reaches ").int(length).str(", not 1 to 20");
            }
            Why::Oversubscribed { table } => _ = out.str("table ").int(table).str("'s lengths give more codes than fit"),
            Why::BadCode { table } => _ = out.str("bits that are no code of table ").int(table),
            Why::SelectorsShort { group, selectors } => {
                out.str("symbol group ").int(group).str(" has no selector (the block has ").int(selectors).str(")");
            }
            Why::BlockOver { most, run } => {
                out.str("the block decodes past its ").int(most).str(" bytes");
                if run > 1 {
                    out.str(" (a run of ").int(run).str(")");
                }
            }
            Why::OrigPtr { orig_ptr, len } => {
                out.str("the block's original pointer ").int(orig_ptr).str(" is not below its length ").int(len);
            }
            Why::RunWithoutCount => _ = out.str("the block ends with four equal bytes and no count after them"),
            Why::BlockCrc { stored, computed } => {
                out.str("the block's CRC is 0x").hex_fixed(stored, 8).str(", its bytes' 0x").hex_fixed(computed, 8);
            }
            Why::StreamCrc { stored, computed } => {
                out.str("the stream's CRC is 0x").hex_fixed(stored, 8).str(", its blocks' 0x").hex_fixed(computed, 8);
            }
            Why::OutputOver { most } => _ = out.str("output past the most allowed, ").int(most).str(" bytes"),
            Why::Truncated => _ = out.str("the input ended inside the stream"),
            Why::Alloc(failure) => _ = out.put_display(&failure),
            Why::Link { pos, len } => {
                out.str("the inverse transform reached position ").int(pos).str(" of a block of ").int(len);
            }
        }
    }
}

impl Show for Bzip2Error {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bzip2 stream ")
            .int(self.at.stream)
            .str(", block ")
            .int(self.at.block)
            .str(", at bit ")
            .int(self.at.bit)
            .str(": ")
            .show(&self.why);
    }
}

/// The bridge `core::error::Error` needs: the text is `Show`'s.
impl fmt::Display for Bzip2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for Bzip2Error {}
