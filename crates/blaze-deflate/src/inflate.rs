//! Streaming inflate (RFC 1951): a sans-IO state machine fed the input in any pieces, every block
//! type (stored, fixed and dynamic Huffman).
//!
//! **Where the output goes** is the one seam ([`Out`], rule 78), with two strategies:
//!
//! - [`Inflate`] appends to the caller's growing vector, keeping the last 32 KiB in a window of
//!   its own (the caller may drain its vector between feeds);
//! - [`InflateInto`] writes into one slice the caller sized in advance (PNG's rows, an object of
//!   known size), which is both the output and the window: nothing is allocated and nothing
//!   copied twice, and a stream that would write past the slice is [`Why::OutputOver`].
//!
//! **Bounds.** A hostile stream is bounded before a byte past its bound is written: the output
//! may not pass [`Limits::most_out`], nor the input used so far times [`Limits::most_ratio`] (plus
//! [`RATIO_SLACK`] for a stream's first symbols). Either is a typed refusal ([`Why::OutputOver`],
//! [`Why::RatioOver`]), never a partial answer said whole. [`MAX_RATIO`] is DEFLATE's own
//! largest ratio: a `most_ratio` at or above it refuses no valid stream for its ratio.
//!
//! **Memory.** The decode tables (about 15 KiB) live in the inflater; [`Inflate`] keeps them and
//! its 32 KiB window in one block of the caller's allocator each, [`InflateInto`] inline (box it
//! if the stack is short). Nothing grows with the input.
//!
//! **Decoding.** A code is looked up in a 10-bit table, and one longer than 10 bits (rare in
//! practice) is read bit by bit against the code's counts (the canonical walk of Mark Adler's
//! `puff`). A literal/length symbol, its extra bits, its distance and their extra bits are taken
//! as one step or not at all, so a piece's end inside a symbol leaves the state as it was; the bit
//! buffer holds 57 bits or more whenever input remains, and one step needs at most 48.
//!
//! **The fast loop** ([`InflateInto`] only) is the shape the fast decoders share: a 64-bit bit
//! buffer refilled by one unaligned 8-byte load; an 11-bit literal/length table and an 8-bit
//! distance table with subtables behind them ([`crate::fast`]), each entry packed with the
//! symbol's byte or base, extra bits and code length; two literals per refill. The loop
//! runs only while 8 bytes of input and a full match of
//! output remain and every limit is a match away; matches copied 16 bytes at a time, distance 1
//! as a fill and shorter distances doubled first. The careful decoder takes the tails, block
//! headers and every error, and is the twin the tests hold it equal to (equal bytes, equal
//! answers at every feed).
//!
//! Cost (`examples/cost.rs`, 8 MiB of the workspace's Rust, an Apple M-series core, 2026-11-15):
//! into a slice 1027 MB/s, the careful decoder 504, miniz_oxide 569. Floor: taken as twice
//! miniz_oxide (the best decoders' advantage on such input), about 1140 MB/s: the fast loop
//! is at 0.90 of it. Into a vector the ring's flush still holds it to 461 MB/s.
//!
//! **Where a stream ends.** The bit buffer reads up to eight bytes ahead. When the final block
//! ends, the whole bytes it read past it are kept in [`Inflate::tail`]: they are the next thing's
//! (a zlib or gzip trailer, the next object of a git pack), and the framings feed them on.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{
    Erased, Vec, cap, replace_linear,
    planted::{NoPlant, Planted},
};

use crate::{
    byte_count,
    error::{Error, Format, Tree, Why},
    fast::{self, DIST_BITS, LIT_BITS, LITERAL, SUB, VALUE},
    plant::DeflatePlant,
    tables::{
        DIST_BASE, DIST_EXTRA, FIXED_DIST_LENS, FIXED_LIT_LENS, LEN_BASE, LEN_EXTRA, MAX_MATCH,
        PRECODE_ORDER, WINDOW, reverse,
    },
};

const WMASK: usize = WINDOW - 1;
const WINDOW_BYTES: u64 = 1 << WINDOW.trailing_zeros();

/// The bits of the first-level decode table.
const FAST_BITS: u32 = 10;
const FAST_SIZE: usize = 1 << FAST_BITS;

/// Output a stream may have before its ratio is held to [`Limits::most_ratio`]: its first
/// symbols say more than any steady ratio does.
pub const RATIO_SLACK: u64 = 1 << 12;

/// DEFLATE's largest expansion: output bytes per input byte, in the limit of a long stream.
///
/// The most output per bit is a match of the longest length, 258 (literal/length symbol 285, no
/// extra bits), at a distance whose code has no extra bits (codes 0 to 3), each code one bit
/// long: a dynamic block may give the literal/length code just two symbols (285 and the
/// end-of-block, 256), one bit each, and RFC 1951 lets a distance code hold a single one-bit
/// code. So every 2 bits make 258 bytes: 258 * 8 / 2 = 1032 bytes per input byte. Headers,
/// the first literal a match copies and the end only lower it. A caller sizing a bomb limit
/// sets [`Limits::most_ratio`] at or above this to refuse nothing valid, below it to refuse the
/// most repetitive streams too.
pub const MAX_RATIO: u64 = 1032;

/// How much a stream may say: every field is the caller's choice, so there is no default.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most bytes of output.
    pub most_out: u64,
    /// The most output per byte of DEFLATE input used, excluding whole bytes of read-ahead.
    pub most_ratio: u64,
    /// The most bytes of a gzip header (its extra field, name and comment); unused by deflate
    /// and zlib, whose headers are two bytes.
    pub most_header: u32,
}

/// What one feed did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fed {
    /// Bytes of this call's input taken (into the output or the bit buffer).
    pub consumed: usize,
    /// Whether the stream has ended.
    pub done: bool,
}

/// A canonical Huffman decoder: counts per length, symbols sorted by code, and the first-level
/// table (`symbol | length << 16`, 0 for a code longer than [`FAST_BITS`] or for no code).
struct Huffman {
    max_len: u32,
    counts: [u16; 16],
    symbols: [u16; 288],
    fast: [u32; FAST_SIZE],
}

/// What a decoder found in the bits at hand.
enum Decoded {
    /// A symbol and the bits its code took.
    Symbol(u16, u32),
    /// The bits at hand end inside a code.
    More,
    /// The bits are no code.
    Bad,
}

/// DEFLATE fields and table indices occupy at most 16 low bits.
#[inline(always)]
fn field(bits: u64, width: u32) -> u16 {
    let [lo, hi, ..] = (bits & ((1u64 << width) - 1)).to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

impl Huffman {
    const EMPTY: Huffman = Huffman { max_len: 0, counts: [0; 16], symbols: [0; 288], fast: [0; FAST_SIZE] };

    /// The code of `lens` (one length per symbol, 0 for none). An oversubscribed code is refused,
    /// and an incomplete one too but for zlib's exceptions: one code of length 1 for literals or
    /// distances, and no code at all for distances (a block of literals only).
    fn build(&mut self, lens: &[u8], tree: Tree) -> Result<(), Why> {
        if lens.len() > self.symbols.len() {
            return Err(Why::Oversubscribed(tree));
        }
        self.counts = [0; 16];
        self.max_len = 0;
        for &len in lens {
            let count = self.counts.get_mut(usize::from(len)).ok_or(Why::BadCode(tree))?;
            *count += 1;
            self.max_len = self.max_len.max(u32::from(len));
        }
        *self.counts.first_mut().ok_or(Why::BadCode(tree))? = 0;
        let mut left: i32 = 1;
        for &count in self.counts.iter().skip(1) {
            left = (left << 1) - i32::from(count);
            if left < 0 {
                return Err(Why::Oversubscribed(tree));
            }
        }
        let used: u32 = self.counts.iter().map(|&c| u32::from(c)).sum();
        if left > 0 {
            let one_short = tree != Tree::Precode && used == 1 && self.max_len == 1;
            let none = tree == Tree::Distances && used == 0;
            if !(one_short || none) {
                return Err(Why::Incomplete(tree));
            }
        }
        let mut offsets = [0u16; 16];
        let mut total = 0;
        for (offset, &count) in offsets.iter_mut().zip(&self.counts) {
            *offset = total;
            total += count;
        }
        for (symbol, &len) in lens.iter().enumerate() {
            if len != 0 {
                let slot = offsets.get_mut(usize::from(len)).ok_or(Why::BadCode(tree))?;
                let Ok(symbol) = u16::try_from(symbol) else {
                    return Err(Why::BadCode(tree));
                };
                *self.symbols.get_mut(usize::from(*slot)).ok_or(Why::Oversubscribed(tree))? = symbol;
                *slot += 1;
            }
        }
        self.fast = [0; FAST_SIZE];
        let mut symbols = self.symbols.iter();
        let mut code = 0;
        for (len, &count) in (1..=FAST_BITS).zip(self.counts.iter().skip(1)) {
            for _ in 0..count {
                let symbol = *symbols.next().ok_or(Why::BadCode(tree))?;
                let entry = u32::from(symbol) | (len << 16);
                let Ok(mut slot) = usize::try_from(reverse(code, len)) else {
                    return Err(Why::BadCode(tree));
                };
                while let Some(cell) = self.fast.get_mut(slot) {
                    *cell = entry;
                    slot += 1 << len;
                }
                code += 1;
            }
            code <<= 1;
        }
        Ok(())
    }

    /// The symbol at the bottom of `bits`, of which `have` are real (the rest are zero).
    fn decode(&self, bits: u64, have: u32) -> Decoded {
        let Some(&entry) = self.fast.get(usize::from(field(bits, FAST_BITS))) else {
            return Decoded::Bad;
        };
        let len = entry >> 16;
        if len != 0 {
            return match len <= have {
                true => Decoded::Symbol(field(u64::from(entry), 16), len),
                false => Decoded::More,
            };
        }
        let (mut code, mut first, mut index) = (0usize, 0usize, 0usize);
        // Empty and one-bit trees have holes. Once known invalid, a prefix
        // cannot be repaired by fetching more bytes from the next frame.
        for (len, &count) in (1..=self.max_len).zip(self.counts.iter().skip(1)) {
            if len > have {
                return Decoded::More;
            }
            code |= usize::from(field(bits >> (len - 1), 1));
            let count = usize::from(count);
            if code < first + count {
                return match self.symbols.get(index + code - first) {
                    Some(&symbol) => Decoded::Symbol(symbol, len),
                    None => Decoded::Bad,
                };
            }
            index += count;
            first = (first + count) << 1;
            code <<= 1;
        }
        Decoded::Bad
    }
}

/// The tables of a block.
struct Tables {
    lit: Huffman,
    dist: Huffman,
    pre: Huffman,
    /// The lengths read so far: the precode's 19, then the two codes' together.
    pre_lens: [u8; 19],
    lens: [u8; 286 + 32],
    /// Whether `lit` and `dist` hold the fixed code now (so a fixed block builds nothing).
    fixed: bool,
    /// The fast loop's tables of the same codes (see [`crate::fast`]), built when it runs.
    lit_fast: [u32; fast::LIT_ENOUGH],
    dist_fast: [u32; fast::DIST_ENOUGH],
}

impl Tables {
    const EMPTY: Tables = Tables {
        lit: Huffman::EMPTY,
        dist: Huffman::EMPTY,
        pre: Huffman::EMPTY,
        pre_lens: [0; 19],
        lens: [0; 286 + 32],
        fixed: false,
        lit_fast: [0; fast::LIT_ENOUGH],
        dist_fast: [0; fast::DIST_ENOUGH],
    };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    Header,
    StoredHeader,
    Stored { left: u16 },
    TableHeader,
    Precode { have: u16 },
    Lengths { have: u16 },
    Codes,
    Done,
    Failed(Why),
}

/// Where decoded bytes go, and where a match's earlier bytes are read from: the seam between
/// the two strategies. `at` is always the stream's output so far.
pub(crate) trait Out {
    /// Bytes that may be written from `at` before [`Out::make_room`] must run again; 0 means
    /// none can be, ever: the output is full.
    fn free(&self, at: u64) -> usize;
    /// Makes room for at least one match, if the strategy can.
    fn make_room(&mut self, at: u64) -> Result<(), Why>;
    fn put_byte(&mut self, at: u64, byte: u8) -> Result<(), Why>;
    fn put_bytes(&mut self, at: u64, bytes: &[u8]) -> Result<(), Why>;
    /// `length` bytes copied from `distance` back (`distance <= at`, checked by the caller).
    fn put_match(&mut self, at: u64, distance: usize, length: usize) -> Result<(), Why>;
    /// The whole output as one slice, if the strategy keeps it so: where the fast loop runs.
    fn flat(&mut self) -> Option<&mut [u8]>;
}

/// [`Inflate`]'s strategy: a 32 KiB ring, flushed to the caller's vector.
struct Ring<'a, B: Allocator> {
    window: &'a mut [u8],
    flushed: &'a mut u64,
    out: &'a mut Vec<u8, B>,
}

fn window_offset(at: u64) -> usize {
    usize::from(field(at, WINDOW.trailing_zeros()))
}

impl<B: Allocator> Ring<'_, B> {
    /// The window's bytes not yet in `out`, appended.
    fn flush(&mut self, at: u64) -> Result<(), Why> {
        let full = Why::OutputOver { most: self.flushed.saturating_add(WINDOW_BYTES) };
        let pending = at.checked_sub(*self.flushed).ok_or(full)?;
        if pending == 0 {
            return Ok(());
        }
        if pending > WINDOW_BYTES {
            return Err(full);
        }
        let Ok(pending) = usize::try_from(pending) else {
            return Err(full);
        };
        let start = window_offset(*self.flushed);
        let first = pending.min(WINDOW - start);
        let head = self.window.get(start..start + first).ok_or(full)?;
        let tail = self.window.get(..pending - first).ok_or(full)?;
        self.out.try_reserve(pending).map_err(Why::Alloc)?;
        self.out.try_extend_from_slice(head).map_err(Why::Alloc)?;
        self.out.try_extend_from_slice(tail).map_err(Why::Alloc)?;
        *self.flushed = at;
        Ok(())
    }
}

impl<B: Allocator> Out for Ring<'_, B> {
    fn free(&self, at: u64) -> usize {
        match usize::try_from(at.saturating_sub(*self.flushed)) {
            Ok(pending) => WINDOW.saturating_sub(pending),
            Err(_) => 0,
        }
    }

    fn make_room(&mut self, at: u64) -> Result<(), Why> {
        if self.free(at) < MAX_MATCH {
            self.flush(at)?;
        }
        Ok(())
    }

    fn put_byte(&mut self, at: u64, byte: u8) -> Result<(), Why> {
        *self.window.get_mut(window_offset(at)).ok_or(Why::OutputOver { most: at })? = byte;
        Ok(())
    }

    fn put_bytes(&mut self, at: u64, bytes: &[u8]) -> Result<(), Why> {
        let dst = window_offset(at);
        let first = bytes.len().min(WINDOW - dst);
        let (head, tail) = bytes.split_at(first);
        let full = Why::OutputOver { most: at };
        self.window.get_mut(dst..dst + first).ok_or(full)?.copy_from_slice(head);
        self.window.get_mut(..tail.len()).ok_or(full)?.copy_from_slice(tail);
        Ok(())
    }

    fn put_match(&mut self, at: u64, distance: usize, length: usize) -> Result<(), Why> {
        let dst = window_offset(at);
        let src = dst.wrapping_sub(distance) & WMASK;
        let full = Why::OutputOver { most: at };
        if distance >= length && src + length <= self.window.len() && dst + length <= self.window.len() {
            self.window.copy_within(src..src + length, dst);
        } else {
            for i in 0..length {
                let byte = *self.window.get((src + i) & WMASK).ok_or(full)?;
                *self.window.get_mut((dst + i) & WMASK).ok_or(full)? = byte;
            }
        }
        Ok(())
    }

    fn flat(&mut self) -> Option<&mut [u8]> {
        None
    }
}

/// [`InflateInto`]'s strategy: the caller's slice, output and window at once.
struct Flat<'a> {
    out: &'a mut [u8],
}

impl Flat<'_> {
    fn full(&self) -> Why {
        Why::OutputOver { most: byte_count(self.out.len()) }
    }
}

impl Out for Flat<'_> {
    fn free(&self, at: u64) -> usize {
        match usize::try_from(at) {
            Ok(at) => self.out.len().saturating_sub(at),
            Err(_) => 0,
        }
    }

    fn make_room(&mut self, _at: u64) -> Result<(), Why> {
        Ok(())
    }

    fn put_byte(&mut self, at: u64, byte: u8) -> Result<(), Why> {
        let full = self.full();
        let Ok(at) = usize::try_from(at) else {
            return Err(full);
        };
        *self.out.get_mut(at).ok_or(full)? = byte;
        Ok(())
    }

    fn put_bytes(&mut self, at: u64, bytes: &[u8]) -> Result<(), Why> {
        let full = self.full();
        let Ok(at) = usize::try_from(at) else {
            return Err(full);
        };
        self.out.get_mut(at..).and_then(|dst| dst.get_mut(..bytes.len())).ok_or(full)?.copy_from_slice(bytes);
        Ok(())
    }

    fn put_match(&mut self, at: u64, distance: usize, length: usize) -> Result<(), Why> {
        let Ok(dst) = usize::try_from(at) else {
            return Err(self.full());
        };
        if dst > self.out.len() || length > self.out.len() - dst {
            return Err(self.full());
        }
        let src = dst - distance;
        if distance >= length {
            self.out.copy_within(src..src + length, dst);
        } else {
            // An overlapping copy repeats the last `distance` bytes: copy them a period at a
            // time, each copy twice as long as the last.
            let mut done = 0;
            while done < length {
                let n = (length - done).min(distance + done);
                self.out.copy_within(src..src + n, dst + done);
                done += n;
            }
        }
        Ok(())
    }

    fn flat(&mut self) -> Option<&mut [u8]> {
        Some(self.out)
    }
}

/// Which decoding loop runs where the output is one slice: a strategy chosen once, at the
/// constructor (C2: a choice is an enum, never a bool).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Path {
    /// The fast loop, then the careful decoder for what it leaves.
    Fast,
    /// The careful decoder alone: the fast loop's twin in the tests.
    Careful,
}

/// The decoder's state, whatever the output: see the module. `P` is the plant seam.
struct Core<P> {
    tables: Tables,
    /// Bytes written: the output's length so far.
    written: u64,
    bits: u64,
    nbits: u32,
    state: State,
    last_block: bool,
    hlit: u16,
    hdist: u16,
    hclen: u16,
    /// Bytes of input taken.
    taken: u64,
    window: usize,
    limits: Limits,
    /// Whole bytes the bit buffer read past the final block.
    tail: [u8; 8],
    tail_len: usize,
    /// Whether the fast loop runs where the output is one slice.
    path: Path,
    /// The plant seam: [`NoPlant`] where it ships.
    plant: P,
}

impl<P: Planted<DeflatePlant>> Core<P> {
    const fn new(limits: Limits, path: Path, plant: P) -> Core<P> {
        Core {
            path,
            plant,
            tables: Tables::EMPTY,
            written: 0,
            bits: 0,
            nbits: 0,
            state: State::Header,
            last_block: false,
            hlit: 0,
            hdist: 0,
            hclen: 0,
            taken: 0,
            window: WINDOW,
            limits,
            tail: [0; 8],
            tail_len: 0,
        }
    }

    fn finish(&self) -> Result<(), Error> {
        match self.state {
            State::Done => Ok(()),
            State::Failed(why) => Err(Error::new(Format::Deflate, self.taken, why)),
            State::Header | State::StoredHeader | State::Stored { .. } | State::TableHeader
            | State::Precode { .. } | State::Lengths { .. } | State::Codes => {
                Err(Error::new(Format::Deflate, self.taken, Why::Truncated))
            }
        }
    }

    fn fail(&mut self, why: Why) -> Error {
        self.state = State::Failed(why);
        Error::new(Format::Deflate, self.taken, why)
    }

    fn tail(&self) -> &[u8] {
        // end_block counts only bytes present in this array.
        self.tail.split_at(self.tail_len).0
    }

    fn refill(&mut self, input: &[u8], at: &mut usize) {
        while self.nbits <= 56 {
            let Some(&byte) = input.get(*at) else { break };
            self.bits |= u64::from(byte) << self.nbits;
            self.nbits += 8;
            *at += 1;
            self.taken = self.taken.saturating_add(1);
        }
    }

    fn skip(&mut self, n: u32) {
        self.bits >>= n;
        self.nbits -= n;
    }

    fn take(&mut self, n: u32) -> u16 {
        let value = field(self.bits, n);
        self.skip(n);
        value
    }

    fn end_block(&mut self) -> Result<(), Why> {
        if !self.last_block {
            self.state = State::Header;
            return Ok(());
        }
        self.state = State::Done;
        let partial = self.nbits % 8;
        self.skip(partial);
        self.tail = self.bits.to_le_bytes();
        let Ok(whole) = usize::try_from(self.nbits / 8) else {
            return Err(Why::Truncated);
        };
        self.tail_len = self.tail.get(..whole).ok_or(Why::Truncated)?.len();
        self.bits = 0;
        self.nbits = 0;
        Ok(())
    }

    /// Whether `more` bytes fit after consuming their symbol. Whole bytes still
    /// buffered can belong to a trailer or another stream.
    fn room(&self, more: u64) -> Result<(), Why> {
        let output = self.written.checked_add(more).ok_or(Why::OutputOver { most: self.limits.most_out })?;
        if output > self.limits.most_out {
            return Err(Why::OutputOver { most: self.limits.most_out });
        }
        let input = self.taken - u64::from(self.nbits / 8);
        let most = input.saturating_mul(self.limits.most_ratio).saturating_add(RATIO_SLACK);
        if output > most && !self.plant.has(DeflatePlant::RatioUnchecked) {
            return Err(Why::RatioOver { input, output, most_ratio: self.limits.most_ratio });
        }
        Ok(())
    }

    fn run<O: Out>(&mut self, input: &[u8], at: &mut usize, out: &mut O) -> Result<(), Why> {
        loop {
            match self.state {
                State::Done => return Ok(()),
                State::Failed(why) => return Err(why),
                State::Header => {
                    self.refill(input, at);
                    if self.nbits < 3 {
                        return Ok(());
                    }
                    let header = self.take(3);
                    self.last_block = header & 1 != 0;
                    self.state = match header >> 1 {
                        0 => State::StoredHeader,
                        1 => {
                            let t = &mut self.tables;
                            if !t.fixed {
                                t.lit.build(&FIXED_LIT_LENS, Tree::Literals)?;
                                t.dist.build(&FIXED_DIST_LENS, Tree::Distances)?;
                                if self.path == Path::Fast {
                                    fast::build_lit(&FIXED_LIT_LENS, &mut t.lit_fast)?;
                                    fast::build_dist(&FIXED_DIST_LENS, &mut t.dist_fast)?;
                                }
                                t.fixed = true;
                            }
                            State::Codes
                        }
                        2 => State::TableHeader,
                        _ => return Err(Why::BlockType),
                    };
                }
                State::StoredHeader => {
                    let partial = self.nbits % 8;
                    self.skip(partial);
                    self.refill(input, at);
                    if self.nbits < 32 {
                        return Ok(());
                    }
                    let len = self.take(16);
                    let nlen = self.take(16);
                    if len != !nlen {
                        return Err(Why::StoredLength { len, nlen });
                    }
                    self.state = State::Stored { left: len };
                }
                State::Stored { left } => {
                    if left == 0 {
                        self.end_block()?;
                        continue;
                    }
                    out.make_room(self.written)?;
                    if self.nbits >= 8 {
                        // The bytes the bit buffer read ahead come first, one by one.
                        let Ok(byte) = u8::try_from(self.take(8)) else {
                            return Err(Why::Truncated);
                        };
                        self.room(1)?;
                        out.put_byte(self.written, byte)?;
                        self.written += 1;
                        self.state = State::Stored { left: left - 1 };
                        continue;
                    }
                    let free = out.free(self.written);
                    if free == 0 {
                        // Room is made above whenever it can be: this output is full.
                        self.room(1)?;
                        return Err(Why::OutputOver { most: self.written });
                    }
                    let n = usize::from(left).min(input.len() - *at).min(free);
                    if n == 0 {
                        return Ok(());
                    }
                    let Ok(count) = u16::try_from(n) else {
                        return Err(Why::Truncated);
                    };
                    self.taken = self.taken.saturating_add(u64::from(count));
                    self.room(u64::from(count))?;
                    out.put_bytes(self.written, input.get(*at..*at + n).ok_or(Why::Truncated)?)?;
                    self.written += u64::from(count);
                    *at += n;
                    self.state = State::Stored { left: left - count };
                }
                State::TableHeader => {
                    self.refill(input, at);
                    if self.nbits < 14 {
                        return Ok(());
                    }
                    self.hlit = self.take(5) + 257;
                    self.hdist = self.take(5) + 1;
                    self.hclen = self.take(4) + 4;
                    // HDIST spans 1..=32. Symbols 30 and 31 are illegal only if used.
                    if self.hlit > 286 {
                        return Err(Why::TooManyCodes { literals: self.hlit, distances: self.hdist });
                    }
                    self.tables.pre_lens = [0; 19];
                    self.state = State::Precode { have: 0 };
                }
                State::Precode { mut have } => {
                    while have < self.hclen {
                        self.refill(input, at);
                        if self.nbits < 3 {
                            self.state = State::Precode { have };
                            return Ok(());
                        }
                        let bad = Why::BadCode(Tree::Precode);
                        let index = *PRECODE_ORDER.get(usize::from(have)).ok_or(bad)?;
                        let Ok(value) = u8::try_from(self.take(3)) else {
                            return Err(bad);
                        };
                        *self.tables.pre_lens.get_mut(index).ok_or(bad)? = value;
                        have += 1;
                    }
                    let t = &mut self.tables;
                    t.pre.build(&t.pre_lens, Tree::Precode)?;
                    self.state = State::Lengths { have: 0 };
                }
                State::Lengths { mut have } => {
                    let total = self.hlit + self.hdist;
                    while have < total {
                        self.refill(input, at);
                        let (symbol, len) = match self.tables.pre.decode(self.bits, self.nbits) {
                            Decoded::Symbol(symbol, len) => (symbol, len),
                            Decoded::More => {
                                self.state = State::Lengths { have };
                                return Ok(());
                            }
                            Decoded::Bad => return Err(Why::BadCode(Tree::Precode)),
                        };
                        if symbol < 16 {
                            self.skip(len);
                            let Ok(length) = u8::try_from(symbol) else {
                                return Err(Why::BadCode(Tree::Precode));
                            };
                            *self.tables.lens.get_mut(usize::from(have)).ok_or(Why::RepeatPastEnd)? = length;
                            have += 1;
                            continue;
                        }
                        let (extra, least) = match symbol {
                            16 => (2, 3),
                            17 => (3, 3),
                            _ => (7, 11),
                        };
                        if self.nbits < len + extra {
                            self.state = State::Lengths { have };
                            return Ok(());
                        }
                        if symbol == 16 && have == 0 {
                            return Err(Why::RepeatFirst);
                        }
                        self.skip(len);
                        let count = least + self.take(extra);
                        if have + count > total {
                            return Err(Why::RepeatPastEnd);
                        }
                        let value = match symbol {
                            16 => *self.tables.lens.get(usize::from(have) - 1).ok_or(Why::RepeatFirst)?,
                            _ => 0,
                        };
                        let from = usize::from(have);
                        self.tables.lens.get_mut(from..from + usize::from(count)).ok_or(Why::RepeatPastEnd)?.fill(value);
                        have += count;
                    }
                    let t = &mut self.tables;
                    if *t.lens.get(256).ok_or(Why::NoEndOfBlock)? == 0 {
                        return Err(Why::NoEndOfBlock);
                    }
                    let lens = t.lens.get(..usize::from(total)).ok_or(Why::RepeatPastEnd)?;
                    let hlit = usize::from(self.hlit);
                    if hlit > lens.len() {
                        return Err(Why::RepeatPastEnd);
                    }
                    let (lit, dist) = lens.split_at(hlit);
                    t.lit.build(lit, Tree::Literals)?;
                    t.dist.build(dist, Tree::Distances)?;
                    if self.path == Path::Fast {
                        fast::build_lit(lit, &mut t.lit_fast)?;
                        fast::build_dist(dist, &mut t.dist_fast)?;
                    }
                    t.fixed = false;
                    self.state = State::Codes;
                }
                State::Codes => {
                    if !self.codes(input, at, out)? {
                        return Ok(());
                    }
                }
            }
        }
    }

    /// The symbols of a Huffman block, to its end (`true`) or the input's (`false`).
    fn codes<O: Out>(&mut self, input: &[u8], at: &mut usize, out: &mut O) -> Result<bool, Why> {
        loop {
            if self.path == Path::Fast {
                if let Some(flat) = out.flat() {
                    self.fast_codes(input, at, flat)?;
                }
            }
            self.refill(input, at);
            out.make_room(self.written)?;
            let (symbol, len) = match self.tables.lit.decode(self.bits, self.nbits) {
                Decoded::Symbol(symbol, len) => (symbol, len),
                Decoded::More => return Ok(false),
                Decoded::Bad => return Err(Why::BadCode(Tree::Literals)),
            };
            if symbol < 256 {
                self.skip(len);
                self.room(1)?;
                let Ok(byte) = u8::try_from(symbol) else {
                    return Err(Why::BadCode(Tree::Literals));
                };
                out.put_byte(self.written, byte)?;
                self.written += 1;
                continue;
            }
            if symbol == 256 {
                self.skip(len);
                self.end_block()?;
                return Ok(true);
            }
            if symbol > 285 {
                return Err(Why::BadSymbol { tree: Tree::Literals, symbol });
            }
            let code = usize::from(symbol - 257);
            let bad = Why::BadSymbol { tree: Tree::Literals, symbol };
            let len_extra = u32::from(*LEN_EXTRA.get(code).ok_or(bad)?);
            let head = len + len_extra;
            if self.nbits < head {
                return Ok(false);
            }
            let length = *LEN_BASE.get(code).ok_or(bad)? + field(self.bits >> len, len_extra);
            let rest = self.bits >> head;
            let have = self.nbits - head;
            let (dsym, dlen) = match self.tables.dist.decode(rest, have) {
                Decoded::Symbol(symbol, len) => (symbol, len),
                Decoded::More => return Ok(false),
                Decoded::Bad => return Err(Why::BadCode(Tree::Distances)),
            };
            if dsym >= 30 {
                return Err(Why::BadSymbol { tree: Tree::Distances, symbol: dsym });
            }
            let bad = Why::BadSymbol { tree: Tree::Distances, symbol: dsym };
            let dist_extra = u32::from(*DIST_EXTRA.get(usize::from(dsym)).ok_or(bad)?);
            if have < dlen + dist_extra {
                return Ok(false);
            }
            let distance = *DIST_BASE.get(usize::from(dsym)).ok_or(bad)? + field(rest >> dlen, dist_extra);
            let available = self.written.min(byte_count(self.window));
            if distance == 0 || u64::from(distance) > available {
                return Err(Why::TooFar { distance: u32::from(distance), have: available });
            }
            self.skip(head + dlen + dist_extra);
            self.room(u64::from(length))?;
            out.put_match(self.written, usize::from(distance), usize::from(length))?;
            self.written += u64::from(length);
        }
    }

    /// The fast loop: symbols decoded into the flat output while the limits allow a whole
    /// match (see [`InflateInto`]). It stops, with the state as the
    /// careful decoder would have it, before anything it does not do itself: a block's end, a
    /// code that is no code, a distance past the output, the last 8 bytes of input or the last
    /// [`MAX_MATCH`] of output, or a bound within one match. The careful decoder takes that
    /// symbol, with its errors, and the loop runs again after it.
    ///
    /// Its refill is the careful decoder's, done at once: the bytes that bring the buffer past
    /// 56 bits are loaded as one 8-byte word, so the two take equal input at every symbol and
    /// report equal errors at equal offsets. The bits above `nbits` hold the input's next
    /// bytes in their places (OR-ing them in again changes nothing); they are cleared on exit.
    #[inline(never)]
    fn fast_codes(&mut self, input: &[u8], at: &mut usize, out: &mut [u8]) -> Result<(), Why> {
        let full = Why::OutputOver { most: byte_count(out.len()) };
        let Ok(mut w) = usize::try_from(self.written) else {
            return Err(full);
        };
        let (lit, dist) = (&self.tables.lit_fast, &self.tables.dist_fast);
        let (mut bits, mut nbits, mut pos) = (self.bits, self.nbits, *at);
        // Bytes taken before this call's input, so `taken` is `base + pos` throughout.
        let base = self.taken - byte_count(pos);
        let (most_out, ratio) = (self.limits.most_out, self.limits.most_ratio);
        while out.len().saturating_sub(w) >= MAX_MATCH {
            let Some(&[a, b, c, d, e, f, g, h, ..]) = input.get(pos..) else {
                break;
            };
            let n = (64 - nbits) >> 3;
            if nbits < 64 {
                bits |= u64::from_le_bytes([a, b, c, d, e, f, g, h]) << nbits;
            }
            let Ok(bytes) = usize::try_from(n) else {
                return Err(Why::Truncated);
            };
            pos += bytes;
            nbits += 8 * n;
            // Only use credit already earned before this symbol. Near the
            // limit the careful path includes the symbol's own bytes.
            let used = base.saturating_add(byte_count(pos)) - u64::from(nbits / 8);
            let most = used.saturating_mul(ratio).saturating_add(RATIO_SLACK).min(most_out);
            if byte_count(w + MAX_MATCH) > most {
                break;
            }
            let e = lookup(lit, bits, LIT_BITS, Tree::Literals)?;
            let len = e & 15;
            if e & LITERAL != 0 {
                let Ok(byte) = u8::try_from(e >> 16) else {
                    return Err(Why::BadCode(Tree::Literals));
                };
                *out.get_mut(w).ok_or(full)? = byte;
                w += 1;
                bits >>= len;
                nbits -= len;
                // At least 41 bits remain, enough for any code: a second literal needs no refill
                // (the next refill brings the buffer to where the careful decoder's would be).
                let e = lookup(lit, bits, LIT_BITS, Tree::Literals)?;
                if e & LITERAL != 0 {
                    let Ok(byte) = u8::try_from(e >> 16) else {
                        return Err(Why::BadCode(Tree::Literals));
                    };
                    *out.get_mut(w).ok_or(full)? = byte;
                    w += 1;
                    let len = e & 15;
                    bits >>= len;
                    nbits -= len;
                }
                continue;
            }
            if e & VALUE == 0 {
                // A block's end or no code: the careful decoder's.
                break;
            }
            let extra = (e >> 8) & 15;
            let length = usize::from(packed_base(e)) + usize::from(field(bits >> len, extra));
            let used = len + extra;
            let rest = bits >> used;
            let d = lookup(dist, rest, DIST_BITS, Tree::Distances)?;
            if d & VALUE == 0 {
                break;
            }
            let (dlen, dextra) = (d & 15, (d >> 8) & 15);
            let distance = usize::from(packed_base(d))
                + usize::from(field(rest >> dlen, dextra))
                + usize::from(self.plant.has(DeflatePlant::FastDistanceOffByOne));
            if distance == 0 || distance > w || distance > self.window {
                break;
            }
            bits = rest >> (dlen + dextra);
            nbits -= used + dlen + dextra;
            copy_match(out, w, distance, length, full)?;
            w += length;
        }
        self.bits = match nbits {
            64 => bits,
            _ => bits & ((1 << nbits) - 1),
        };
        self.nbits = nbits;
        self.taken = base.saturating_add(byte_count(pos));
        self.written = byte_count(w);
        *at = pos;
        Ok(())
    }
}

#[inline(always)]
fn packed_base(entry: u32) -> u16 {
    let [_, _, lo, hi] = entry.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

#[inline(always)]
fn lookup(table: &[u32], bits: u64, width: u32, tree: Tree) -> Result<u32, Why> {
    let entry = *table.get(usize::from(field(bits, width))).ok_or(Why::BadCode(tree))?;
    if entry & SUB == 0 {
        return Ok(entry);
    }
    let index = field(bits >> width, (entry >> 8) & 15);
    table.get(usize::from(packed_base(entry)) + usize::from(index)).copied().ok_or(Why::BadCode(tree))
}

/// Exactly `length` bytes from `distance` back. A distance under 16 first doubles the
/// pattern until a whole period of 16 or more lies behind the write position.
#[inline(always)]
fn copy_match(out: &mut [u8], at: usize, distance: usize, length: usize, full: Why) -> Result<(), Why> {
    if length > out.len().saturating_sub(at) {
        return Err(full);
    }
    let src = at - distance;
    let mut done = 0;
    if distance == 1 {
        let byte = *out.get(src).ok_or(full)?;
        out.get_mut(at..at + length).ok_or(full)?.fill(byte);
        return Ok(());
    }
    while done < length && distance + done < 16 {
        let n = (length - done).min(distance + done);
        out.copy_within(src..src + n, at + done);
        done += n;
    }
    // Every full doubling preserves a multiple of distance. A partial
    // doubling finishes the match, so no subsequent copy uses its period.
    let period = distance + done;
    while done + 16 <= length {
        let from = at + done - period;
        out.copy_within(from..from + 16, at + done);
        done += 16;
    }
    if done < length {
        out.copy_within(at + done - period..at + length - period, at + done);
    }
    Ok(())
}

/// A streaming inflater appending to the caller's vector: see the module. `P` is the plant seam
/// (D165): shipped code names [`Inflate`], this with [`NoPlant`].
pub struct PlantedInflate<A: Allocator, P> {
    // A failed allocation is terminal and reported by both feed and finish.
    core: Result<cap::Box<Core<P>>, Error>,
    window: cap::Vec<u8>,
    storage: Erased<A>,
    /// Bytes of the window already appended to the caller's output.
    flushed: u64,
}

impl<A: Allocator, P> Drop for PlantedInflate<A, P> {
    #[blaze::consumes]
    fn drop(&mut self) {
        with alloc = self.storage.handle() {
            replace_linear(&mut self.window, cap::Vec::new()).free();
            let ended = Error::new(Format::Deflate, 0, Why::Truncated);
            if let Ok(core) = replace_linear(&mut self.core, Err(ended)) {
                core.free();
            }
        }
    }
}

/// The inflater as it ships: [`PlantedInflate`] with no plant.
pub type Inflate<A> = PlantedInflate<A, NoPlant>;

impl<A: Allocator> PlantedInflate<A, NoPlant> {
    /// An inflater held to `limits`, its window and tables in `alloc`.
    pub fn new_in(limits: Limits, alloc: A) -> Inflate<A> {
        PlantedInflate::new_planted(limits, alloc, NoPlant)
    }
}

impl<A: Allocator, P: Planted<DeflatePlant>> PlantedInflate<A, P> {
    /// [`Inflate::new_in`] with its plant seam: `plant` is a control's [`DeflatePlant`].
    pub fn new_planted(limits: Limits, alloc: A, plant: P) -> PlantedInflate<A, P> {
        let storage = Erased::new(alloc);
        let (core, window) = with alloc = storage.handle() {
            match cap::Box::try_new(Core::new(limits, Path::Careful, plant)) {
                Err(refused) => (Err(Error::new(Format::Deflate, 0, Why::Alloc(refused.why))), cap::Vec::new()),
                Ok(core) => match cap::Vec::try_from_elem(0u8, WINDOW) {
                    Ok(window) => (Ok(core), window),
                    Err(why) => {
                        core.free();
                        (Err(Error::new(Format::Deflate, 0, Why::Alloc(why))), cap::Vec::new())
                    }
                },
            }
        };
        PlantedInflate { core, window, storage, flushed: 0 }
    }

    pub(crate) fn set_window(&mut self, window: usize) {
        if let Ok(core) = &mut self.core {
            core.window = window;
        }
    }

    /// Takes what it can of `input`, appending the output it makes to `out`. Once the stream has
    /// ended nothing more is taken. On an error the stream is refused for good: `out` holds what
    /// was made before it, which the caller must not take as the stream's output.
    pub fn feed<B: Allocator>(&mut self, input: &[u8], out: &mut Vec<u8, B>) -> Result<Fed, Error> {
        let mut at = 0usize;
        let core = self.core.as_mut().map_err(|error| *error)?;
        let mut ring = Ring { window: &mut self.window, flushed: &mut self.flushed, out };
        if let State::Failed(why) = core.state {
            return Err(Error::new(Format::Deflate, core.taken, why));
        }
        let ran = core.run(input, &mut at, &mut ring);
        if let Err(why @ Why::Alloc(_)) = ran {
            return Err(core.fail(why));
        }
        // Publish the prefix even on malformed input, but never retry a failed flush.
        ring.flush(core.written).map_err(|why| core.fail(why))?;
        ran.map_err(|why| core.fail(why))?;
        Ok(Fed { consumed: at, done: core.state == State::Done })
    }

    /// Whether the final block has ended.
    pub fn is_done(&self) -> bool {
        matches!(&self.core, Ok(core) if core.state == State::Done)
    }

    /// The input ended: an error unless the stream did.
    pub fn finish(&self) -> Result<(), Error> {
        self.core.as_ref().map_err(|error| *error)?.finish()
    }

    /// The whole bytes read past the final block: the next thing's (see the module).
    pub fn tail(&self) -> &[u8] {
        match &self.core {
            Ok(core) => core.tail(),
            Err(_) => &[],
        }
    }

    /// Bytes of output so far.
    pub fn written(&self) -> u64 {
        self.flushed
    }

    /// Bytes of input taken so far, the bit buffer's included.
    pub fn taken(&self) -> u64 {
        match &self.core {
            Ok(core) => core.taken,
            Err(_) => 0,
        }
    }
}

/// A streaming inflater writing into one slice the caller sized: see the module. `P` is the
/// plant seam (D165): shipped code names [`InflateInto`], this with [`NoPlant`].
pub struct PlantedInflateInto<P> {
    core: Core<P>,
}

/// The slice inflater as it ships: [`PlantedInflateInto`] with no plant.
pub type InflateInto = PlantedInflateInto<NoPlant>;

impl PlantedInflateInto<NoPlant> {
    /// An inflater held to `limits` (and to the slice it is fed: the lesser bound wins).
    pub const fn new(limits: Limits) -> InflateInto {
        PlantedInflateInto { core: Core::new(limits, Path::Fast, NoPlant) }
    }

    /// The same decoder without its fast loop: the twin the tests hold it equal to.
    pub const fn careful(limits: Limits) -> InflateInto {
        PlantedInflateInto { core: Core::new(limits, Path::Careful, NoPlant) }
    }
}

impl<P: Planted<DeflatePlant>> PlantedInflateInto<P> {
    pub(crate) fn set_window(&mut self, window: usize) {
        self.core.window = window;
    }

    /// [`InflateInto::new`] (the fast loop on) with its plant seam: `plant` is a control's
    /// [`DeflatePlant`].
    pub const fn new_planted(limits: Limits, plant: P) -> PlantedInflateInto<P> {
        PlantedInflateInto { core: Core::new(limits, Path::Fast, plant) }
    }

    /// Takes what it can of `input`, writing the output into `out` after the
    /// [`InflateInto::written`] bytes already there. `out` must be the same buffer on every
    /// feed, its written bytes untouched: a match reads them back. A stream that would write
    /// past `out`'s end is [`Why::OutputOver`].
    pub fn feed(&mut self, input: &[u8], out: &mut [u8]) -> Result<Fed, Error> {
        let mut at = 0usize;
        if let State::Failed(why) = self.core.state {
            return Err(Error::new(Format::Deflate, self.core.taken, why));
        }
        if self.core.written > byte_count(out.len()) {
            return Err(self.core.fail(Why::OutputOver { most: byte_count(out.len()) }));
        }
        if let Err(why) = self.core.run(input, &mut at, &mut Flat { out }) {
            return Err(self.core.fail(why));
        }
        Ok(Fed { consumed: at, done: self.core.state == State::Done })
    }

    pub fn is_done(&self) -> bool {
        self.core.state == State::Done
    }

    pub fn finish(&self) -> Result<(), Error> {
        self.core.finish()
    }

    pub fn tail(&self) -> &[u8] {
        self.core.tail()
    }

    /// Bytes written into the slice: the output is its first this many.
    pub fn written(&self) -> u64 {
        self.core.written
    }

    pub fn taken(&self) -> u64 {
        self.core.taken
    }
}
