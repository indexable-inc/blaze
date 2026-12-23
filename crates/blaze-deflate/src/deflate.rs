//! Deflate (RFC 1951): LZ77 over a 32 KiB window with hash chains, each block sent as stored,
//! fixed or dynamic Huffman, whichever is fewest bits.
//!
//! **Levels.** [`Level::Store`] sends stored blocks only. [`Level::Fast`] matches greedily with
//! chains of 4 (zlib's level 1 shape). [`Level::Default`] defers a match by one byte when the
//! next is longer (zlib's lazy matching, its level 6 parameters: chains of 128, `nice` 128,
//! `lazy` 16, `good` 8).
//!
//! **Deterministic.** The output is a function of the whole input and the level alone: never of
//! how the input was split among [`Deflate::write`] calls, the machine or a clock. Input is
//! encoded in chunks whose ends are fixed by position (each chunk is encoded once its 262 bytes
//! of lookahead are in), blocks end by symbol count and span, and Huffman lengths come from the
//! counts with ties broken by symbol. The tests check a split never changes a byte.
//!
//! **Memory.** The buffer of input, the hash heads and chains and the block's symbols are in the
//! caller's allocator; the buffer slides, so it holds at most a few windows and one block's span.
//!
//! The Huffman lengths are the minimum-redundancy lengths of Moffat and Katajainen's in-place
//! method, held to 15 bits (7 for the code-length code) by miniz's adjustment of the counts per
//! length, as Relax's miniz port computes them.

// adapted from makepad/relax (MIT), libs/relax/base/src/inflate/miniz_deflate/core.rs: the
// minimum-redundancy lengths and the code-length limit (`calculate_minimum_redundancy`,
// `enforce_max_code_size`); the rest is written here.

#![blaze::sans_io]

use core::{alloc::Allocator, fmt};

use blaze_own::{
    AllocFailure, Erased, Vec, cap, replace_linear,
    planted::{NoPlant, Planted},
};

use crate::{
    plant::DeflatePlant,
    tables::{
        DIST_BASE, DIST_EXTRA, DIST_SYMBOLS, FIXED_DIST_LENS, FIXED_LIT_LENS, LEN_BASE, LEN_CODE,
        LEN_EXTRA, LIT_SYMBOLS, MAX_MATCH, MIN_MATCH, PRECODE_ORDER, WINDOW, dist_code, reverse,
    },
};

/// How hard a [`Deflate`] looks for matches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Level {
    Store,
    Fast,
    Default,
}

/// Why a [`Deflate`] stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeflateError {
    /// A write or finish after [`Deflate::finish`].
    Finished,
    /// A buffer could not be had. The stream cannot resume a partial write.
    Alloc(AllocFailure),
}

impl fmt::Display for DeflateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeflateError::Finished => f.write_str("blaze_deflate: a write to a stream already finished"),
            DeflateError::Alloc(failure) => write!(f, "blaze_deflate: {failure}"),
        }
    }
}

impl core::error::Error for DeflateError {}

const WMASK: usize = WINDOW - 1;
const HASH_BITS: u32 = 15;
const HASH_SIZE: usize = 1 << HASH_BITS;
/// No position: an empty chain.
const NONE: u32 = u32::MAX;
/// The input encoded at a time, once its lookahead is in.
const CHUNK: usize = 1 << 16;
/// What a chunk's last position may read past it: a match, and the lazy look one byte on.
const LOOKAHEAD: usize = MAX_MATCH + MIN_MATCH + 1;
/// A block ends at this many symbols or this many bytes of input.
const BLOCK_SYMBOLS: usize = 16_383;
const BLOCK_SPAN: usize = 1 << 17;
/// The most bytes of one stored block.
const STORED_MOST: usize = 65_535;
/// A symbol that is a match: `MATCH | (length - 3) << 16 | (distance - 1)`; else a literal.
const MATCH: u32 = 1 << 31;

/// A full scratch table cannot grow. As with a failed reservation, the stream
/// cannot resume once a symbol has been partially processed.
fn overflow(what: &'static str, len: usize) -> AllocFailure {
    AllocFailure::CapacityOverflow { what, len, additional: 1 }
}

fn at<T: Copy>(table: &[T], index: usize) -> Result<T, AllocFailure> {
    table.get(index).copied().ok_or_else(|| overflow("deflate table", table.len()))
}

fn slot<T>(table: &mut [T], index: usize) -> Result<&mut T, AllocFailure> {
    let len = table.len();
    table.get_mut(index).ok_or_else(|| overflow("deflate table", len))
}

fn word(value: usize) -> Result<u32, AllocFailure> {
    let Ok(word) = u32::try_from(value) else {
        return Err(overflow("deflate word", value));
    };
    Ok(word)
}

#[derive(Clone, Copy)]
struct Params {
    chain: u32,
    nice: usize,
    lazy: usize,
    good: usize,
}

const fn params(level: Level) -> Params {
    match level {
        Level::Store => Params { chain: 0, nice: 0, lazy: 0, good: 0 },
        Level::Fast => Params { chain: 4, nice: 16, lazy: 0, good: 4 },
        Level::Default => Params { chain: 128, nice: 128, lazy: 16, good: 8 },
    }
}

/// The bits not yet whole bytes, lowest first.
struct Bits {
    value: u64,
    n: u32,
}

impl Bits {
    /// `n` bits (at most 32) of `value`. The caller has reserved room in `out`.
    fn put<B: Allocator>(&mut self, out: &mut Vec<u8, B>, value: u32, n: u32) -> Result<(), AllocFailure> {
        self.value |= u64::from(value) << self.n;
        self.n += n;
        if self.n >= 32 {
            let [a, b, c, d, ..] = self.value.to_le_bytes();
            out.try_extend_from_slice(&[a, b, c, d])?;
            self.value >>= 32;
            self.n -= 32;
        }
        Ok(())
    }

    /// Zeros to the next byte, and every whole byte out.
    fn align<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), AllocFailure> {
        let pad = (8 - self.n % 8) % 8;
        self.put(out, 0, pad)?;
        while self.n >= 8 {
            let [byte, ..] = self.value.to_le_bytes();
            out.try_extend_from_slice(&[byte])?;
            self.value >>= 8;
            self.n -= 8;
        }
        Ok(())
    }
}

/// Whether a deflater still takes input.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stream {
    /// Writes are taken.
    Open,
    /// The final block is out: every write and finish is [`DeflateError::Finished`].
    Finished,
    Failed(AllocFailure),
}

/// A streaming deflater: see the module. Ends with [`Deflate::finish`]. `P` is the plant seam
/// (D165): shipped code names [`Deflate`], this with [`NoPlant`].
pub struct PlantedDeflate<A: Allocator, P> {
    level: Level,
    params: Params,
    /// The input kept: the window behind `pos`, the block's span and what is not yet encoded.
    data: cap::Vec<u8>,
    head: cap::Vec<u32>,
    prev: cap::Vec<u32>,
    storage: Erased<A>,
    /// The next position to encode.
    pos: usize,
    /// Where the block being gathered starts.
    block_start: usize,
    /// A match already found at `pos`, whose position is already hashed (lazy matching).
    carry: Option<(usize, usize)>,
    syms: cap::Vec<u32>,
    lit_freq: [u32; LIT_SYMBOLS],
    dist_freq: [u32; DIST_SYMBOLS],
    bits: Bits,
    stream: Stream,
    plant: P,
}

impl<A: Allocator, P> Drop for PlantedDeflate<A, P> {
    #[blaze::consumes]
    fn drop(&mut self) {
        with alloc = self.storage.handle() {
            replace_linear(&mut self.data, cap::Vec::new()).free();
            replace_linear(&mut self.head, cap::Vec::new()).free();
            replace_linear(&mut self.prev, cap::Vec::new()).free();
            replace_linear(&mut self.syms, cap::Vec::new()).free();
        }
    }
}

/// The deflater as it ships: [`PlantedDeflate`] with no plant.
pub type Deflate<A> = PlantedDeflate<A, NoPlant>;

impl<A: Allocator> PlantedDeflate<A, NoPlant> {
    /// A deflater at `level`, its buffers in `alloc`.
    pub fn new_in(level: Level, alloc: A) -> Deflate<A> {
        PlantedDeflate::new_planted(level, alloc, NoPlant)
    }
}

impl<A: Allocator, P: Planted<DeflatePlant>> PlantedDeflate<A, P> {
    /// [`Deflate::new_in`] with its plant seam: `plant` is a control's [`DeflatePlant`].
    pub fn new_planted(level: Level, alloc: A, plant: P) -> PlantedDeflate<A, P> {
        PlantedDeflate {
            level,
            params: params(level),
            data: cap::Vec::new(),
            head: cap::Vec::new(),
            prev: cap::Vec::new(),
            storage: Erased::new(alloc),
            pos: 0,
            block_start: 0,
            carry: None,
            syms: cap::Vec::new(),
            lit_freq: [0; LIT_SYMBOLS],
            dist_freq: [0; DIST_SYMBOLS],
            bits: Bits { value: 0, n: 0 },
            stream: Stream::Open,
            plant,
        }
    }

    /// `input` taken; whatever whole blocks it completes are appended to `out`.
    pub fn write<B: Allocator>(&mut self, input: &[u8], out: &mut Vec<u8, B>) -> Result<(), DeflateError> {
        self.process(input, out, false)
    }

    /// The rest encoded, the final block sent and the stream padded to a byte.
    pub fn finish<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), DeflateError> {
        self.process(&[], out, true)
    }

    pub(crate) fn process<B: Allocator>(&mut self, input: &[u8], out: &mut Vec<u8, B>, last: bool) -> Result<(), DeflateError> {
        match self.stream {
            Stream::Open => {}
            Stream::Finished => return Err(DeflateError::Finished),
            Stream::Failed(failure) => return Err(DeflateError::Alloc(failure)),
        }
        // An error can leave a full symbol buffer and a partially emitted stream.
        // No consumed count is available to resume it.
        if let Err(failure) = self.append(input, out, last) {
            self.stream = Stream::Failed(failure);
            return Err(DeflateError::Alloc(failure));
        }
        Ok(())
    }

    fn append<B: Allocator>(&mut self, input: &[u8], out: &mut Vec<u8, B>, last: bool) -> Result<(), AllocFailure> {
        // Bound the tail moved by slide even on a single multi-gigabyte write.
        for chunk in input.chunks(CHUNK) {
            with alloc = self.storage.handle() { self.data.try_extend_from_slice(chunk)?; }
            while self.data.len() - self.pos >= CHUNK + LOOKAHEAD {
                let limit = self.pos + CHUNK;
                self.encode(limit, out)?;
                self.slide()?;
            }
        }
        if last {
            self.encode(self.data.len(), out)?;
            self.emit_block(true, out)?;
            // emit_block's spare 64 bytes cover the pending word and alignment.
            self.bits.align(out)?;
            self.stream = Stream::Finished;
            self.data.clear();
        }
        Ok(())
    }

    fn hash(&self, pos: usize) -> Result<usize, AllocFailure> {
        let Some(&[a, b, c, ..]) = self.data.get(pos..) else {
            return Err(overflow("deflate hash input", self.data.len()));
        };
        let v = u32::from_le_bytes([a, b, c, 0]);
        let Ok(hash) = usize::try_from(v.wrapping_mul(0x9E37_79B1) >> (32 - HASH_BITS)) else {
            return Err(overflow("deflate hash", HASH_SIZE));
        };
        Ok(hash)
    }

    /// `pos` added to its chain, if three bytes start there.
    fn insert(&mut self, pos: usize) -> Result<(), AllocFailure> {
        if pos + MIN_MATCH > self.data.len() {
            return Ok(());
        }
        let h = self.hash(pos)?;
        let head = slot(&mut self.head, h)?;
        *slot(&mut self.prev, pos & WMASK)? = *head;
        *head = word(pos)?;
        Ok(())
    }

    /// The longest match at `pos` longer than `prev_len`, as (length, distance), or (0, 0).
    /// Searched before `pos` is inserted, so every chain entry it follows is in the window.
    fn find(&self, pos: usize, prev_len: usize) -> Result<(usize, usize), AllocFailure> {
        let data = self.data.as_slice();
        let avail = data.len() - pos;
        if avail < MIN_MATCH {
            return Ok((0, 0));
        }
        let most = avail.min(MAX_MATCH);
        let mut best = prev_len.max(MIN_MATCH - 1);
        if best >= most {
            return Ok((0, 0));
        }
        let mut chain = self.params.chain;
        if prev_len >= self.params.good {
            chain >>= 2;
        }
        let mut cand = at(&self.head, self.hash(pos)?)?;
        let mut best_dist = 0;
        while cand != NONE && chain > 0 {
            let Ok(c) = usize::try_from(cand) else {
                return Err(overflow("deflate chain", data.len()));
            };
            if c >= pos || pos - c > WINDOW {
                break;
            }
            if at(data, c + best)? == at(data, pos + best)?
                && at(data, c)? == at(data, pos)?
                && at(data, c + 1)? == at(data, pos + 1)?
            {
                let l = crate::simd::match_len(data, c, pos, 2, most);
                if l > best {
                    best = l;
                    best_dist = pos - c;
                    if l >= self.params.nice || l >= most {
                        break;
                    }
                }
            }
            cand = at(&self.prev, c & WMASK)?;
            chain -= 1;
        }
        Ok(match best_dist {
            0 => (0, 0),
            _ => (best, best_dist),
        })
    }

    fn literal(&mut self, pos: usize) -> Result<(), AllocFailure> {
        let byte = at(&self.data, pos)?;
        with alloc = self.storage.handle() { self.syms.push(u32::from(byte)); }
        *slot(&mut self.lit_freq, usize::from(byte))? += 1;
        Ok(())
    }

    fn matched(&mut self, length: usize, distance: usize) -> Result<(), AllocFailure> {
        let distance = match self.plant.has(DeflatePlant::DistanceOffByOne) && distance < WINDOW {
            true => distance + 1,
            false => distance,
        };
        let symbol = MATCH | (word(length - MIN_MATCH)? << 16) | word(distance - 1)?;
        with alloc = self.storage.handle() { self.syms.push(symbol); }
        *slot(&mut self.lit_freq, 257 + usize::from(at(&LEN_CODE, length - MIN_MATCH)?))? += 1;
        *slot(&mut self.dist_freq, dist_code(distance))? += 1;
        Ok(())
    }

    /// Positions up to `limit` encoded (a match may end past it).
    fn encode<B: Allocator>(&mut self, limit: usize, out: &mut Vec<u8, B>) -> Result<(), AllocFailure> {
        if self.level == Level::Store {
            self.pos = self.pos.max(limit);
            if self.pos - self.block_start >= BLOCK_SPAN {
                self.emit_block(false, out)?;
            }
            return Ok(());
        }
        if self.head.is_empty() && self.pos < limit {
            with alloc = self.storage.handle() {
                self.head.try_reserve(HASH_SIZE)?;
                self.prev.try_reserve(WINDOW)?;
                self.syms.try_reserve(BLOCK_SYMBOLS)?;
                self.head.resize(HASH_SIZE, NONE);
                self.prev.resize(WINDOW, NONE);
            }
        }
        let lazy = self.params.lazy;
        while self.pos < limit {
            let pos = self.pos;
            let (len, dist) = match self.carry.take() {
                Some(found) => found,
                None => {
                    let found = self.find(pos, 0)?;
                    self.insert(pos)?;
                    found
                }
            };
            if len >= MIN_MATCH {
                let mut from = pos + 1;
                if len < lazy && pos + 1 < self.data.len() {
                    let next = self.find(pos + 1, len)?;
                    self.insert(pos + 1)?;
                    if next.0 > len {
                        self.literal(pos)?;
                        self.pos = pos + 1;
                        self.carry = Some(next);
                        self.check_block(out)?;
                        continue;
                    }
                    from = pos + 2;
                }
                self.matched(len, dist)?;
                for q in from..pos + len {
                    self.insert(q)?;
                }
                self.pos = pos + len;
            } else {
                self.literal(pos)?;
                self.pos = pos + 1;
            }
            self.check_block(out)?;
        }
        Ok(())
    }

    fn check_block<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), AllocFailure> {
        if self.syms.len() >= BLOCK_SYMBOLS || self.pos - self.block_start >= BLOCK_SPAN {
            self.emit_block(false, out)?;
        }
        Ok(())
    }

    fn emit_block<B: Allocator>(&mut self, last: bool, out: &mut Vec<u8, B>) -> Result<(), AllocFailure> {
        let span = self.data.get(self.block_start..self.pos).ok_or_else(|| overflow("deflate block", self.data.len()))?;
        let bound = span.len() + 5 * stored_blocks(span.len()) + 64;
        out.try_reserve(bound)?;
        let block = Block { span, syms: &self.syms, lit_freq: &self.lit_freq, dist_freq: &self.dist_freq };
        block.write(&mut self.bits, out, self.level, last)?;
        self.syms.clear();
        self.lit_freq = [0; LIT_SYMBOLS];
        self.dist_freq = [0; DIST_SYMBOLS];
        self.block_start = self.pos;
        Ok(())
    }

    /// The buffer's front dropped, a multiple of the window at a time (so a chain's slot is
    /// unchanged), keeping the window behind `pos` and the block's span.
    fn slide(&mut self) -> Result<(), AllocFailure> {
        let keep = self.pos.saturating_sub(WINDOW).min(self.block_start) & !WMASK;
        if keep < 2 * WINDOW {
            return Ok(());
        }
        let len = self.data.len();
        self.data.copy_within(keep.., 0);
        self.data.truncate(len - keep);
        let k = word(keep)?;
        for h in self.head.iter_mut().chain(self.prev.iter_mut()) {
            *h = match *h == NONE || *h < k {
                true => NONE,
                false => *h - k,
            };
        }
        self.pos -= keep;
        self.block_start -= keep;
        Ok(())
    }
}

/// One block's input and symbols.
struct Block<'a> {
    span: &'a [u8],
    syms: &'a [u32],
    lit_freq: &'a [u32; LIT_SYMBOLS],
    dist_freq: &'a [u32; DIST_SYMBOLS],
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Stored,
    Fixed,
    Dynamic,
}

impl Block<'_> {
    fn write<B: Allocator>(&self, w: &mut Bits, out: &mut Vec<u8, B>, level: Level, last: bool) -> Result<(), AllocFailure> {
        let mut lit = *self.lit_freq;
        *slot(&mut lit, 256)? = 1;
        let stored = stored_bits(self.span.len(), w.n)?;
        if level == Level::Store {
            return self.write_stored(w, out, last);
        }
        // The dynamic code.
        let mut lit_lens = [0u8; LIT_SYMBOLS];
        code_lengths(&lit, 15, &mut lit_lens)?;
        let mut dist_lens = [0u8; DIST_SYMBOLS];
        code_lengths(self.dist_freq, 15, &mut dist_lens)?;
        let hlit = lit_lens.iter().rposition(|&l| l != 0).map_or(257, |i| (i + 1).max(257));
        let hdist = dist_lens.iter().rposition(|&l| l != 0).map_or(1, |i| i + 1);
        let mut all = [0u8; LIT_SYMBOLS + DIST_SYMBOLS];
        let all = all.get_mut(..hlit + hdist).ok_or_else(|| overflow("deflate lengths", hlit + hdist))?;
        for (dst, &len) in all.iter_mut().zip(lit_lens.iter().take(hlit).chain(dist_lens.iter())) {
            *dst = len;
        }
        let mut items = [(0u8, 0u8); LIT_SYMBOLS + DIST_SYMBOLS];
        let n_items = run_lengths(all, &mut items)?;
        let items = items.get(..n_items).ok_or_else(|| overflow("deflate runs", n_items))?;
        let mut pre_freq = [0u32; 19];
        for &(symbol, _) in items {
            *slot(&mut pre_freq, usize::from(symbol))? += 1;
        }
        let mut pre_lens = [0u8; 19];
        code_lengths(&pre_freq, 7, &mut pre_lens)?;
        let mut hclen = 19;
        while hclen > 4 && at(&pre_lens, at(&PRECODE_ORDER, hclen - 1)?)? == 0 {
            hclen -= 1;
        }
        let mut header = 14 + 3 * u64::from(word(hclen)?);
        for &(s, _) in items {
            header += u64::from(at(&pre_lens, usize::from(s))?) + u64::from(repeat_bits(s));
        }
        let dynamic = 3 + header + data_bits(&lit, self.dist_freq, &lit_lens, &dist_lens);
        let fixed = 3 + data_bits(&lit, self.dist_freq, &FIXED_LIT_LENS, &FIXED_DIST_LENS);
        let kind = match () {
            () if dynamic <= fixed && dynamic < stored => Kind::Dynamic,
            () if fixed < stored => Kind::Fixed,
            () => Kind::Stored,
        };
        match kind {
            Kind::Stored => self.write_stored(w, out, last)?,
            Kind::Fixed => {
                w.put(out, u32::from(last) | (1 << 1), 3)?;
                let mut lit_codes = [0u16; 288];
                canonical(&FIXED_LIT_LENS, &mut lit_codes)?;
                let mut dist_codes = [0u16; 32];
                canonical(&FIXED_DIST_LENS, &mut dist_codes)?;
                self.write_symbols(w, out, &FIXED_LIT_LENS, &lit_codes, &FIXED_DIST_LENS, &dist_codes)?;
            }
            Kind::Dynamic => {
                w.put(out, u32::from(last) | (2 << 1), 3)?;
                w.put(out, word(hlit - 257)?, 5)?;
                w.put(out, word(hdist - 1)?, 5)?;
                w.put(out, word(hclen - 4)?, 4)?;
                for &symbol in PRECODE_ORDER.iter().take(hclen) {
                    w.put(out, u32::from(at(&pre_lens, symbol)?), 3)?;
                }
                let mut pre_codes = [0u16; 19];
                canonical(&pre_lens, &mut pre_codes)?;
                for &(symbol, extra) in items {
                    let s = usize::from(symbol);
                    w.put(out, u32::from(at(&pre_codes, s)?), u32::from(at(&pre_lens, s)?))?;
                    w.put(out, u32::from(extra), repeat_bits(symbol))?;
                }
                let mut lit_codes = [0u16; LIT_SYMBOLS];
                canonical(&lit_lens, &mut lit_codes)?;
                let mut dist_codes = [0u16; DIST_SYMBOLS];
                canonical(&dist_lens, &mut dist_codes)?;
                self.write_symbols(w, out, &lit_lens, &lit_codes, &dist_lens, &dist_codes)?;
            }
        }
        Ok(())
    }

    fn write_symbols<B: Allocator>(
        &self,
        w: &mut Bits,
        out: &mut Vec<u8, B>,
        lit_lens: &[u8],
        lit_codes: &[u16],
        dist_lens: &[u8],
        dist_codes: &[u16],
    ) -> Result<(), AllocFailure> {
        let lit = |w: &mut Bits, out: &mut Vec<u8, B>, s: usize| -> Result<(), AllocFailure> {
            w.put(out, u32::from(at(lit_codes, s)?), u32::from(at(lit_lens, s)?))?;
            Ok(())
        };
        for &sym in self.syms {
            let [lo, hi, delta, _] = sym.to_le_bytes();
            if sym & MATCH == 0 {
                lit(w, out, usize::from(lo))?;
                continue;
            }
            let length = usize::from(delta) + MIN_MATCH;
            let distance = usize::from(u16::from_le_bytes([lo, hi])) + 1;
            let lc = usize::from(at(&LEN_CODE, usize::from(delta))?);
            lit(w, out, 257 + lc)?;
            w.put(out, word(length - usize::from(at(&LEN_BASE, lc)?))?, u32::from(at(&LEN_EXTRA, lc)?))?;
            let dc = dist_code(distance);
            w.put(out, u32::from(at(dist_codes, dc)?), u32::from(at(dist_lens, dc)?))?;
            w.put(out, word(distance - usize::from(at(&DIST_BASE, dc)?))?, u32::from(at(&DIST_EXTRA, dc)?))?;
        }
        lit(w, out, 256)
    }

    fn write_stored<B: Allocator>(&self, w: &mut Bits, out: &mut Vec<u8, B>, last: bool) -> Result<(), AllocFailure> {
        let count = stored_blocks(self.span.len());
        for i in 0..count {
            let end = ((i + 1) * STORED_MOST).min(self.span.len());
            let piece = self.span.get(i * STORED_MOST..end).ok_or_else(|| overflow("stored block", self.span.len()))?;
            w.put(out, u32::from(last && i == count - 1), 3)?;
            w.align(out)?;
            let len = word(piece.len())?;
            w.put(out, len | ((!len & 0xffff) << 16), 32)?;
            out.try_extend_from_slice(piece)?;
        }
        Ok(())
    }
}

/// The extra bits of a code-length symbol: 16 repeats with 2, 17 and 18 send zeros with 3 and 7.
const fn repeat_bits(symbol: u8) -> u32 {
    match symbol {
        16 => 2,
        17 => 3,
        18 => 7,
        _ => 0,
    }
}

/// The bits of a block's symbols and end under the given lengths.
fn data_bits(lit: &[u32; LIT_SYMBOLS], dist: &[u32; DIST_SYMBOLS], lit_lens: &[u8], dist_lens: &[u8]) -> u64 {
    let mut bits = 0u64;
    let extras = core::iter::repeat(0u8).take(257).chain(LEN_EXTRA);
    for ((&f, &len), extra) in lit.iter().zip(lit_lens).zip(extras) {
        bits += u64::from(f) * (u64::from(len) + u64::from(extra));
    }
    for ((&f, &len), extra) in dist.iter().zip(dist_lens).zip(DIST_EXTRA) {
        bits += u64::from(f) * (u64::from(len) + u64::from(extra));
    }
    bits
}

/// An empty span still needs a block for the final bit. Otherwise count the
/// blocks preceding the last byte, avoiding a rounding addition to `len`.
const fn stored_blocks(len: usize) -> usize {
    1 + len.saturating_sub(1) / STORED_MOST
}

/// The bits of `len` bytes sent stored with `n` bits already pending: each block's three header
/// bits, the padding to a byte, its lengths and its bytes.
fn stored_bits(len: usize, n: u32) -> Result<u64, AllocFailure> {
    let count = stored_blocks(len);
    let (mut at, mut bits) = (u64::from(n), 0u64);
    for _ in 0..count {
        at += 3;
        let pad = (8 - at % 8) % 8;
        at += pad + 32;
        bits += 3 + pad + 32;
    }
    Ok(bits + 8 * u64::from(word(len)?))
}

/// `lens` sent as the code-length code's symbols: runs of zeros as 17 and 18, a length repeated
/// as 16 after it is sent once. Returns how many items it wrote.
fn run_lengths(lens: &[u8], items: &mut [(u8, u8)]) -> Result<usize, AllocFailure> {
    let mut n = 0;
    let mut item = |symbol, extra: usize| -> Result<(), AllocFailure> {
        let Ok(bits) = u8::try_from(extra) else {
            return Err(overflow("deflate repeat bits", extra));
        };
        *slot(items, n)? = (symbol, bits);
        n += 1;
        Ok(())
    };
    let mut lengths = lens.iter().copied().peekable();
    while let Some(value) = lengths.next() {
        let mut run = 1;
        while lengths.next_if_eq(&value).is_some() {
            run += 1;
        }
        if value == 0 {
            while run >= 11 {
                let take = run.min(138);
                item(18, take - 11)?;
                run -= take;
            }
            if run >= 3 {
                item(17, run - 3)?;
                run = 0;
            }
        } else {
            item(value, 0)?;
            run -= 1;
            while run >= 3 {
                let take = run.min(6);
                item(16, take - 3)?;
                run -= take;
            }
        }
        for _ in 0..run {
            item(value, 0)?;
        }
    }
    Ok(n)
}

/// Huffman lengths for `freq`, none over `limit`. At least two symbols get a code (zlib's
/// rule): one code of one bit is incomplete, which a strict reader refuses for the code-length
/// code. Ties are broken by symbol, so the lengths are a function of the counts.
fn code_lengths(freq: &[u32], limit: u8, lens: &mut [u8]) -> Result<(), AllocFailure> {
    let mut syms = [(0u32, 0u16); 288];
    let mut n = 0;
    for (s, &f) in (0u16..).zip(freq) {
        if f != 0 {
            *slot(&mut syms, n)? = (f, s);
            n += 1;
        }
    }
    for (s, &f) in (0u16..).zip(freq) {
        if n >= 2 {
            break;
        }
        if f == 0 {
            *slot(&mut syms, n)? = (1, s);
            n += 1;
        }
    }
    lens.fill(0);
    let syms = syms.get_mut(..n).ok_or_else(|| overflow("deflate symbols", n))?;
    syms.sort_unstable();
    let mut a = [0u32; 288];
    let a = a.get_mut(..n).ok_or_else(|| overflow("deflate weights", n))?;
    for (slot, &(f, _)) in a.iter_mut().zip(syms.iter()) {
        *slot = f;
    }
    minimum_redundancy(a)?;
    let mut count = [0u32; 290];
    for &depth in a.iter() {
        let Ok(i) = usize::try_from(depth) else {
            return Err(overflow("deflate depth", count.len()));
        };
        *slot(&mut count, i)? += 1;
    }
    limit_lengths(&mut count, usize::from(limit))?;
    let mut symbols = syms.iter().rev();
    for len in 1..=limit {
        for _ in 0..at(&count, usize::from(len))? {
            let &(_, symbol) = symbols.next().ok_or_else(|| overflow("deflate symbols", n))?;
            *slot(lens, usize::from(symbol))? = len;
        }
    }
    Ok(())
}

/// Moffat and Katajainen's in-place minimum-redundancy lengths: `a` holds at least two weights
/// sorted ascending, and ends holding each one's code length (the first the longest).
fn minimum_redundancy(a: &mut [u32]) -> Result<(), AllocFailure> {
    let n = a.len();
    let [first, second, ..] = a else {
        return Err(overflow("deflate weights", n));
    };
    *first += *second;
    let (mut root, mut leaf) = (0usize, 2usize);
    for next in 1..n - 1 {
        let mut sum = 0;
        for _ in 0..2 {
            if leaf >= n || (root < next && at(a, root)? < at(a, leaf)?) {
                let weight = slot(a, root)?;
                sum += *weight;
                *weight = word(next)?;
                root += 1;
            } else {
                sum += at(a, leaf)?;
                leaf += 1;
            }
        }
        *slot(a, next)? = sum;
    }
    *slot(a, n - 2)? = 0;
    for next in (0..n - 2).rev() {
        let Ok(parent) = usize::try_from(at(a, next)?) else {
            return Err(overflow("deflate parent", n));
        };
        *slot(a, next)? = at(a, parent)? + 1;
    }
    let (mut avail, mut depth) = (1usize, 0u32);
    // Exclusive ends let both cursors reach zero without a negative sentinel.
    let (mut root, mut next) = (n - 1, n);
    while avail > 0 {
        let mut used = 0;
        while root > 0 && at(a, root - 1)? == depth {
            used += 1;
            root -= 1;
        }
        while avail > used {
            next = next.checked_sub(1).ok_or_else(|| overflow("deflate leaves", n))?;
            *slot(a, next)? = depth;
            avail -= 1;
        }
        avail = 2 * used;
        depth += 1;
    }
    Ok(())
}

/// The counts per length held to `max`: every longer code moved to `max`, then codes moved down
/// a level until the code is complete again (miniz's `enforce_max_code_size`).
fn limit_lengths(count: &mut [u32; 290], max: usize) -> Result<(), AllocFailure> {
    let extra: u32 = count.iter().skip(max + 1).sum();
    *slot(count, max)? += extra;
    let mut total: u64 = 0;
    for (i, &c) in count.iter().enumerate().take(max + 1).skip(1) {
        total += u64::from(c) << (max - i);
    }
    while total > 1 << max {
        *slot(count, max)? -= 1;
        for i in (1..max).rev() {
            let shorter = slot(count, i)?;
            if *shorter != 0 {
                *shorter -= 1;
                *slot(count, i + 1)? += 2;
                break;
            }
        }
        total -= 1;
    }
    Ok(())
}

/// Canonical codes of `lens`, each reversed for a bit buffer read from its lowest bit.
fn canonical(lens: &[u8], codes: &mut [u16]) -> Result<(), AllocFailure> {
    let mut count = [0u32; 16];
    for &l in lens {
        if l != 0 {
            *slot(&mut count, usize::from(l))? += 1;
        }
    }
    let mut next = [0u32; 16];
    let mut code = 0u32;
    for (dest, c) in next.iter_mut().skip(1).zip(count) {
        code = (code + c) << 1;
        *dest = code;
    }
    for (dest, &l) in codes.iter_mut().zip(lens) {
        if l != 0 {
            let value = slot(&mut next, usize::from(l))?;
            let Ok(reversed) = u16::try_from(reverse(*value, u32::from(l))) else {
                return Err(overflow("deflate code", usize::from(l)));
            };
            *dest = reversed;
            *value += 1;
        }
    }
    Ok(())
}
