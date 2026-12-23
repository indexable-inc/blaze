//! The decoder: a sans-IO state machine fed the input in any pieces and writing into the
//! caller's slice, one or more concatenated bzip2 streams.
//!
//! **A stream**, as it is read here: `BZh` and a level `1` to `9` (the block size in units of
//! 100,000 bytes); blocks, each a 48-bit magic 0x314159265359, its CRC, a randomised bit (refused:
//! see [`Why::Randomised`]), the 24-bit original pointer, the two-level 16 x 16 map of the bytes
//! it uses, 2 to 6 Huffman tables and up to 32,767 selectors (move-to-front coded, one per group
//! of 50 symbols), the tables' delta-coded lengths, then the symbols (RUNA and RUNB runs of the
//! front byte in bijective base 2, move-to-front indices, the end of the block); then a 48-bit
//! end magic 0x177245385090, the stream's combined CRC, and padding to a byte. A block's symbols
//! undo to the Burrows-Wheeler transform of its bytes, which the inverse transform (the `tt`
//! array: cumulative counts, then the linked walk from the original pointer) turns into the
//! bytes of bzip2's first run-length code (four equal bytes then a count of 0 to 255 more),
//! which is undone last.
//!
//! **Memory.** One block's working set, allocated after a block's counts are checked, capped by
//! the remaining output budget and the stream level: `level * 100,000` words of `tt` (3.6 MB at level 9), the 18,002 selectors
//! and the six tables (about 17 KB). A later concatenated stream of a larger level grows `tt` to
//! its size, once; nothing else grows with the input. The decoder itself holds about 2 KB.
//!
//! **Bounds** (each loop's bound in a comment beside it): every count and index the stream sends
//! is checked before it is used ([`Why`]); a block may not decode past its level's size, whether
//! by a byte or by a run; the output may not pass [`Limits::most_out`]; the stream's level may not
//! pass [`Limits::most_level`]. Work is linear in the input and output: every pass of every loop
//! takes input bits or writes an output byte or a block's byte, of which there are at most
//! `level * 100,000` per block.
//!
//! **Selectors past 18,002.** The 15-bit count allows 32,767; a block of 900,000 symbols needs at
//! most 18,001 groups. As the reference decoder does since 1.0.8, every selector sent is read
//! and checked, the first 18,002 are kept, and a block whose symbols need one past the kept ones
//! is refused ([`Why::SelectorsShort`]).
//!
//! **Speed** (unmeasured): table-driven Huffman decode, a byte-at-a-time CRC table, the classic
//! `tt` walk (one cache miss per byte on a large block) and a byte-at-a-time output loop; the
//! order of magnitude expected is tens of MB/s of output per core, the reference's own range.
//! It runs once per pinned archive per machine, so clarity comes first.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{
    Erased, cap::Vec, replace_linear,
    planted::{NoPlant, Planted},
};

use crate::{
    crc::{Crc32Msb, combine},
    error::{At, Bzip2Error, Why},
    huffman::{MAX_ALPHA, MAX_LEN, Table},
    plant::Bzip2Plant,
};

/// A block's magic: the BCD digits of pi.
pub(crate) const BLOCK_MAGIC: u64 = 0x3141_5926_5359;
/// A stream's end: the BCD digits of the square root of pi.
pub(crate) const END_MAGIC: u64 = 0x1772_4538_5090;
/// The most selectors kept: one per 50 symbols of the largest block, and one spare.
pub(crate) const MAX_SELECTORS: u16 = 18_002;
/// The most Huffman tables a block has.
pub(crate) const MAX_TABLES: usize = 6;
/// Symbols per selector.
pub(crate) const GROUP: u8 = 50;
/// Bytes of block per level.
pub(crate) const LEVEL_BYTES: u32 = 100_000;
/// No byte: the run-length state before a block's first byte and after a count.
const NO_BYTE: u16 = 256;

/// How much a stream may say: every field is the caller's choice, so there is no default.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The largest level (1 to 9) a stream may state: its block, and so the decoder's memory, is
    /// `level * 100,000` words (400 KB per level). 9 refuses no valid stream.
    pub most_level: u8,
    /// The most bytes of output, over every concatenated stream.
    pub most_out: u64,
}

/// What [`Decoder::new`] takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DecoderOpts<A> {
    /// Where the block's working set is allocated, once the block's counts are checked.
    pub alloc: A,
    pub limits: Limits,
}

/// What a step stopped for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    /// Every byte of the input was taken, and the stream is not over: give more.
    NeedsInput,
    /// The output slice is full and more output is ready: call again with room (and the input
    /// not yet consumed).
    OutputFull,
    /// Every byte of the input was taken and every stream it held ended, its CRCs checked. With
    /// no more input, call [`PlantedDecoder::finish`]; more input is read as a next concatenated
    /// stream.
    Done,
}

/// What one step did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step {
    /// Bytes of this call's input taken.
    pub consumed: usize,
    /// Bytes of this call's output written, from its start.
    pub produced: usize,
    pub status: Status,
}

/// Where the reader is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// Before the first stream's header.
    First,
    /// After a stream's end: done, unless more input follows.
    Between,
    /// Before a stream's header, with input to read it from.
    Header,
    BlockMagic,
    BlockCrc,
    /// The randomised bit and the original pointer.
    BlockHead,
    /// The 16-bit map of which 16-byte ranges are used.
    MapRanges,
    /// The 16-bit map of range `range` and those after it.
    MapBytes { range: u8 },
    /// The number of tables and of selectors.
    Counts,
    /// Selector `index`, `mtf` of its unary bits read so far.
    Selector { index: u16, mtf: u8 },
    /// The starting length of table `table`.
    TableStart { table: u8 },
    /// Table `table`'s lengths from `symbol` on, the current length `length`.
    TableLength { table: u8, symbol: u16, length: u8 },
    /// The block's symbols.
    Symbols,
    /// The block's bytes, written out.
    Output,
    StreamCrc,
    Failed(Bzip2Error),
}

/// The decoder, generic over a planted bug ([`Bzip2Plant`]); shipped code names [`Decoder`].
pub struct PlantedDecoder<A: Allocator, P> {
    limits: Limits,
    plant: P,
    state: State,

    // The bit reader: `nbits` bits not yet taken at the bottom of `buf`, MSB first.
    buf: u64,
    nbits: u32,
    /// Bits of the whole input taken.
    bit: u64,
    /// Where the field being read starts: the position an error names.
    mark: u64,

    stream: u32,
    block: u32,
    /// `level * 100,000` of the stream being read.
    block_max: u32,
    out_total: u64,
    stream_crc: u32,

    // The block's header.
    stored_crc: u32,
    stored_crc_bit: u64,
    orig_ptr: u32,
    ranges: u16,
    /// The bytes the block uses, in order; `in_use` of them.
    seq_to_byte: [u8; 256],
    in_use: u16,
    tables: u8,
    selectors_sent: u16,
    /// Table indices in their move-to-front order, for undoing the selectors' code.
    selector_mtf: [u8; MAX_TABLES],
    lens: [u8; MAX_ALPHA],
    table_bits: [u64; MAX_TABLES],

    // The symbols.
    mtf: [u8; 256],
    counts: [u32; 256],
    nblock: u32,
    run: u32,
    run_weight: u32,
    group: u16,
    group_left: u8,
    table: u8,

    // The output.
    t_pos: u32,
    left: u32,
    last: u16,
    same: u8,
    copies: u8,
    copy_byte: u8,
    crc: Crc32Msb,

    // The working set, allocated at the first block's counts.
    storage: A,
    tt: Vec<u32>,
    selectors: Vec<u8>,
    huffman: Vec<Table>,
}

impl<A: Allocator, P> Drop for PlantedDecoder<A, P> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.tt, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.selectors, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.huffman, Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

/// The decoder as it ships: [`PlantedDecoder`] with no plant.
pub type Decoder<A> = PlantedDecoder<A, NoPlant>;

impl<A: Allocator + Clone> PlantedDecoder<A, NoPlant> {
    /// A decoder before its first stream; nothing is allocated until a header is read.
    pub fn new(opts: DecoderOpts<A>) -> Decoder<A> {
        PlantedDecoder::new_planted(opts, NoPlant)
    }
}

impl<A: Allocator + Clone, P: Planted<Bzip2Plant>> PlantedDecoder<A, P> {
    /// The same with `plant` planted, for a control.
    pub fn new_planted(opts: DecoderOpts<A>, plant: P) -> PlantedDecoder<A, P> {
        let DecoderOpts { alloc, limits } = opts;
        PlantedDecoder {
            limits,
            plant,
            state: State::First,
            buf: 0,
            nbits: 0,
            bit: 0,
            mark: 0,
            stream: 0,
            block: 0,
            block_max: 0,
            out_total: 0,
            stream_crc: 0,
            stored_crc: 0,
            stored_crc_bit: 0,
            orig_ptr: 0,
            ranges: 0,
            seq_to_byte: [0; 256],
            in_use: 0,
            tables: 0,
            selectors_sent: 0,
            selector_mtf: [0; MAX_TABLES],
            lens: [0; MAX_ALPHA],
            table_bits: [0; MAX_TABLES],
            mtf: [0; 256],
            counts: [0; 256],
            nblock: 0,
            run: 0,
            run_weight: 1,
            group: 0,
            group_left: 0,
            table: 0,
            t_pos: 0,
            left: 0,
            last: NO_BYTE,
            same: 0,
            copies: 0,
            copy_byte: 0,
            crc: Crc32Msb::new(),
            storage: alloc,
            tt: Vec::new(),
            selectors: Vec::new(),
            huffman: Vec::new(),
        }
    }

    /// Decodes from `input` into `output` until the input is all taken, the output is full, or
    /// the input's last stream has ended; see [`Status`]. After an error every call returns it
    /// again.
    pub fn step(&mut self, input: &[u8], output: &mut [u8]) -> Result<Step, Bzip2Error> {
        if let State::Failed(error) = self.state {
            return Err(error);
        }
        let (mut at, mut produced) = (0usize, 0usize);
        match self.run(input, &mut at, output, &mut produced) {
            Ok(status) => Ok(Step { consumed: at, produced, status }),
            Err(why) => {
                let error = Bzip2Error { at: self.here(), why };
                self.state = State::Failed(error);
                Err(error)
            }
        }
    }

    /// The end of the input: every stream ended and was checked, or why not. An input with no
    /// stream at all is [`Why::Truncated`].
    pub fn finish(&self) -> Result<(), Bzip2Error> {
        match self.state {
            State::Between => Ok(()),
            State::Failed(error) => Err(error),
            State::First
            | State::Header
            | State::BlockMagic
            | State::BlockCrc
            | State::BlockHead
            | State::MapRanges
            | State::MapBytes { .. }
            | State::Counts
            | State::Selector { .. }
            | State::TableStart { .. }
            | State::TableLength { .. }
            | State::Symbols
            | State::Output
            | State::StreamCrc => Err(Bzip2Error { at: self.at(), why: Why::Truncated }),
        }
    }

    /// Where the reader is: the stream, the block, and the bits of input taken.
    pub fn at(&self) -> At {
        At { stream: self.stream, block: self.block, bit: self.bit }
    }

    /// Bytes written, over every stream.
    pub fn written(&self) -> u64 {
        self.out_total
    }

    /// Streams ended so far.
    pub fn streams(&self) -> u32 {
        self.stream
    }

    fn here(&self) -> At {
        At { stream: self.stream, block: self.block, bit: self.mark }
    }

    /// Whether `want` (at most 48) bits are at hand, taking whole bytes of `input` from `*at`
    /// until they are. The buffer then holds at most 55 bits.
    #[inline]
    fn fill(&mut self, input: &[u8], at: &mut usize, want: u32) -> bool {
        // Bounded: one byte taken per pass, at most six.
        while self.nbits < want {
            let Some(&byte) = input.get(*at) else {
                return false;
            };
            *at += 1;
            self.buf = (self.buf << 8) | u64::from(byte);
            self.nbits += 8;
        }
        true
    }

    /// The next `n` bits (at most 48, at hand), not taken.
    #[inline]
    fn peek(&self, n: u32) -> u64 {
        (self.buf >> (self.nbits - n)) & ((1u64 << n) - 1)
    }

    /// The next `n` bits (at most 48, at hand), taken.
    #[inline]
    fn take(&mut self, n: u32) -> u64 {
        let value = self.peek(n);
        self.skip(n);
        value
    }

    #[inline]
    fn skip(&mut self, n: u32) {
        self.nbits -= n;
        // Diagnostic positions stop at their public maximum on very long inputs.
        self.bit = self.bit.saturating_add(u64::from(n));
    }

    /// The next 32 bits as a `u32`.
    fn take32(&mut self) -> u32 {
        let [_, _, _, _, a, b, c, d] = self.take(32).to_be_bytes();
        u32::from_be_bytes([a, b, c, d])
    }

    /// The state machine: each arm reads one field (or a run of fields that resumes where the
    /// input ran out) and moves on. Bounded: every pass takes input bits or writes output, or
    /// moves to a state that does (see each arm).
    fn run(&mut self, input: &[u8], at: &mut usize, output: &mut [u8], produced: &mut usize) -> Result<Status, Why> {
        loop {
            self.mark = self.bit;
            match self.state {
                State::Failed(error) => return Err(error.why),
                State::First => self.state = State::Header,
                State::Between => {
                    if *at >= input.len() {
                        return Ok(Status::Done);
                    }
                    self.state = State::Header;
                }
                State::Header => {
                    if !self.fill(input, at, 32) {
                        return Ok(Status::NeedsInput);
                    }
                    let [b, z, h, level] = self.take32().to_be_bytes();
                    if [b, z, h] != *b"BZh" {
                        return Err(Why::Magic { got: [b, z, h] });
                    }
                    self.mark = self.bit.saturating_sub(8);
                    if !(b'1'..=b'9').contains(&level) {
                        return Err(Why::Level { byte: level });
                    }
                    let level = level - b'0';
                    if level > self.limits.most_level {
                        return Err(Why::LevelOver { level, most: self.limits.most_level });
                    }
                    self.block_max = u32::from(level) * LEVEL_BYTES;
                    self.block = 0;
                    self.stream_crc = 0;
                    self.state = State::BlockMagic;
                }
                State::BlockMagic => {
                    if !self.fill(input, at, 48) {
                        return Ok(Status::NeedsInput);
                    }
                    self.state = match self.take(48) {
                        BLOCK_MAGIC => State::BlockCrc,
                        END_MAGIC => State::StreamCrc,
                        got => return Err(Why::BlockMagic { got }),
                    };
                }
                State::BlockCrc => {
                    if !self.fill(input, at, 32) {
                        return Ok(Status::NeedsInput);
                    }
                    self.stored_crc = self.take32();
                    self.stored_crc_bit = self.mark;
                    self.state = State::BlockHead;
                }
                State::BlockHead => {
                    if !self.fill(input, at, 25) {
                        return Ok(Status::NeedsInput);
                    }
                    if self.take(1) == 1 {
                        return Err(Why::Randomised);
                    }
                    self.orig_ptr = self.take32_low(24);
                    self.state = State::MapRanges;
                }
                State::MapRanges => {
                    if !self.fill(input, at, 16) {
                        return Ok(Status::NeedsInput);
                    }
                    self.ranges = self.take16();
                    self.in_use = 0;
                    self.state = State::MapBytes { range: 0 };
                }
                State::MapBytes { range } => {
                    // Bounded: 16 ranges.
                    let mut range = range;
                    while range < 16 && (self.ranges >> (15 - range)) & 1 == 0 {
                        range += 1;
                    }
                    if range == 16 {
                        if self.in_use == 0 {
                            return Err(Why::NoSymbols);
                        }
                        self.state = State::Counts;
                        continue;
                    }
                    if !self.fill(input, at, 16) {
                        self.state = State::MapBytes { range };
                        return Ok(Status::NeedsInput);
                    }
                    let bytes = self.take16();
                    for low in 0u8..16 {
                        // `range` is below 16: the byte is at most 255.
                        let byte = range * 16 + low;
                        if (bytes >> (15 - low)) & 1 == 1 {
                            let slot = self.seq_to_byte.get_mut(usize::from(self.in_use)).ok_or(Why::NoSymbols)?;
                            *slot = byte;
                            self.in_use += 1;
                        }
                    }
                    self.state = State::MapBytes { range: range + 1 };
                }
                State::Counts => {
                    if !self.fill(input, at, 18) {
                        return Ok(Status::NeedsInput);
                    }
                    let [tables, ..] = self.take(3).to_le_bytes();
                    if !(2..=6).contains(&tables) {
                        return Err(Why::Tables { tables });
                    }
                    self.tables = tables;
                    self.mark = self.bit;
                    let [_, _, _, _, _, _, high, low] = self.take(15).to_be_bytes();
                    self.selectors_sent = u16::from_be_bytes([high, low]);
                    if self.selectors_sent == 0 {
                        return Err(Why::NoSelectors);
                    }
                    self.make_room()?;
                    self.selector_mtf = [0, 1, 2, 3, 4, 5];
                    self.state = State::Selector { index: 0, mtf: 0 };
                }
                State::Selector { index, mtf } => {
                    // Bounded: a selector's unary code is at most `tables` bits.
                    self.mark = self.bit.saturating_sub(u64::from(mtf));
                    let mut mtf = mtf;
                    loop {
                        if !self.fill(input, at, 1) {
                            self.state = State::Selector { index, mtf };
                            return Ok(Status::NeedsInput);
                        }
                        if self.take(1) == 0 {
                            break;
                        }
                        mtf += 1;
                        if mtf >= self.tables {
                            return Err(Why::Selector { selector: index, tables: self.tables });
                        }
                    }
                    let bad = Why::Selector { selector: index, tables: self.tables };
                    let moved = self.selector_mtf.get_mut(..=usize::from(mtf)).ok_or(bad)?;
                    moved.rotate_right(1);
                    if index < MAX_SELECTORS {
                        let slot = self.selectors.get_mut(usize::from(index)).ok_or(bad)?;
                        *slot = *moved.first().ok_or(bad)?;
                    }
                    self.state = match index + 1 {
                        next if next == self.selectors_sent => State::TableStart { table: 0 },
                        next => State::Selector { index: next, mtf: 0 },
                    };
                }
                State::TableStart { table } => {
                    if !self.fill(input, at, 5) {
                        return Ok(Status::NeedsInput);
                    }
                    let mark = self.table_bits.get_mut(usize::from(table)).ok_or(Why::BadCode { table })?;
                    *mark = self.bit;
                    let [length, ..] = self.take(5).to_le_bytes();
                    if !(1..=MAX_LEN).contains(&length) {
                        return Err(Why::CodeLength { table, symbol: 0, length });
                    }
                    self.state = State::TableLength { table, symbol: 0, length };
                }
                State::TableLength { table, symbol, length } => {
                    let alpha = self.in_use + 2;
                    let (mut symbol, mut length) = (symbol, length);
                    // Bounded by the input: each pass takes one or two bits.
                    while symbol < alpha {
                        if !(1..=MAX_LEN).contains(&length) {
                            return Err(Why::CodeLength { table, symbol, length });
                        }
                        // Two bits at hand: a valid stream has at least 80 more after any table.
                        if !self.fill(input, at, 2) {
                            self.state = State::TableLength { table, symbol, length };
                            return Ok(Status::NeedsInput);
                        }
                        self.mark = self.bit;
                        match self.peek(2) {
                            0b00 | 0b01 => {
                                self.skip(1);
                                let slot = self.lens.get_mut(usize::from(symbol)).ok_or(Why::BadCode { table })?;
                                *slot = length;
                                symbol += 1;
                            }
                            0b10 => {
                                self.skip(2);
                                length += 1;
                            }
                            _ => {
                                self.skip(2);
                                length -= 1;
                            }
                        }
                    }
                    let lens = self.lens.get(..usize::from(alpha)).ok_or(Why::BadCode { table })?;
                    let built = self.huffman.get_mut(usize::from(table)).ok_or(Why::BadCode { table })?;
                    built.build(lens);
                    self.state = match table + 1 {
                        next if next < self.tables => State::TableStart { table: next },
                        _ => {
                            self.start_symbols();
                            State::Symbols
                        }
                    };
                }
                State::Symbols => {
                    if !self.symbols(input, at)? {
                        return Ok(Status::NeedsInput);
                    }
                    self.start_output()?;
                    self.state = State::Output;
                }
                State::Output => {
                    if !self.output(output, produced)? {
                        return Ok(Status::OutputFull);
                    }
                    let computed = self.crc.finish();
                    if computed != self.stored_crc && !self.plant.has(Bzip2Plant::BlockCrcUnchecked) {
                        self.mark = self.stored_crc_bit;
                        return Err(Why::BlockCrc { stored: self.stored_crc, computed });
                    }
                    self.stream_crc = combine(self.stream_crc, computed);
                    self.block = self.block.saturating_add(1);
                    self.state = State::BlockMagic;
                }
                State::StreamCrc => {
                    if !self.fill(input, at, 32) {
                        return Ok(Status::NeedsInput);
                    }
                    let stored = self.take32();
                    if stored != self.stream_crc {
                        return Err(Why::StreamCrc { stored, computed: self.stream_crc });
                    }
                    // The padding to a byte: fewer than 8 bits, as nothing past the CRC's last
                    // byte was taken.
                    let padding = self.nbits;
                    self.skip(padding);
                    self.stream = self.stream.saturating_add(1);
                    self.block = 0;
                    self.state = State::Between;
                }
            }
        }
    }

    /// The next `n` (at most 32, at hand) bits as a `u32`.
    fn take32_low(&mut self, n: u32) -> u32 {
        let [_, _, _, _, a, b, c, d] = self.take(n).to_be_bytes();
        u32::from_be_bytes([a, b, c, d])
    }

    /// The next 16 bits as a `u16`.
    fn take16(&mut self) -> u16 {
        let [_, _, _, _, _, _, a, b] = self.take(16).to_be_bytes();
        u16::from_be_bytes([a, b])
    }

    /// Every four literal bytes can require one extra RLE1 count, even for a zero count.
    /// Thus a valid block can use at most five words per four remaining output bytes.
    fn make_room(&mut self) -> Result<(), Why> {
        let remaining = self.limits.most_out.saturating_sub(self.out_total);
        let mut words = u64::from(self.block_max);
        if !self.plant.has(Bzip2Plant::OutputUnbounded) {
            let budget = remaining.saturating_add(remaining / 4);
            // append uses the accessible prefix as its budget, including on reused blocks.
            // A budget wider than usize already covers every possible slot.
            if let Ok(limit) = usize::try_from(budget) {
                self.tt.truncate(limit);
            }
            words = words.min(budget);
        }
        let Ok(need) = usize::try_from(words) else {
            return Err(Why::BlockOver { most: self.block_max, run: 1 });
        };
        let storage = Erased::new(&self.storage);
        with alloc = storage.handle() {
            if self.tt.len() < need {
                self.tt.try_reserve_exact(need - self.tt.len()).map_err(Why::Alloc)?;
                self.tt.resize(need, 0);
            }
            let selectors = usize::from(MAX_SELECTORS);
            if self.selectors.len() < selectors {
                self.selectors.try_reserve_exact(selectors - self.selectors.len()).map_err(Why::Alloc)?;
                self.selectors.resize(selectors, 0);
            }
            if self.huffman.len() < MAX_TABLES {
                self.huffman.try_reserve_exact(MAX_TABLES - self.huffman.len()).map_err(Why::Alloc)?;
                // Bounded: six tables, each pushed into the room just reserved.
                while self.huffman.len() < MAX_TABLES {
                    self.huffman.push(Table::EMPTY);
                }
            }
        }
        Ok(())
    }

    fn start_symbols(&mut self) {
        // The list starts as the bytes in use, in order: index `i` is `seq_to_byte[i]`.
        for (slot, index) in self.mtf.iter_mut().zip(0u8..=255) {
            *slot = index;
        }
        self.counts = [0; 256];
        self.nblock = 0;
        self.run = 0;
        self.run_weight = 1;
        self.group = 0;
        self.group_left = 0;
    }

    /// The block's symbols into `tt`, until its end (`true`) or the input's (`false`). Bounded:
    /// each pass takes a code (at least one bit); a block has at most 50 symbols per kept
    /// selector, and each symbol adds to the block, whose size is checked, or to a run, whose
    /// sum is checked against it too.
    fn symbols(&mut self, input: &[u8], at: &mut usize) -> Result<bool, Why> {
        let end = self.in_use + 1;
        loop {
            self.mark = self.bit;
            if self.group_left == 0 {
                let kept = self.selectors_sent.min(MAX_SELECTORS);
                let short = Why::SelectorsShort { group: u32::from(self.group), selectors: kept };
                if self.group >= kept {
                    return Err(short);
                }
                let table = *self.selectors.get(usize::from(self.group)).ok_or(short)?;
                if table >= self.tables {
                    return Err(Why::Selector { selector: self.group, tables: self.tables });
                }
                if self.huffman.get(usize::from(table)).ok_or(Why::BadCode { table })?.oversubscribed {
                    self.mark = *self.table_bits.get(usize::from(table)).ok_or(Why::BadCode { table })?;
                    return Err(Why::Oversubscribed { table });
                }
                self.table = table;
                self.group += 1;
                self.group_left = GROUP;
            }
            if !self.fill(input, at, u32::from(MAX_LEN)) {
                return Ok(false);
            }
            let [a, b, c, d, _, _, _, _] = self.peek(u32::from(MAX_LEN)).to_le_bytes();
            let next = u32::from_le_bytes([a, b, c, d]);
            let table = self.table;
            let Some((symbol, len)) = self.huffman.get(usize::from(table)).and_then(|t| t.decode(next)) else {
                return Err(Why::BadCode { table });
            };
            if symbol > end || !(1..=u32::from(MAX_LEN)).contains(&len) {
                return Err(Why::BadCode { table });
            }
            self.skip(len);
            self.group_left -= 1;
            if symbol <= 1 {
                // RUNA adds the weight, RUNB twice it. Refuse an oversized run before
                // doubling its weight, even if the next code ends the block.
                let overflow = Why::BlockOver { most: self.block_max, run: u32::MAX };
                let add = self.run_weight.checked_mul(u32::from(symbol) + 1).ok_or(overflow)?;
                self.run = self.run.checked_add(add).ok_or(overflow)?;
                if self.run > self.block_max.checked_sub(self.nblock).ok_or(overflow)? {
                    return Err(Why::BlockOver { most: self.block_max, run: self.run });
                }
                self.run_weight = self.run_weight.checked_mul(2).ok_or(overflow)?;
                continue;
            }
            if self.run > 0 {
                let front = *self.mtf.first().ok_or(Why::BadCode { table })?;
                self.append(front, self.run)?;
                self.run = 0;
                self.run_weight = 1;
            }
            if symbol == end {
                return Ok(true);
            }
            // A move-to-front index, 1 to `in_use - 1` (the alphabet's codes stop at `end`).
            let index = usize::from(symbol - 1);
            let moved = self.mtf.get_mut(..=index).ok_or(Why::BadCode { table })?;
            let front = *moved.last().ok_or(Why::BadCode { table })?;
            if !(index == 1 && self.plant.has(Bzip2Plant::MtfOneKept)) {
                moved.rotate_right(1);
            }
            self.append(front, 1)?;
        }
    }

    /// A literal or a complete RUNA/RUNB run. Only the output budget can make the
    /// allocated prefix shorter than a legal block.
    fn append(&mut self, front: u8, run: u32) -> Result<(), Why> {
        let bad = Why::BadCode { table: self.table };
        if u16::from(front) >= self.in_use {
            return Err(bad);
        }
        let byte = *self.seq_to_byte.get(usize::from(front)).ok_or(bad)?;
        let over = Why::BlockOver { most: self.block_max, run };
        let end = self.nblock.checked_add(run).ok_or(over)?;
        if end > self.block_max {
            return Err(over);
        }
        let Ok(start) = usize::try_from(self.nblock) else { return Err(over) };
        let Ok(stop) = usize::try_from(end) else { return Err(over) };
        let slots = self.tt.get_mut(start..stop).ok_or(Why::OutputOver { most: self.limits.most_out })?;
        slots.fill(u32::from(byte));
        // Each count is at most the total, bounded above by block_max.
        *self.counts.get_mut(usize::from(byte)).ok_or(bad)? += run;
        self.nblock = end;
        Ok(())
    }

    /// The inverse transform's links: each byte's position in sorted order holds, above its own
    /// byte, the position of the byte after it.
    fn start_output(&mut self) -> Result<(), Why> {
        let len = self.nblock;
        if self.orig_ptr >= len {
            self.mark = self.stored_crc_bit.saturating_add(33);
            return Err(Why::OrigPtr { orig_ptr: self.orig_ptr, len });
        }
        // Where each byte's run starts in sorted order: the counts of the bytes below it.
        let mut next = [0u32; 256];
        let mut sum = 0u32;
        for (slot, &count) in next.iter_mut().zip(self.counts.iter()) {
            *slot = sum;
            sum += count;
        }
        // Bounded: one pass over the block's `len` bytes.
        for i in 0..len {
            let bad = Why::Link { pos: i, len };
            let Ok(index) = usize::try_from(i) else { return Err(bad) };
            let [byte, ..] = self.tt.get(index).ok_or(bad)?.to_le_bytes();
            let slot = next.get_mut(usize::from(byte)).ok_or(bad)?;
            let pos = *slot;
            *slot += 1;
            if pos >= len {
                return Err(Why::Link { pos, len });
            }
            let bad = Why::Link { pos, len };
            let Ok(index) = usize::try_from(pos) else { return Err(bad) };
            let link = self.tt.get_mut(index).ok_or(bad)?;
            *link |= i << 8;
        }
        let bad = Why::Link { pos: self.orig_ptr, len };
        let Ok(index) = usize::try_from(self.orig_ptr) else { return Err(bad) };
        let start = *self.tt.get(index).ok_or(bad)?;
        self.t_pos = start >> 8;
        self.left = len;
        self.last = NO_BYTE;
        self.same = 0;
        self.copies = 0;
        self.crc = Crc32Msb::new();
        Ok(())
    }

    /// The block's bytes into `output`, the first run-length code undone, until the block is
    /// all out (`true`) or the output is full (`false`). Bounded: each pass writes a byte or
    /// takes one of the block's `left`.
    fn output(&mut self, output: &mut [u8], produced: &mut usize) -> Result<bool, Why> {
        loop {
            if self.copies > 0 {
                let byte = self.copy_byte;
                if !self.put(byte, output, produced)? {
                    return Ok(false);
                }
                self.copies -= 1;
                continue;
            }
            if self.left == 0 {
                if self.same == 4 {
                    return Err(Why::RunWithoutCount);
                }
                return Ok(true);
            }
            let len = self.nblock;
            let bad = Why::Link { pos: self.t_pos, len };
            if self.t_pos >= len {
                return Err(bad);
            }
            let Ok(index) = usize::try_from(self.t_pos) else { return Err(bad) };
            let entry = *self.tt.get(index).ok_or(bad)?;
            let [byte, ..] = entry.to_le_bytes();
            // A count takes no room. Commit a literal's link only after the byte fits.
            if self.same != 4 && !self.put(byte, output, produced)? {
                return Ok(false);
            }
            self.t_pos = entry >> 8;
            self.left -= 1;
            if self.same == 4 {
                self.copies = byte;
                let [last, ..] = self.last.to_le_bytes();
                self.copy_byte = last;
                self.same = 0;
                self.last = NO_BYTE;
                continue;
            }
            if u16::from(byte) == self.last {
                self.same += 1;
            } else {
                self.last = u16::from(byte);
                self.same = 1;
            }
        }
    }

    /// One byte out, counted against the limit and the block's CRC; `false` when the output is
    /// full.
    #[inline]
    fn put(&mut self, byte: u8, output: &mut [u8], produced: &mut usize) -> Result<bool, Why> {
        // OutputFull promises that more room would help. A spent budget cannot grow.
        if self.out_total == u64::MAX
            || (self.out_total >= self.limits.most_out && !self.plant.has(Bzip2Plant::OutputUnbounded))
        {
            return Err(Why::OutputOver { most: self.limits.most_out });
        }
        let Some(slot) = output.get_mut(*produced) else {
            return Ok(false);
        };
        *slot = byte;
        *produced += 1;
        self.out_total += 1;
        self.crc.byte(byte);
        Ok(true)
    }
}
