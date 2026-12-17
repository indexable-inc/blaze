//! A bzip2 ENCODER for tests only (the `testing` feature, and this crate's own tests): it makes
//! valid streams from any bytes, so the decoder can be round-tripped over random inputs, and
//! streams with one planted fault ([`Fault`]), so each of the decoder's refusals is reached.
//!
//! It is written for being right, not fast or small: the transform is a prefix-doubling sort of
//! the block's rotations, every table is a plain Huffman code of its groups' symbol counts
//! (lengths up to 20, halving the counts until they fit), selectors are drawn from a seed so
//! that every table is used. It and the decoder were written together from the format: where
//! both misread it the same way, a round trip still passes. What closes that gap is the
//! decoder reading streams bzip2 itself wrote (the tests' `vectors/`, bzip2 1.0.8) and the real
//! pinned archive.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, Vec, cap};

use crate::{
    crc::{Crc32Msb, combine},
    decode::{BLOCK_MAGIC, END_MAGIC, GROUP, LEVEL_BYTES},
    huffman::MAX_LEN,
};

/// One fault planted in the stream (in its first block where it is a block's); `None` and the
/// two marked "valid" make streams the decoder must read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    None,
    /// The stream's magic is `BZx`.
    Magic,
    /// The level byte is this one.
    Level(u8),
    /// The first block's magic has one bit flipped.
    BlockMagic,
    /// The randomised bit is set.
    Randomised,
    /// The symbol map is empty.
    NoSymbols,
    /// The number of tables sent is this one.
    Tables(u8),
    /// No selectors are sent.
    NoSelectors,
    /// The first selector names a table past the last.
    SelectorIndex,
    /// The first table's starting length is this one.
    StartLength(u8),
    /// The table of the first group gives every symbol a code of length 1.
    Oversubscribed,
    /// The table of the first group is incomplete, and the first symbol is one of its unused codes.
    BadCode,
    /// Valid: the last table is incomplete (one length made one longer) and still used.
    IncompleteTable,
    /// One selector fewer than the groups.
    SelectorsShort,
    /// Valid: this many more selectors than groups are sent (at most 32,767 in all).
    ExtraSelectors(u16),
    /// A run of RUNB symbols longer than the block, before its end.
    RunPastBlock,
    /// The original pointer is the block's length.
    OrigPtr,
    /// The block ends on four equal bytes without their count (the input must end in a run).
    RunWithoutCount,
    /// The first block's CRC has one bit flipped.
    BlockCrc,
    /// The stream's CRC has one bit flipped.
    StreamCrc,
}

/// What [`encode_in`] makes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EncodeOpts {
    /// 1 to 9: blocks of `level * 100,000 - 19` bytes of the first run-length code, as bzip2's.
    pub level: u8,
    /// 2 to 6 Huffman tables per block.
    pub tables: u8,
    /// Which table each group uses.
    pub seed: u64,
    pub fault: Fault,
}

/// Bits out, MSB first.
struct Bits<'a, A: Allocator> {
    out: &'a mut Vec<u8, A>,
    acc: u64,
    n: u32,
}

impl<A: Allocator> Bits<'_, A> {
    /// The low `bits` (at most 48) of `value`.
    fn put(&mut self, value: u64, bits: u32) -> Result<(), AllocFailure> {
        let mask = (1u64 << bits) - 1;
        self.acc = (self.acc << bits) | (value & mask);
        self.n += bits;
        // Bounded: at most seven bytes a call.
        while self.n >= 8 {
            self.n -= 8;
            let [byte, ..] = (self.acc >> self.n).to_le_bytes();
            self.out.try_push(byte).map_err(|r| r.why)?;
        }
        Ok(())
    }

    /// The last byte padded with zeros.
    fn flush(&mut self) -> Result<(), AllocFailure> {
        if self.n > 0 {
            let pad = 8 - self.n;
            self.put(0, pad)?;
        }
        Ok(())
    }
}

/// Scratch stays paired with its grant through every encoder error.
fn scratch<'a, T>(
    capacity: usize,
    storage: Alloc<'a>,
) -> Result<LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a>, AllocFailure> {
    with alloc = storage {
        Ok(LinearGuard::new(cap::Vec::<T>::try_with_capacity(capacity)?, move |v| v.drop_with(storage)))
    }
}

/// SplitMix64's step: the selectors' draw.
fn mix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn capacity(what: &'static str, len: usize) -> AllocFailure {
    AllocFailure::CapacityOverflow { what, len, additional: 1 }
}

/// `data` as one bzip2 stream with `opts`, in `alloc`.
pub fn encode_in<A: Allocator + Clone>(data: &[u8], opts: EncodeOpts, alloc: A) -> Result<Vec<u8, A>, AllocFailure> {
    let mut out = Vec::new_in(alloc.clone());
    let storage = Erased::new(alloc);
    with alloc = storage.handle() {
        encode_blocks(&mut Bits { out: &mut out, acc: 0, n: 0 }, data, opts)?;
    }
    Ok(out)
}

fn encode_blocks<A: Allocator>(bits: &mut Bits<'_, A>, data: &[u8], opts: EncodeOpts) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    let level = opts.level.clamp(1, 9);
    let magic = if opts.fault == Fault::Magic { *b"BZx" } else { *b"BZh" };
    let level_byte = if let Fault::Level(byte) = opts.fault { byte } else { b'0' + level };
    for byte in magic {
        bits.put(u64::from(byte), 8)?;
    }
    bits.put(u64::from(level_byte), 8)?;
    let Ok(cap) = usize::try_from(u32::from(level) * LEVEL_BYTES - 19) else {
        return Err(capacity("bzip2 block", usize::MAX));
    };
    let mut block = scratch(cap.min(data.len()), alloc)?;
    let mut stream_crc = 0u32;
    let mut first = true;
    let mut at = 0usize;
    let mut crc = Crc32Msb::new();
    let mut last_was_run = false;
    // Bounded: each pass takes at least one byte of `data`.
    while let Some(&byte) = data.get(at) {
        let mut run = 1usize;
        while run < 259 && data.get(at + run) == Some(&byte) {
            run += 1;
        }
        // A run of 4..=259 takes a count byte of 0..=255.
        let Ok(count) = u8::try_from(run.saturating_sub(4)) else { return Err(capacity("bzip2 run", run)) };
        let (four, one) = ([byte, byte, byte, byte, count], [byte]);
        let chunk: &[u8] = if run >= 4 { &four } else { &one };
        let taken = if run >= 4 { run } else { 1 };
        if block.len() + chunk.len() > cap {
            let block_crc = crc.finish();
            write_block(bits, &block, block_crc, first, last_was_run, opts)?;
            stream_crc = combine(stream_crc, block_crc);
            first = false;
            block.clear();
            crc = Crc32Msb::new();
        }
        block.try_extend_from_slice(chunk)?;
        last_was_run = run >= 4;
        for _ in 0..taken {
            crc.byte(byte);
        }
        at += taken;
    }
    if !block.is_empty() {
        let block_crc = crc.finish();
        write_block(bits, &block, block_crc, first, last_was_run, opts)?;
        stream_crc = combine(stream_crc, block_crc);
    }
    bits.put(END_MAGIC, 48)?;
    let stored = if opts.fault == Fault::StreamCrc { stream_crc ^ 1 } else { stream_crc };
    bits.put(u64::from(stored), 32)?;
    bits.flush()
}

/// The cyclic rotations of `s` sorted (prefix doubling): the last column and the row of the
/// rotation that starts at 0.
fn bwt(s: &[u8], last: &mut cap::Vec<u8>) -> Result<u32, AllocFailure> using alloc: Alloc<'_> {
    let n = s.len();
    let mut rows = scratch::<u32>(n, alloc)?;
    let mut rank = scratch::<u32>(n, alloc)?;
    for (i, &byte) in (0u32..).zip(s.iter()) {
        rows.try_extend_from_slice(&[i])?;
        rank.try_extend_from_slice(&[u32::from(byte)])?;
    }
    let mut next = scratch(n, alloc)?;
    next.try_resize(n, 0u32)?;
    let overflow = capacity("bzip2 rotation", n);
    let mut k = 1usize;
    // Bounded: k doubles until it covers the block, at most 21 rounds.
    while n > 1 {
        // A missing rank sorts first and is refused when assigning the new ranks.
        let key = |i: u32| -> Option<u64> {
            let Ok(i) = usize::try_from(i) else { return None };
            let second = (i + k) % n;
            Some((u64::from(*rank.get(i)?) << 32) | u64::from(*rank.get(second)?))
        };
        rows.sort_unstable_by_key(|&i| key(i));
        let mut r = 0u32;
        let mut previous = None;
        for &row in rows.iter() {
            let current = key(row).ok_or(overflow)?;
            if let Some(prev) = previous {
                if current != prev {
                    r += 1;
                }
            }
            previous = Some(current);
            let Ok(i) = usize::try_from(row) else { return Err(overflow) };
            *next.get_mut(i).ok_or(overflow)? = r;
        }
        core::mem::swap(&mut rank, &mut next);
        let Ok(rank_index) = usize::try_from(r) else { return Err(overflow) };
        if rank_index + 1 == n || 2 * k >= n {
            break;
        }
        k *= 2;
    }
    let mut orig = 0u32;
    for (j, &row) in (0u32..).zip(rows.iter()) {
        if row == 0 {
            orig = j;
        }
        let Ok(index) = usize::try_from(row) else { return Err(overflow) };
        let before = (index + n - 1) % n;
        last.try_extend_from_slice(&[*s.get(before).ok_or(overflow)?])?;
    }
    Ok(orig)
}

/// Huffman lengths (at most 20) for `freq`, every symbol given a code.
fn lengths(freq: &[u32], lens: &mut [u8]) -> Result<(), AllocFailure> {
    let n = freq.len();
    let mut weight = [0u64; 2 * 258];
    let overflow = capacity("bzip2 Huffman tree", n);
    for (w, &f) in weight.iter_mut().zip(freq) {
        *w = u64::from(f.max(1));
    }
    // At most 20 halvings bring every weight to 1 or 2, whose tree is at most 9 deep.
    for _ in 0..32 {
        let mut parent = [usize::MAX; 2 * 258];
        // Each join retires two roots and adds one, leaving a single root after n - 1 joins.
        for node in n..n + n.saturating_sub(1) {
            let mut a = (u64::MAX, usize::MAX);
            let mut b = a;
            for (i, (&w, &p)) in weight.iter().zip(&parent).take(node).enumerate() {
                if p == usize::MAX {
                    if w < a.0 {
                        b = a;
                        a = (w, i);
                    } else if w < b.0 {
                        b = (w, i);
                    }
                }
            }
            *parent.get_mut(a.1).ok_or(overflow)? = node;
            *parent.get_mut(b.1).ok_or(overflow)? = node;
            *weight.get_mut(node).ok_or(overflow)? = a.0 + b.0;
        }
        let mut deepest = 0u8;
        for (i, len) in lens.iter_mut().enumerate() {
            let mut depth = 0u8;
            let mut at = i;
            loop {
                let p = *parent.get(at).ok_or(overflow)?;
                if p == usize::MAX {
                    break;
                }
                at = p;
                depth += 1;
            }
            *len = depth;
            deepest = deepest.max(depth);
        }
        if deepest <= MAX_LEN {
            return Ok(());
        }
        for w in weight.iter_mut().take(n) {
            *w = 1 + *w / 2;
        }
    }
    Err(overflow)
}

/// Canonical codes of `lens`: by length, then symbol, as the decoder assigns them. Returns the
/// code after the last one of the longest length: for an incomplete code, a pattern of that
/// length that is no code (nor a code's prefix, nor prefixed by one).
fn codes(lens: &[u8], codes: &mut [u32]) -> u32 {
    let longest = lens.iter().copied().fold(0, u8::max);
    let mut code = 0u32;
    for len in 1..=longest {
        for (slot, &l) in codes.iter_mut().zip(lens) {
            if l == len {
                *slot = code;
                code += 1;
            }
        }
        if len < longest {
            code <<= 1;
        }
    }
    code
}

/// One block of first-run-length-coded bytes, its CRC (of the original bytes) given.
fn write_block<A: Allocator>(
    bits: &mut Bits<'_, A>,
    block: &[u8],
    block_crc: u32,
    first: bool,
    ends_in_run: bool,
    opts: EncodeOpts,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let fault = if first { opts.fault } else { Fault::None };
    let block = if fault == Fault::RunWithoutCount && ends_in_run {
        // Drop the count of the last run.
        block.split_last().ok_or(capacity("bzip2 run count", block.len()))?.1
    } else {
        block
    };
    let mut last = scratch(block.len(), alloc)?;
    let orig = bwt(block, &mut last)?;

    // The map and the move-to-front code with RUNA/RUNB runs.
    let alphabet_overflow = capacity("bzip2 alphabet", 256);
    let mut used = [false; 256];
    for &byte in last.iter() {
        *used.get_mut(usize::from(byte)).ok_or(alphabet_overflow)? = true;
    }
    let mut seq_of = [0u16; 256];
    let mut in_use = 0u16;
    for (seq, &u) in seq_of.iter_mut().zip(&used) {
        if u {
            *seq = in_use;
            in_use += 1;
        }
    }
    let end = in_use + 1;
    let alpha = usize::from(in_use) + 2;
    let mut mtf: [u16; 256] = [0; 256];
    for (i, slot) in (0u16..).zip(mtf.iter_mut()) {
        *slot = i;
    }
    let mut symbols = scratch::<u16>(last.len() + 2, alloc)?;
    let mut zeros = 0u32;
    let runs = |zeros: &mut u32, symbols: &mut cap::Vec<u16>| -> Result<(), AllocFailure> {
        // Bijective base 2, least digit first: RUNA is 1, RUNB is 2.
        while *zeros > 0 {
            *zeros -= 1;
            symbols.try_extend_from_slice(&[u16::from(*zeros & 1 == 1)])?;
            *zeros >>= 1;
        }
        Ok(())
    };
    for &byte in last.iter() {
        let seq = *seq_of.get(usize::from(byte)).ok_or(alphabet_overflow)?;
        let pos = mtf.iter().position(|&s| s == seq).ok_or(alphabet_overflow)?;
        if pos == 0 {
            zeros += 1;
            continue;
        }
        runs(&mut zeros, &mut symbols)?;
        mtf.get_mut(..=pos).ok_or(alphabet_overflow)?.rotate_right(1);
        let Ok(symbol) = u16::try_from(pos + 1) else { return Err(alphabet_overflow) };
        symbols.try_extend_from_slice(&[symbol])?;
    }
    runs(&mut zeros, &mut symbols)?;
    if fault == Fault::RunPastBlock {
        // 20 RUNB symbols: a run of 2 * (2^20 - 1) bytes, past any block.
        for _ in 0..20 {
            symbols.try_extend_from_slice(&[1])?;
        }
    }
    symbols.try_extend_from_slice(&[end])?;

    // Selectors, one per group of 50, drawn from the seed; the tables from their groups' counts.
    let table_count = opts.tables.clamp(2, 6);
    let tables = usize::from(table_count);
    let table_overflow = capacity("bzip2 Huffman tables", tables);
    let group_size = usize::from(GROUP);
    let groups = symbols.chunks(group_size).len();
    let selector_overflow = capacity("bzip2 selectors", groups);
    let mut selectors = scratch::<u8>(groups, alloc)?;
    let mut freq = [[0u32; 258]; 6];
    for (g, piece) in (0u64..).zip(symbols.chunks(group_size)) {
        let table = if g == 0 && matches!(fault, Fault::Oversubscribed | Fault::BadCode) {
            0
        } else if g == 0 && fault == Fault::IncompleteTable {
            table_count - 1
        } else {
            let Ok(table) = u8::try_from(mix(opts.seed ^ g) % u64::from(table_count)) else {
                return Err(table_overflow);
            };
            table
        };
        selectors.try_extend_from_slice(&[table])?;
        let counts = freq.get_mut(usize::from(table)).ok_or(table_overflow)?;
        for &s in piece {
            *counts.get_mut(usize::from(s)).ok_or(alphabet_overflow)? += 1;
        }
    }
    let mut lens = [[0u8; 258]; 6];
    let mut code = [[0u32; 258]; 6];
    let mut unused = [0u32; 6];
    let outputs = lens.iter_mut().zip(&mut code).zip(&mut unused);
    for (t, (counts, ((lengths_out, codes_out), after))) in freq.iter().zip(outputs).take(tables).enumerate() {
        let counts = counts.get(..alpha).ok_or(alphabet_overflow)?;
        let lengths_out = lengths_out.get_mut(..alpha).ok_or(alphabet_overflow)?;
        let codes_out = codes_out.get_mut(..alpha).ok_or(alphabet_overflow)?;
        lengths(counts, lengths_out)?;
        let incomplete = (fault == Fault::BadCode && t == 0) || (fault == Fault::IncompleteTable && t == tables - 1);
        if incomplete {
            *lengths_out.iter_mut().find(|l| **l < MAX_LEN).ok_or(table_overflow)? += 1;
        }
        if fault == Fault::Oversubscribed && t == 0 {
            lengths_out.fill(1);
        }
        *after = codes(lengths_out, codes_out);
    }

    // The header.
    let magic = if fault == Fault::BlockMagic { BLOCK_MAGIC ^ 1 } else { BLOCK_MAGIC };
    bits.put(magic, 48)?;
    let stored_crc = if fault == Fault::BlockCrc { block_crc ^ 0x8000_0000 } else { block_crc };
    bits.put(u64::from(stored_crc), 32)?;
    bits.put(u64::from(fault == Fault::Randomised), 1)?;
    let orig = if fault == Fault::OrigPtr {
        let Ok(ptr) = u32::try_from(last.len()) else {
            return Err(capacity("bzip2 original pointer", last.len()));
        };
        ptr
    } else {
        orig
    };
    bits.put(u64::from(orig), 24)?;
    if fault == Fault::NoSymbols {
        bits.put(0, 16)?;
        return Ok(());
    }
    let mut ranges = 0u64;
    let mut words = [0u64; 16];
    for (word, range) in words.iter_mut().zip(used.chunks_exact(16)) {
        *word = range.iter().fold(0u64, |acc, &present| (acc << 1) | u64::from(present));
        ranges = (ranges << 1) | u64::from(*word != 0);
    }
    bits.put(ranges, 16)?;
    for word in words {
        if word != 0 {
            bits.put(word, 16)?;
        }
    }
    if let Fault::Tables(n) = fault {
        bits.put(u64::from(n), 3)?;
        return Ok(());
    }
    bits.put(u64::from(table_count), 3)?;
    let sent_selectors = if fault == Fault::NoSelectors {
        0
    } else if fault == Fault::SelectorsShort {
        groups - 1
    } else if let Fault::ExtraSelectors(more) = fault {
        groups.saturating_add(usize::from(more)).min(32_767)
    } else {
        groups
    };
    let Ok(sent_count) = u64::try_from(sent_selectors) else { return Err(selector_overflow) };
    bits.put(sent_count, 15)?;
    if sent_selectors == 0 {
        return Ok(());
    }
    let mut order: [u8; 6] = [0, 1, 2, 3, 4, 5];
    // Selectors past the groups repeat table 0.
    let sent = selectors.iter().copied().chain(core::iter::repeat(0)).take(sent_selectors);
    for (i, table) in sent.enumerate() {
        let pos = order.iter().position(|&t| t == table).ok_or(table_overflow)?;
        let ones = if i == 0 && fault == Fault::SelectorIndex { tables } else { pos };
        for _ in 0..ones {
            bits.put(1, 1)?;
        }
        bits.put(0, 1)?;
        order.get_mut(..=pos).ok_or(table_overflow)?.rotate_right(1);
    }
    for (t, row) in lens.iter().take(tables).enumerate() {
        let row = row.get(..alpha).ok_or(alphabet_overflow)?;
        let initial = *row.first().ok_or(alphabet_overflow)?;
        let mut start = initial;
        if t == 0 {
            if let Fault::StartLength(v) = fault {
                start = v;
            }
        }
        bits.put(u64::from(start), 5)?;
        if start != initial {
            return Ok(());
        }
        let mut curr = start;
        for &len in row {
            while curr < len {
                bits.put(0b10, 2)?;
                curr += 1;
            }
            while curr > len {
                bits.put(0b11, 2)?;
                curr -= 1;
            }
            bits.put(0, 1)?;
        }
    }

    // The symbols.
    for (g, (&table, piece)) in selectors.iter().zip(symbols.chunks(group_size)).enumerate() {
        let t = usize::from(table);
        let lengths = lens.get(t).ok_or(table_overflow)?;
        let codes = code.get(t).ok_or(table_overflow)?;
        for (k, &s) in piece.iter().enumerate() {
            if g == 0 && k == 0 && fault == Fault::BadCode {
                // The first unused code of the longest length.
                let longest = lengths.iter().copied().max().ok_or(alphabet_overflow)?;
                bits.put(u64::from(*unused.get(t).ok_or(table_overflow)?), u32::from(longest))?;
                bits.put(0, 20)?;
                return Ok(());
            }
            let s = usize::from(s);
            let value = *codes.get(s).ok_or(alphabet_overflow)?;
            let len = *lengths.get(s).ok_or(alphabet_overflow)?;
            bits.put(u64::from(value), u32::from(len))?;
        }
    }
    Ok(())
}
