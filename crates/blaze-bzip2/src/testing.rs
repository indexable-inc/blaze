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

use blaze_own::{AllocFailure, Vec};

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
struct Bits<A: Allocator> {
    out: Vec<u8, A>,
    acc: u64,
    n: u32,
}

impl<A: Allocator> Bits<A> {
    /// The low `bits` (at most 48) of `value`.
    fn put(&mut self, value: u64, bits: u32) -> Result<(), AllocFailure> {
        let mask = (1u64 << bits) - 1;
        self.acc = (self.acc << bits) | (value & mask);
        self.n += bits;
        // Bounded: at most seven bytes a call.
        while self.n >= 8 {
            self.n -= 8;
            let byte = (self.acc >> self.n).to_le_bytes()[0];
            self.out.try_extend_from_slice(&[byte])?;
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

/// `len` copies of `value` in `alloc`.
fn filled<T: Clone, A: Allocator>(len: usize, value: T, alloc: A) -> Result<Vec<T, A>, AllocFailure> {
    let mut v = Vec::try_with_capacity_in(len, alloc)?;
    v.resize(len, value);
    Ok(v)
}

/// SplitMix64's step: the selectors' draw.
fn mix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn index(x: u64, n: usize) -> usize {
    usize::try_from(x % u64::try_from(n.max(1)).unwrap_or(1)).unwrap_or(0)
}

/// `data` as one bzip2 stream with `opts`, in `alloc`.
pub fn encode_in<A: Allocator + Clone>(data: &[u8], opts: EncodeOpts, alloc: A) -> Result<Vec<u8, A>, AllocFailure> {
    let mut bits = Bits { out: Vec::new_in(alloc.clone()), acc: 0, n: 0 };
    let level = opts.level.clamp(1, 9);
    let magic = if opts.fault == Fault::Magic { *b"BZx" } else { *b"BZh" };
    let level_byte = if let Fault::Level(byte) = opts.fault { byte } else { b'0' + level };
    for byte in magic {
        bits.put(u64::from(byte), 8)?;
    }
    bits.put(u64::from(level_byte), 8)?;
    let cap = usize::try_from(u32::from(level) * LEVEL_BYTES - 19).unwrap_or(usize::MAX);
    let mut block = Vec::try_with_capacity_in(cap.min(data.len()), alloc.clone())?;
    let mut stream_crc = 0u32;
    let mut first = true;
    let mut at = 0usize;
    let mut crc = Crc32Msb::new();
    let mut last_was_run = false;
    // Bounded: each pass takes at least one byte of `data`.
    while at < data.len() {
        let byte = data.get(at).copied().unwrap_or(0);
        let mut run = 1usize;
        while run < 259 && data.get(at + run) == Some(&byte) {
            run += 1;
        }
        // A run of 4..=259 takes a count byte of 0..=255.
        let (four, one) = ([byte, byte, byte, byte, run.saturating_sub(4) as u8], [byte]);
        let chunk: &[u8] = if run >= 4 { &four } else { &one };
        let taken = if run >= 4 { run } else { 1 };
        if block.len() + chunk.len() > cap {
            let block_crc = crc.finish();
            write_block(&mut bits, &block, block_crc, first, last_was_run, opts, alloc.clone())?;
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
        write_block(&mut bits, &block, block_crc, first, last_was_run, opts, alloc.clone())?;
        stream_crc = combine(stream_crc, block_crc);
    }
    bits.put(END_MAGIC, 48)?;
    let stored = if opts.fault == Fault::StreamCrc { stream_crc ^ 1 } else { stream_crc };
    bits.put(u64::from(stored), 32)?;
    bits.flush()?;
    Ok(bits.out)
}

/// The cyclic rotations of `s` sorted (prefix doubling): the last column and the row of the
/// rotation that starts at 0.
fn bwt<A: Allocator + Clone>(s: &[u8], alloc: A) -> Result<(Vec<u8, A>, u32), AllocFailure> {
    let n = s.len();
    let mut rows: Vec<u32, A> = Vec::try_with_capacity_in(n, alloc.clone())?;
    let mut rank: Vec<u32, A> = Vec::try_with_capacity_in(n, alloc.clone())?;
    for (i, &byte) in (0u32..).zip(s.iter()) {
        rows.try_extend_from_slice(&[i])?;
        rank.try_extend_from_slice(&[u32::from(byte)])?;
    }
    let mut next = filled(n, 0u32, alloc.clone())?;
    let at = |i: u32| usize::try_from(i).unwrap_or(0);
    let mut k = 1usize;
    // Bounded: k doubles until it covers the block, at most 21 rounds.
    while n > 1 {
        let key = |i: u32, rank: &[u32]| -> u64 {
            let second = (at(i) + k) % n;
            (u64::from(rank.get(at(i)).copied().unwrap_or(0)) << 32) | u64::from(rank.get(second).copied().unwrap_or(0))
        };
        rows.sort_unstable_by_key(|&i| key(i, &rank));
        let mut r = 0u32;
        for j in 0..n {
            let row = rows.get(j).copied().unwrap_or(0);
            if j > 0 && key(row, &rank) != key(rows.get(j - 1).copied().unwrap_or(0), &rank) {
                r += 1;
            }
            if let Some(slot) = next.get_mut(at(row)) {
                *slot = r;
            }
        }
        core::mem::swap(&mut rank, &mut next);
        if usize::try_from(r).unwrap_or(0) + 1 == n || 2 * k >= n {
            break;
        }
        k *= 2;
    }
    let mut last = Vec::try_with_capacity_in(n, alloc)?;
    let mut orig = 0u32;
    for (j, &row) in (0u32..).zip(rows.iter()) {
        if row == 0 {
            orig = j;
        }
        let before = (at(row) + n - 1) % n;
        last.try_extend_from_slice(&[s.get(before).copied().unwrap_or(0)])?;
    }
    Ok((last, orig))
}

/// Huffman lengths (at most 20) for `freq`, every symbol given a code.
fn lengths(freq: &[u32], lens: &mut [u8]) {
    let n = freq.len();
    let mut weight = [0u64; 2 * 258];
    let mut parent = [usize::MAX; 2 * 258];
    let mut alive = [false; 2 * 258];
    for (i, &f) in freq.iter().enumerate().take(258) {
        weight[i] = u64::from(f.max(1));
    }
    // Bounded: at most 20 halvings bring every weight to 1 or 2, whose tree is at most 9 deep.
    for _ in 0..32 {
        for i in 0..n {
            alive[i] = true;
            parent[i] = usize::MAX;
        }
        let mut nodes = n;
        // Bounded: each pass joins two nodes into one, `n - 1` passes.
        loop {
            let mut a = usize::MAX;
            let mut b = usize::MAX;
            for i in 0..nodes {
                if !alive[i] {
                    continue;
                }
                if a == usize::MAX || weight[i] < weight[a] {
                    b = a;
                    a = i;
                } else if b == usize::MAX || weight[i] < weight[b] {
                    b = i;
                }
            }
            if b == usize::MAX {
                break;
            }
            weight[nodes] = weight[a] + weight[b];
            alive[nodes] = true;
            parent[nodes] = usize::MAX;
            alive[a] = false;
            alive[b] = false;
            parent[a] = nodes;
            parent[b] = nodes;
            nodes += 1;
        }
        let mut deepest = 0u8;
        for i in 0..n {
            let mut depth = 0u8;
            let mut at = i;
            while parent[at] != usize::MAX {
                at = parent[at];
                depth += 1;
            }
            lens[i] = depth;
            deepest = deepest.max(depth);
        }
        if deepest <= MAX_LEN {
            return;
        }
        for w in weight.iter_mut().take(n) {
            *w = 1 + *w / 2;
        }
    }
}

/// Canonical codes of `lens`: by length, then symbol, as the decoder assigns them. Returns the
/// code after the last one of the longest length: for an incomplete code, a pattern of that
/// length that is no code (nor a code's prefix, nor prefixed by one).
fn codes(lens: &[u8], codes: &mut [u32]) -> u32 {
    let longest = lens.iter().copied().max().unwrap_or(1);
    let mut code = 0u32;
    for len in 1..=longest {
        for (i, &l) in lens.iter().enumerate() {
            if l == len {
                codes[i] = code;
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
fn write_block<A: Allocator + Clone>(
    bits: &mut Bits<A>,
    block: &[u8],
    block_crc: u32,
    first: bool,
    ends_in_run: bool,
    opts: EncodeOpts,
    alloc: A,
) -> Result<(), AllocFailure> {
    let fault = if first { opts.fault } else { Fault::None };
    let block = if fault == Fault::RunWithoutCount && ends_in_run {
        // Drop the count of the last run.
        &block[..block.len() - 1]
    } else {
        block
    };
    let (last, orig) = bwt(block, alloc.clone())?;

    // The map and the move-to-front code with RUNA/RUNB runs.
    let mut used = [false; 256];
    for &byte in last.iter() {
        used[usize::from(byte)] = true;
    }
    let mut seq_of = [0u16; 256];
    let mut in_use = 0u16;
    for (byte, &u) in used.iter().enumerate() {
        if u {
            seq_of[byte] = in_use;
            in_use += 1;
        }
    }
    let end = in_use + 1;
    let alpha = usize::from(in_use) + 2;
    let mut mtf: [u16; 256] = [0; 256];
    for (i, slot) in (0u16..).zip(mtf.iter_mut()) {
        *slot = i;
    }
    let mut symbols: Vec<u16, A> = Vec::try_with_capacity_in(last.len() + 2, alloc.clone())?;
    let mut zeros = 0u32;
    let runs = |zeros: &mut u32, symbols: &mut Vec<u16, A>| -> Result<(), AllocFailure> {
        // Bijective base 2, least digit first: RUNA is 1, RUNB is 2.
        while *zeros > 0 {
            *zeros -= 1;
            symbols.try_extend_from_slice(&[u16::from(*zeros & 1 == 1)])?;
            *zeros >>= 1;
        }
        Ok(())
    };
    for &byte in last.iter() {
        let seq = seq_of[usize::from(byte)];
        let pos = mtf.iter().position(|&s| s == seq).unwrap_or(0);
        if pos == 0 {
            zeros += 1;
            continue;
        }
        runs(&mut zeros, &mut symbols)?;
        if let Some(moved) = mtf.get_mut(..=pos) {
            moved.rotate_right(1);
        }
        symbols.try_extend_from_slice(&[u16::try_from(pos + 1).unwrap_or(0)])?;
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
    let tables = usize::from(opts.tables.clamp(2, 6));
    let group_size = usize::from(GROUP);
    let groups = symbols.len() / group_size + usize::from(symbols.len() % group_size != 0);
    let mut selectors: Vec<u8, A> = Vec::try_with_capacity_in(groups, alloc.clone())?;
    for g in 0..groups {
        let draw = mix(opts.seed ^ u64::try_from(g).unwrap_or(0));
        let mut table = u8::try_from(index(draw, tables)).unwrap_or(0);
        if g == 0 && matches!(fault, Fault::Oversubscribed | Fault::BadCode) {
            table = 0;
        } else if g == 0 && fault == Fault::IncompleteTable {
            table = (tables - 1) as u8;
        }
        selectors.try_extend_from_slice(&[table])?;
    }
    let mut freq = [[0u32; 258]; 6];
    for (g, piece) in symbols.chunks(group_size).enumerate() {
        let t = usize::from(selectors.get(g).copied().unwrap_or(0));
        for &s in piece {
            freq[t][usize::from(s)] += 1;
        }
    }
    let mut lens = [[0u8; 258]; 6];
    let mut code = [[0u32; 258]; 6];
    let mut unused = [0u32; 6];
    for t in 0..tables {
        lengths(&freq[t][..alpha], &mut lens[t][..alpha]);
        let incomplete = (fault == Fault::BadCode && t == 0) || (fault == Fault::IncompleteTable && t == tables - 1);
        if incomplete {
            if let Some(l) = lens[t][..alpha].iter_mut().find(|l| **l < MAX_LEN) {
                *l += 1;
            }
        }
        if fault == Fault::Oversubscribed && t == 0 {
            lens[t][..alpha].fill(1);
        }
        unused[t] = codes(&lens[t][..alpha], &mut code[t][..alpha]);
    }

    // The header.
    let magic = if fault == Fault::BlockMagic { BLOCK_MAGIC ^ 1 } else { BLOCK_MAGIC };
    bits.put(magic, 48)?;
    let stored_crc = if fault == Fault::BlockCrc { block_crc ^ 0x8000_0000 } else { block_crc };
    bits.put(u64::from(stored_crc), 32)?;
    bits.put(u64::from(fault == Fault::Randomised), 1)?;
    let orig = if fault == Fault::OrigPtr { u32::try_from(last.len()).unwrap_or(u32::MAX) } else { orig };
    bits.put(u64::from(orig), 24)?;
    let mut ranges = 0u64;
    for r in 0..16 {
        if used[r * 16..r * 16 + 16].iter().any(|&u| u) {
            ranges |= 1 << (15 - r);
        }
    }
    if fault == Fault::NoSymbols {
        bits.put(0, 16)?;
        return Ok(());
    }
    bits.put(ranges, 16)?;
    for r in 0..16 {
        if ranges & (1 << (15 - r)) == 0 {
            continue;
        }
        let mut word = 0u64;
        for low in 0..16 {
            if used[r * 16 + low] {
                word |= 1 << (15 - low);
            }
        }
        bits.put(word, 16)?;
    }
    if let Fault::Tables(n) = fault {
        bits.put(u64::from(n), 3)?;
        return Ok(());
    }
    bits.put(tables as u64, 3)?;
    let sent_selectors = if fault == Fault::NoSelectors {
        0
    } else if fault == Fault::SelectorsShort {
        groups - 1
    } else if let Fault::ExtraSelectors(more) = fault {
        groups.saturating_add(usize::from(more)).min(32_767)
    } else {
        groups
    };
    bits.put(u64::try_from(sent_selectors).unwrap_or(0), 15)?;
    if sent_selectors == 0 {
        return Ok(());
    }
    let mut order: [u8; 6] = [0, 1, 2, 3, 4, 5];
    for i in 0..sent_selectors {
        // Selectors past the groups repeat table 0.
        let table = selectors.get(i).copied().unwrap_or(0);
        let pos = order.iter().position(|&t| t == table).unwrap_or(0);
        let ones = if i == 0 && fault == Fault::SelectorIndex { tables } else { pos };
        for _ in 0..ones {
            bits.put(1, 1)?;
        }
        bits.put(0, 1)?;
        if let Some(moved) = order.get_mut(..=pos) {
            moved.rotate_right(1);
        }
    }
    for t in 0..tables {
        let mut start = lens[t][0];
        if t == 0 {
            if let Fault::StartLength(v) = fault {
                start = v;
            }
        }
        bits.put(u64::from(start), 5)?;
        if start != lens[t][0] {
            return Ok(());
        }
        let mut curr = start;
        for &len in &lens[t][..alpha] {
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
    for (g, piece) in symbols.chunks(group_size).enumerate() {
        let t = usize::from(selectors.get(g).copied().unwrap_or(0));
        for (k, &s) in piece.iter().enumerate() {
            if g == 0 && k == 0 && fault == Fault::BadCode {
                // The first unused code of the longest length.
                let longest = lens[t][..alpha].iter().copied().max().unwrap_or(1);
                bits.put(u64::from(unused[t]), u32::from(longest))?;
                bits.put(0, 20)?;
                return Ok(());
            }
            let s = usize::from(s);
            bits.put(u64::from(code[t][s]), u32::from(lens[t][s]))?;
        }
    }
    Ok(())
}
