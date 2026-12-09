//! Memory-mappable run-length FM index for ordered source files. The indexed text
//! ends in one EOF symbol and reserves a distinct separator after every file.
//! BZFM01 uses little-endian fields and byte-addressed sections, so an input
//! slice can start at any address.
//!
//! The wire sections are the header, Huffman child pairs and bits, last- and
//! first-column run starts, sampled rows, packed sample values, file starts,
//! and a BLAKE3 digest of all preceding bytes. C and C_runs are derived from
//! the wavelet's leaf counts and first-column run starts.
#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::{fmt, ops::ControlFlow};

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_zir::Outline;

const MAGIC: &[u8; 6] = b"BZFM01";
const VERSION: u16 = 1;
const HEADER: usize = 28;
const DIGEST: usize = 32;
const ALPHABET: usize = 258;
const INTERNALS: usize = ALPHABET - 1;
const NODE_BYTES: usize = 4;
const STRIDE: usize = 32;
const SUPERBLOCK: usize = 512;
// This also bounds bit offsets, products and section sizes on 32-bit hosts.
const MAX_TEXT: usize = 1 << 28;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FmError {
    Allocation,
    TooLarge,
    Malformed,
}

impl fmt::Display for FmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Allocation => "cannot allocate FM index",
            Self::TooLarge => "FM index input exceeds its size limit",
            Self::Malformed => "malformed BZFM01 index",
        })
    }
}

impl core::error::Error for FmError {}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FmMatch {
    pub file_id: u32,
    pub byte_offset: u32,
}

fn read_u16(bytes: &[u8], at: usize) -> usize {
    u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap()) as usize
}

fn read_u32(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
}

fn low_mask(bits: usize) -> u64 {
    (1u64 << bits) - 1
}

fn bits_for(value: usize) -> usize {
    (usize::BITS - value.leading_zeros()) as usize
}

fn packed_get(bytes: &[u8], bit: usize, width: usize) -> usize {
    let start = bit / 8;
    let shift = bit % 8;
    let mut word = [0; 8];
    let count = (width + shift).div_ceil(8);
    word[..count].copy_from_slice(&bytes[start..start + count]);
    ((u64::from_le_bytes(word) >> shift) & low_mask(width)) as usize
}

fn packed_set(bytes: &mut [u8], bit: usize, width: usize, value: usize) {
    let word = ((value as u64) << (bit % 8)).to_le_bytes();
    let count = (width + bit % 8).div_ceil(8);
    for (byte, part) in bytes[bit / 8..][..count].iter_mut().zip(word) {
        *byte |= part;
    }
}

/// Builder over the output section itself. Blocks are densely packed, and only
/// the prefixes at nonzero 512-bit boundaries are stored.
struct RankSelectBitVec<'a> {
    bytes: &'a mut [u8],
    len: usize,
}

impl RankSelectBitVec<'_> {
    fn set(&mut self, pos: usize) {
        self.bytes[pos / 8] |= 1 << (pos % 8);
    }

    fn finish(self) {
        let data = self.len.div_ceil(8);
        let (words, prefixes) = self.bytes.split_at_mut(data);
        let mut ones = 0u32;
        for (block, prefix) in words.chunks_exact(SUPERBLOCK / 8).zip(prefixes.chunks_exact_mut(4))
        {
            ones += block
                .chunks_exact(8)
                .map(|w| u64::from_le_bytes(w.try_into().unwrap()).count_ones())
                .sum::<u32>();
            prefix.copy_from_slice(&ones.to_le_bytes());
        }
    }
}

#[derive(Clone, Copy)]
struct BitVecView<'a> {
    words: &'a [u8],
    prefixes: &'a [u8],
    len: usize,
}

impl<'a> BitVecView<'a> {
    fn size(len: usize) -> usize {
        len.div_ceil(8) + len.div_ceil(SUPERBLOCK).saturating_sub(1) * 4
    }

    fn new(bytes: &'a [u8], len: usize) -> Self {
        let (words, prefixes) = bytes.split_at(len.div_ceil(8));
        Self { words, prefixes, len }
    }

    fn word(self, pos: usize) -> u64 {
        let bytes = &self.words[pos / 8..];
        if bytes.len() >= 8 {
            u64::from_le_bytes(bytes[..8].try_into().unwrap())
        } else {
            let mut word = [0; 8];
            word[..bytes.len()].copy_from_slice(bytes);
            u64::from_le_bytes(word)
        }
    }

    fn bit(self, pos: usize) -> bool {
        self.words[pos / 8] & (1 << (pos % 8)) != 0
    }

    fn prefix(self, block: usize) -> usize {
        if block == 0 { 0 } else { read_u32(self.prefixes, (block - 1) * 4) }
    }

    fn rank1(self, pos: usize) -> usize {
        if pos == 0 {
            return 0;
        }
        let block = (pos - 1) / SUPERBLOCK;
        let mut total = self.prefix(block);
        let mut word = block * SUPERBLOCK;
        while word + 64 <= pos {
            total += self.word(word).count_ones() as usize;
            word += 64;
        }
        if word < pos {
            total += (self.word(word) & low_mask(pos - word)).count_ones() as usize;
        }
        total
    }

    fn rank0(self, pos: usize) -> usize {
        pos - self.rank1(pos)
    }

    fn select1(self, k: usize) -> usize {
        self.select(k, true)
    }

    fn select0(self, k: usize) -> usize {
        self.select(k, false)
    }

    fn select(self, mut k: usize, one: bool) -> usize {
        let mut lo = 0;
        let mut hi = self.len.div_ceil(SUPERBLOCK);
        while lo + 1 < hi {
            let mid = (lo + hi) / 2;
            let ones = self.prefix(mid);
            let count = if one { ones } else { mid * SUPERBLOCK - ones };
            if count <= k { lo = mid } else { hi = mid }
        }
        let mut pos = lo * SUPERBLOCK;
        let ones = self.prefix(lo);
        k -= if one { ones } else { pos - ones };
        while pos < self.len {
            let remaining = (self.len - pos).min(64);
            let word = self.word(pos);
            let mut hits = if one { word } else { !word };
            if remaining < 64 {
                hits &= low_mask(remaining);
            }
            let count = hits.count_ones() as usize;
            if k < count {
                for _ in 0..k {
                    hits &= hits - 1;
                }
                return pos + hits.trailing_zeros() as usize;
            }
            k -= count;
            pos += 64;
        }
        self.len
    }

    fn valid(self) -> bool {
        let used = self.len % 8;
        if used != 0 && self.words[self.words.len() - 1] >> used != 0 {
            return false;
        }
        let mut ones = 0;
        for (block, prefix) in
            self.words.chunks_exact(SUPERBLOCK / 8).zip(self.prefixes.chunks_exact(4))
        {
            ones += block.iter().map(|b| b.count_ones() as usize).sum::<usize>();
            if read_u32(prefix, 0) != ones {
                return false;
            }
        }
        true
    }
}

#[derive(Clone, Copy)]
struct EliasFano<'a> {
    high: BitVecView<'a>,
    low: &'a [u8],
    width: usize,
    universe: usize,
    count: usize,
    dense: bool,
}

impl<'a> EliasFano<'a> {
    fn layout(universe: usize, count: usize) -> (usize, usize, bool) {
        if count == 0 {
            return (0, 0, false);
        }
        let width = bits_for(universe / count) - 1;
        let high = count + ((universe - 1) >> width) + 1;
        let sparse = BitVecView::size(high) + (width * count).div_ceil(8);
        if BitVecView::size(universe) < sparse {
            return (universe, 0, true);
        }
        (high, width, false)
    }

    fn size(universe: usize, count: usize) -> usize {
        let (high, width, _) = Self::layout(universe, count);
        BitVecView::size(high) + (width * count).div_ceil(8)
    }

    fn new(bytes: &'a [u8], universe: usize, count: usize) -> Self {
        let (len, width, dense) = Self::layout(universe, count);
        let (high, low) = bytes.split_at(BitVecView::size(len));
        Self { high: BitVecView::new(high, len), low, width, universe, count, dense }
    }

    fn write(bytes: &mut [u8], universe: usize, positions: &[u32]) {
        let (len, width, dense) = Self::layout(universe, positions.len());
        let (high, low) = bytes.split_at_mut(BitVecView::size(len));
        let mut bits = RankSelectBitVec { bytes: high, len };
        for (i, &pos) in positions.iter().enumerate() {
            let pos = pos as usize;
            bits.set(if dense { pos } else { (pos >> width) + i });
            if width != 0 {
                packed_set(low, i * width, width, pos & low_mask(width) as usize);
            }
        }
        bits.finish();
    }

    fn low_at(self, i: usize) -> usize {
        if self.width == 0 { 0 } else { packed_get(self.low, i * self.width, self.width) }
    }

    fn at(self, i: usize) -> usize {
        let high = self.high.select1(i);
        if self.dense { high } else { ((high - i) << self.width) | self.low_at(i) }
    }

    /// Number of stored positions strictly before `pos`.
    fn rank(self, pos: usize) -> usize {
        if self.count == 0 || pos >= self.universe {
            return self.count;
        }
        if self.dense {
            return self.high.rank1(pos);
        }
        let bucket = pos >> self.width;
        let mut lo = if bucket == 0 { 0 } else { self.high.select0(bucket - 1) - (bucket - 1) };
        let mut hi = self.high.select0(bucket) - bucket;
        let low = pos & low_mask(self.width) as usize;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.low_at(mid) < low { lo = mid + 1 } else { hi = mid }
        }
        lo
    }

    fn predecessor(self, pos: usize) -> (usize, usize) {
        // A predecessor exists for every BWT row, and for every source match.
        let i = self.rank(pos + 1) - 1;
        (i, self.at(i))
    }

    fn valid(self) -> bool {
        if !self.high.valid() || self.high.rank1(self.high.len) != self.count {
            return false;
        }
        if self.dense || self.count == 0 {
            return true;
        }
        let mut index = 0;
        let mut previous = None;
        for pos in 0..self.high.len {
            if self.high.bit(pos) {
                let value = ((pos - index) << self.width) | self.low_at(index);
                if value >= self.universe || previous.is_some_and(|p| p >= value) {
                    return false;
                }
                previous = Some(value);
                index += 1;
            }
        }
        true
    }
}

macro_rules! scratch {
    ($alloc:expr, $ty:ty) => {
        LinearGuard::new(CompactVec::new(), move |v: CompactVec<$ty>| v.drop_with($alloc))
    };
}

fn append_zeros<'b>(
    bytes: &'b mut CompactVec<u8>,
    size: usize,
) -> Result<&'b mut [u8], FmError> using alloc: Alloc<'_> {
    let start = bytes.len();
    bytes.try_resize(start + size, 0).map_err(|_| FmError::Allocation)?;
    Ok(&mut bytes.as_mut_slice()[start..])
}

fn append(bytes: &mut CompactVec<u8>, value: &[u8]) -> Result<(), FmError>
using alloc: Alloc<'_> {
    bytes.try_extend_from_slice(value).map_err(|_| FmError::Allocation)
}

fn push<T: Copy>(values: &mut CompactVec<T>, value: T) -> Result<(), FmError>
using alloc: Alloc<'_> {
    values.try_push(value).map_err(|_| FmError::Allocation)
}

fn write_ef(bytes: &mut CompactVec<u8>, n: usize, positions: &[u32]) -> Result<(), FmError>
using alloc: Alloc<'_> {
    let section = append_zeros(bytes, EliasFano::size(n, positions.len()))?;
    EliasFano::write(section, n, positions);
    Ok(())
}

const EMPTY: u32 = u32::MAX;

fn lms(types: &[bool], pos: usize) -> bool {
    pos != 0 && types[pos] && !types[pos - 1]
}

fn bucket_cursors(text: &[u32], cursors: &mut [u32], tails: bool) {
    cursors.fill(0);
    for &sym in text {
        cursors[sym as usize] += 1;
    }
    let mut total = 0;
    for count in cursors {
        let next = total + *count;
        *count = if tails { next } else { total };
        total = next;
    }
}

fn induce(text: &[u32], types: &[bool], order: &[u32], cursors: &mut [u32], sa: &mut [u32]) {
    sa.fill(EMPTY);
    bucket_cursors(text, cursors, true);
    for &pos in order.iter().rev() {
        let cursor = &mut cursors[text[pos as usize] as usize];
        *cursor -= 1;
        sa[*cursor as usize] = pos;
    }
    bucket_cursors(text, cursors, false);
    for i in 0..sa.len() {
        let pos = sa[i];
        if pos != EMPTY && pos != 0 && !types[pos as usize - 1] {
            let prev = pos - 1;
            let cursor = &mut cursors[text[prev as usize] as usize];
            sa[*cursor as usize] = prev;
            *cursor += 1;
        }
    }
    bucket_cursors(text, cursors, true);
    for i in (0..sa.len()).rev() {
        let pos = sa[i];
        if pos != EMPTY && pos != 0 && types[pos as usize - 1] {
            let prev = pos - 1;
            let cursor = &mut cursors[text[prev as usize] as usize];
            *cursor -= 1;
            sa[*cursor as usize] = prev;
        }
    }
}

fn equal_lms(text: &[u32], types: &[bool], a: usize, b: usize) -> bool {
    for distance in 0..text.len() - a.max(b) {
        let left = a + distance;
        let right = b + distance;
        if text[left] != text[right] || types[left] != types[right] {
            return false;
        }
        if distance != 0 && (lms(types, left) || lms(types, right)) {
            return lms(types, left) && lms(types, right);
        }
    }
    // Distinct LMS substrings cannot both reach the unique EOF together.
    false
}

/// SA-IS with a unique, smallest, terminal symbol. LMS names shrink the
/// recursive problem to at most half the input. Adjacent LMS comparisons
/// visit each named substring at most twice.
fn suffix_array(text: &[u32], alphabet: usize, sa: &mut [u32]) -> Result<(), FmError>
using alloc: Alloc<'_> {
    if text.len() == 1 {
        sa[0] = 0;
        return Ok(());
    }

    let mut types = scratch!(alloc, bool);
    types.try_resize(text.len(), true).map_err(|_| FmError::Allocation)?;
    let types = types.as_mut_slice();
    for i in (0..text.len() - 1).rev() {
        types[i] = text[i] < text[i + 1] || (text[i] == text[i + 1] && types[i + 1]);
    }

    let mut cursors = scratch!(alloc, u32);
    cursors.try_resize(alphabet, 0).map_err(|_| FmError::Allocation)?;
    let mut order = scratch!(alloc, u32);
    for i in 1..text.len() {
        if lms(types, i) {
            push(&mut order, i as u32)?;
        }
    }
    induce(text, types, order.as_slice(), cursors.as_mut_slice(), sa);

    let mut names = scratch!(alloc, u32);
    names.try_resize(text.len().div_ceil(2), 0).map_err(|_| FmError::Allocation)?;
    let mut previous = None;
    let mut name = 0;
    for &pos in sa.iter() {
        if pos != EMPTY && lms(types, pos as usize) {
            let pos = pos as usize;
            if previous.is_some_and(|last| !equal_lms(text, types, last, pos)) {
                name += 1;
            }
            names.as_mut_slice()[pos / 2] = name;
            previous = Some(pos);
        }
    }
    let count = order.len();
    let mut reduced = scratch!(alloc, u32);
    for &pos in order.as_slice() {
        push(&mut reduced, names.as_slice()[pos as usize / 2])?;
    }
    let (reduced_sa, sorted) = sa[..2 * count].split_at_mut(count);
    if name as usize + 1 == count {
        for (i, &name) in reduced.as_slice().iter().enumerate() {
            reduced_sa[name as usize] = i as u32;
        }
    } else {
        suffix_array(reduced.as_slice(), name as usize + 1, reduced_sa)?;
    }
    for (out, &i) in sorted.iter_mut().zip(reduced_sa.iter()) {
        *out = order.as_slice()[i as usize];
    }
    order.as_mut_slice().copy_from_slice(sorted);
    induce(text, types, order.as_slice(), cursors.as_mut_slice(), sa);
    Ok(())
}

#[derive(Clone, Copy, Default)]
struct Node {
    left: usize,
    right: usize,
    start: usize,
}

/// Joining the two lightest trees produces the Huffman topology. The fixed
/// byte alphabet bounds the quadratic minimum selection independently of N.
fn huffman(run_counts: &[usize; ALPHABET]) -> ([Node; INTERNALS], usize, usize) {
    let mut weights = [0; ALPHABET + INTERNALS];
    weights[..ALPHABET].copy_from_slice(run_counts);
    let mut nodes = [Node::default(); INTERNALS];
    let mut used = 0;
    let root = loop {
        let until = ALPHABET + used;
        let lightest = |weights: &[usize]| {
            (0..until).filter(|&id| weights[id] != 0).min_by_key(|&id| (weights[id], id))
        };
        let left = lightest(&weights).expect("EOF has a BWT run");
        let weight = core::mem::take(&mut weights[left]);
        let Some(right) = lightest(&weights) else { break left };
        weights[until] = weight + core::mem::take(&mut weights[right]);
        nodes[used] = Node { left, right, start: 0 };
        used += 1;
    };
    let mut lengths = [0; ALPHABET + INTERNALS];
    lengths[..ALPHABET].copy_from_slice(run_counts);
    for (i, node) in nodes[..used].iter().enumerate() {
        lengths[ALPHABET + i] = lengths[node.left] + lengths[node.right];
    }
    let mut bits = 0;
    for (i, node) in nodes[..used].iter_mut().enumerate().rev() {
        node.start = bits;
        bits += lengths[ALPHABET + i];
    }
    (nodes, root, bits)
}

fn huffman_codes(nodes: &[Node], root: usize) -> [u64; ALPHABET + INTERNALS] {
    let mut codes = [0u64; ALPHABET + INTERNALS];
    codes[root] = 1;
    for (i, node) in nodes.iter().enumerate().rev() {
        let code = codes[ALPHABET + i] << 1;
        codes[node.left] = code;
        codes[node.right] = code | 1;
    }
    codes
}

fn write_wavelet(
    bytes: &mut CompactVec<u8>,
    heads: &[u16],
    nodes: &[Node],
    root: usize,
    len: usize,
) -> Result<(), FmError>
using alloc: Alloc<'_> {
    for node in nodes {
        append(bytes, &(node.left as u16).to_le_bytes())?;
        append(bytes, &(node.right as u16).to_le_bytes())?;
    }
    let mut bits = RankSelectBitVec { bytes: append_zeros(bytes, BitVecView::size(len))?, len };
    let codes = huffman_codes(nodes, root);
    let mut positions = [0; INTERNALS];
    for &sym in heads {
        let code = codes[sym as usize];
        let mut node = root;
        for shift in (0..63 - code.leading_zeros()).rev() {
            let i = node - ALPHABET;
            let right = code >> shift & 1 != 0;
            if right {
                bits.set(nodes[i].start + positions[i]);
            }
            positions[i] += 1;
            node = if right { nodes[i].right } else { nodes[i].left };
        }
    }
    bits.finish();
    Ok(())
}

/// Owned wire image. Borrow it for queries or transfer the same allocation to
/// the record writer with `into_bytes`.
#[blaze::linear]
pub struct FmIndex {
    bytes: CompactVec<u8>,
}

impl FmIndex {
    pub fn build(files: &[&[u8]]) -> Result<Self, FmError> using alloc: Alloc<'_> {
        Self::build_sources(files.iter().copied())
    }

    /// Index the original source borrowed from built or mapped ZIR outlines.
    /// File IDs index the supplied outlines, in order.
    pub fn build_zir(files: &[Outline<'_>]) -> Result<Self, FmError> using alloc: Alloc<'_> {
        Self::build_sources(files.iter().map(|outline| outline.source().as_bytes()))
    }

    fn build_sources<'s>(
        files: impl ExactSizeIterator<Item = &'s [u8]> + Clone,
    ) -> Result<Self, FmError> using alloc: Alloc<'_> {
        let file_count = files.len();
        let mut n = 1usize;
        for file in files.clone() {
            n = n
                .checked_add(file.len())
                .and_then(|n| n.checked_add(1))
                .filter(|&n| n <= MAX_TEXT)
                .ok_or(FmError::TooLarge)?;
        }
        let mut text = scratch!(alloc, u32);
        text.try_reserve(n).map_err(|_| FmError::Allocation)?;
        let mut starts = scratch!(alloc, u32);
        let mut frequencies = [0; ALPHABET];
        frequencies[0] = 1;
        frequencies[1] = file_count;
        for file in files {
            push(&mut starts, text.len() as u32)?;
            for &byte in file {
                let sym = u32::from(byte) + 2;
                push(&mut text, sym)?;
                frequencies[sym as usize] += 1;
            }
            push(&mut text, 1)?;
        }
        push(&mut text, 0)?;
        let mut sa = scratch!(alloc, u32);
        sa.try_resize(n, EMPTY).map_err(|_| FmError::Allocation)?;
        suffix_array(text.as_slice(), ALPHABET, sa.as_mut_slice())?;

        let mut b_runs = scratch!(alloc, u32);
        let mut heads = scratch!(alloc, u16);
        let mut run_counts = [0; ALPHABET];
        let mut samples = scratch!(alloc, u32);
        let mut sample_values = scratch!(alloc, u32);
        let mut last = ALPHABET;
        for (row, &pos) in sa.as_slice().iter().enumerate() {
            let pos = pos as usize;
            let prev = if pos == 0 { n - 1 } else { pos - 1 };
            let sym = text.as_slice()[prev] as usize;
            if sym != last {
                push(&mut b_runs, row as u32)?;
                push(&mut heads, sym as u16)?;
                run_counts[sym] += 1;
                last = sym;
            }
            if pos % STRIDE == 0 {
                push(&mut samples, row as u32)?;
                push(&mut sample_values, (pos / STRIDE) as u32)?;
            }
        }
        drop(sa);
        drop(text);

        let mut c = [0; ALPHABET];
        let mut c_runs = [0; ALPHABET];
        for sym in 1..ALPHABET {
            c[sym] = c[sym - 1] + frequencies[sym - 1];
            c_runs[sym] = c_runs[sym - 1] + run_counts[sym - 1];
        }
        let r = heads.len();
        let mut f_runs = scratch!(alloc, u32);
        f_runs.try_resize(r, 0).map_err(|_| FmError::Allocation)?;
        let mut first = c;
        let mut run_cursor = c_runs;
        for (i, &sym) in heads.as_slice().iter().enumerate() {
            let sym = sym as usize;
            let start = b_runs.as_slice()[i] as usize;
            let end = b_runs.as_slice().get(i + 1).map_or(n, |&p| p as usize);
            f_runs.as_mut_slice()[run_cursor[sym]] = first[sym] as u32;
            run_cursor[sym] += 1;
            first[sym] += end - start;
        }

        let (nodes, root, bit_len) = huffman(&run_counts);
        let active = run_counts.iter().filter(|&&count| count != 0).count();
        let width = bits_for(sample_values.len() - 1);
        let sample_bytes = (sample_values.len() * width).div_ceil(8);
        let wire_size = HEADER
            + (active - 1) * NODE_BYTES
            + BitVecView::size(bit_len)
            + 2 * EliasFano::size(n, r)
            + EliasFano::size(n, samples.len())
            + sample_bytes
            + EliasFano::size(n, file_count)
            + DIGEST;
        let mut bytes = scratch!(alloc, u8);
        bytes.try_reserve_exact(wire_size).map_err(|_| FmError::Allocation)?;
        append(&mut bytes, MAGIC)?;
        append(&mut bytes, &VERSION.to_le_bytes())?;
        for value in [n, file_count, r, bit_len] {
            append(&mut bytes, &(value as u32).to_le_bytes())?;
        }
        append(&mut bytes, &(active as u16).to_le_bytes())?;
        append(&mut bytes, &(root as u16).to_le_bytes())?;
        write_wavelet(&mut bytes, heads.as_slice(), &nodes[..active - 1], root, bit_len)?;
        write_ef(&mut bytes, n, b_runs.as_slice())?;
        write_ef(&mut bytes, n, f_runs.as_slice())?;
        write_ef(&mut bytes, n, samples.as_slice())?;
        let values = append_zeros(&mut bytes, sample_bytes)?;
        if width != 0 {
            for (i, &value) in sample_values.as_slice().iter().enumerate() {
                packed_set(values, i * width, width, value as usize);
            }
        }
        write_ef(&mut bytes, n, starts.as_slice())?;
        let digest = blaze_blake3::hash(bytes.as_slice());
        append(&mut bytes, &digest)?;
        debug_assert_eq!(bytes.len(), wire_size);
        Ok(Self { bytes: LinearGuard::dismiss(bytes) })
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    pub fn view(&self) -> FmView<'_> {
        FmView::decode(self.as_bytes(), false).expect("builder emitted a complete BZFM01 record")
    }

    #[blaze::consumes]
    pub fn into_bytes(self) -> CompactVec<u8> {
        let Self { bytes } = self;
        bytes
    }
}

impl<'a> DropWith<Alloc<'a>> for FmIndex {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.into_bytes().drop_with(alloc);
    }
}

struct WaveletView<'a> {
    nodes: &'a [u8],
    bits: BitVecView<'a>,
    codes: [u64; ALPHABET],
    starts: [u32; INTERNALS],
    base_ones: [u32; INTERNALS],
    root: usize,
    runs: usize,
}

impl WaveletView<'_> {
    fn node(&self, id: usize) -> Node {
        let at = (id - ALPHABET) * NODE_BYTES;
        Node {
            left: read_u16(self.nodes, at),
            right: read_u16(self.nodes, at + 2),
            start: self.starts[id - ALPHABET] as usize,
        }
    }

    fn init(&mut self) -> Result<[usize; ALPHABET], FmError> {
        let mut lengths = [0; ALPHABET + INTERNALS];
        let mut codes = [0u64; ALPHABET + INTERNALS];
        lengths[self.root] = self.runs;
        codes[self.root] = 1;
        let mut start = 0;
        for id in (ALPHABET..ALPHABET + self.nodes.len() / NODE_BYTES).rev() {
            let node = self.node(id);
            let end = start + lengths[id];
            if lengths[id] == 0
                || end > self.bits.len
                || node.left >= id
                || node.right >= id
                || node.left == node.right
                || lengths[node.left] != 0
                || lengths[node.right] != 0
                || codes[id] >> 63 != 0
            {
                return Err(FmError::Malformed);
            }
            let base = self.bits.rank1(start);
            let ones = self.bits.rank1(end).checked_sub(base).ok_or(FmError::Malformed)?;
            if ones == 0 || ones >= lengths[id] {
                return Err(FmError::Malformed);
            }
            self.starts[id - ALPHABET] = start as u32;
            self.base_ones[id - ALPHABET] = base as u32;
            lengths[node.left] = lengths[id] - ones;
            lengths[node.right] = ones;
            codes[node.left] = codes[id] << 1;
            codes[node.right] = (codes[id] << 1) | 1;
            start = end;
        }
        if start != self.bits.len {
            return Err(FmError::Malformed);
        }
        self.codes.copy_from_slice(&codes[..ALPHABET]);
        Ok(lengths[..ALPHABET].try_into().unwrap())
    }

    fn rank_and_contains(&self, sym: usize, mut pos: usize) -> (usize, bool) {
        let code = self.codes[sym];
        if code == 0 {
            return (0, false);
        }
        let mut id = self.root;
        let mut found = pos < self.runs;
        for shift in (0..63 - code.leading_zeros()).rev() {
            let node = self.node(id);
            let right = code >> shift & 1 != 0;
            found = found && self.bits.bit(node.start + pos) == right;
            let ones = self.bits.rank1(node.start + pos) - self.base_ones[id - ALPHABET] as usize;
            if right {
                pos = ones;
                id = node.right;
            } else {
                pos -= ones;
                id = node.left;
            }
        }
        (pos, found)
    }

    fn access_and_rank(&self, mut pos: usize) -> (usize, usize) {
        let mut id = self.root;
        while id >= ALPHABET {
            let node = self.node(id);
            let ones = self.bits.rank1(node.start + pos) - self.base_ones[id - ALPHABET] as usize;
            if self.bits.bit(node.start + pos) {
                pos = ones;
                id = node.right;
            } else {
                pos -= ones;
                id = node.left;
            }
        }
        (id, pos)
    }
}

fn take<'a>(bytes: &mut &'a [u8], len: usize) -> Result<&'a [u8], FmError> {
    let (part, rest) = bytes.split_at_checked(len).ok_or(FmError::Malformed)?;
    *bytes = rest;
    Ok(part)
}

fn read_ef<'a>(bytes: &mut &'a [u8], n: usize, count: usize) -> Result<EliasFano<'a>, FmError> {
    Ok(EliasFano::new(take(bytes, EliasFano::size(n, count))?, n, count))
}

/// A checked view of a BZFM01 record. The small alphabet lookup tables are
/// stack-resident. The wavelet bits, run boundaries and SA samples are borrowed.
pub struct FmView<'a> {
    n: usize,
    encoded: usize,
    c: [u32; ALPHABET],
    c_runs: [u32; ALPHABET],
    wavelet: WaveletView<'a>,
    b_runs: EliasFano<'a>,
    f_runs: EliasFano<'a>,
    samples: EliasFano<'a>,
    sample_values: &'a [u8],
    sample_width: usize,
    files: EliasFano<'a>,
}

impl<'a> FmView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, FmError> {
        Self::decode(bytes, true)
    }

    fn decode(bytes: &'a [u8], verify: bool) -> Result<Self, FmError> {
        let encoded = bytes.len();
        let body = encoded.checked_sub(DIGEST).ok_or(FmError::Malformed)?;
        let (mut bytes, digest) = bytes.split_at(body);
        if verify && blaze_blake3::hash(bytes).as_slice() != digest {
            return Err(FmError::Malformed);
        }
        let header = take(&mut bytes, HEADER)?;
        if &header[..MAGIC.len()] != MAGIC || read_u16(header, 6) != usize::from(VERSION) {
            return Err(FmError::Malformed);
        }
        let n = read_u32(header, 8);
        let file_count = read_u32(header, 12);
        let r = read_u32(header, 16);
        let bit_len = read_u32(header, 20);
        let active = read_u16(header, 24);
        let root = read_u16(header, 26);
        if n == 0
            || n > MAX_TEXT
            || file_count >= n
            || r == 0
            || r > n
            || bit_len > 9 * r
            || active == 0
            || active > ALPHABET
            || (active == 1 && root != 0)
            || (active > 1 && root != ALPHABET + active - 2)
        {
            return Err(FmError::Malformed);
        }
        let nodes = take(&mut bytes, (active - 1) * NODE_BYTES)?;
        let bits = BitVecView::new(take(&mut bytes, BitVecView::size(bit_len))?, bit_len);
        if verify && !bits.valid() {
            return Err(FmError::Malformed);
        }
        let mut wavelet = WaveletView {
            nodes,
            bits,
            codes: [0; ALPHABET],
            starts: [0; INTERNALS],
            base_ones: [0; INTERNALS],
            root,
            runs: r,
        };
        let counts = wavelet.init()?;
        let b_runs = read_ef(&mut bytes, n, r)?;
        let f_runs = read_ef(&mut bytes, n, r)?;
        let sample_count = n.div_ceil(STRIDE);
        let samples = read_ef(&mut bytes, n, sample_count)?;
        let sample_width = bits_for(sample_count - 1);
        let sample_values = take(&mut bytes, (sample_count * sample_width).div_ceil(8))?;
        let files = read_ef(&mut bytes, n, file_count)?;
        if !bytes.is_empty()
            || (verify && !(b_runs.valid() && f_runs.valid() && samples.valid() && files.valid()))
        {
            return Err(FmError::Malformed);
        }

        let mut c = [n as u32; ALPHABET];
        let mut c_runs = [r as u32; ALPHABET];
        let mut run = 0;
        for (sym, count) in counts.into_iter().enumerate() {
            if count == 0 {
                continue;
            }
            c[sym] = f_runs.at(run) as u32;
            c_runs[sym] = run as u32;
            run += count;
        }
        if run != r || counts[0] != 1 {
            return Err(FmError::Malformed);
        }
        let mut next = n as u32;
        for (c, &count) in c.iter_mut().zip(counts.iter()).rev() {
            if count == 0 {
                *c = next;
            } else {
                next = *c;
            }
        }

        let view = Self {
            n,
            encoded,
            c,
            c_runs,
            wavelet,
            b_runs,
            f_runs,
            samples,
            sample_values,
            sample_width,
            files,
        };
        if verify {
            view.validate(counts[1])?;
        }
        Ok(view)
    }

    fn validate(&self, separator_runs: usize) -> Result<(), FmError> {
        if self.b_runs.at(0) != 0
            || self.f_runs.at(0) != 0
            || self.f_end(0) != 1
            || (self.files.count != 0
                && (self.files.at(0) != 0 || self.files.at(self.files.count - 1) >= self.n - 1))
            || (self.files.count == 0 && self.n != 1)
            || ((separator_runs == 0) != (self.files.count == 0))
            || (separator_runs != 0
                && self.f_end(0) + self.files.count
                    != self.f_end(self.c_runs[1] as usize + separator_runs - 1))
        {
            return Err(FmError::Malformed);
        }
        let mut start = 0;
        let mut previous = ALPHABET;
        for run in 0..self.b_runs.count {
            let end = if run + 1 == self.b_runs.count { self.n } else { self.b_runs.at(run + 1) };
            let (sym, rank) = self.wavelet.access_and_rank(run);
            let first = self.c_runs[sym] as usize + rank;
            if sym == previous || end - start != self.f_end(first) - self.f_runs.at(first) {
                return Err(FmError::Malformed);
            }
            previous = sym;
            start = end;
        }
        // The LF permutation must be a single cycle. Verify samples and file
        // boundaries against the position represented by each visited row.
        let mut row = 0;
        let mut next_file = self.files.count;
        for pos in (0..self.n).rev() {
            let sample = self.samples.rank(row);
            let sampled = sample < self.samples.count && self.samples.at(sample) == row;
            if (sampled != (pos % STRIDE == 0)) || (sampled && self.sample(sample) != pos / STRIDE)
            {
                return Err(FmError::Malformed);
            }
            let (next, symbol) = self.lf(row);
            if (next == 0) != (pos == 0) {
                return Err(FmError::Malformed);
            }
            if symbol == 1 {
                let expected = if next_file == self.files.count {
                    self.n - 1
                } else {
                    self.files.at(next_file)
                };
                if next_file == 0 || pos != expected {
                    return Err(FmError::Malformed);
                }
                next_file -= 1;
            }
            row = next;
        }
        if next_file != 0 {
            return Err(FmError::Malformed);
        }
        Ok(())
    }

    fn f_end(&self, run: usize) -> usize {
        if run + 1 == self.f_runs.count { self.n } else { self.f_runs.at(run + 1) }
    }

    fn sample(&self, i: usize) -> usize {
        if self.sample_width == 0 {
            0
        } else {
            packed_get(self.sample_values, i * self.sample_width, self.sample_width)
        }
    }

    fn step(&self, sym: usize, pos: usize) -> usize {
        if pos == 0 {
            return self.c[sym] as usize;
        }
        if pos == self.n {
            return self.c.get(sym + 1).map_or(self.n, |&c| c as usize);
        }
        let (run, start) = self.b_runs.predecessor(pos);
        let (rank, contains) = self.wavelet.rank_and_contains(sym, run);
        let f_run = self.c_runs[sym] as usize + rank;
        if contains {
            self.f_runs.at(f_run) + pos - start
        } else if f_run == self.f_runs.count {
            self.n
        } else {
            self.f_runs.at(f_run)
        }
    }

    fn interval(&self, pattern: &[u8]) -> core::ops::Range<usize> {
        if pattern.is_empty() {
            return 0..0;
        }
        let mut lo = 0;
        let mut hi = self.n;
        for &byte in pattern.iter().rev() {
            let sym = usize::from(byte) + 2;
            if self.wavelet.codes[sym] == 0 {
                return 0..0;
            }
            lo = self.step(sym, lo);
            hi = self.step(sym, hi);
            if lo >= hi {
                return 0..0;
            }
        }
        lo..hi
    }

    /// Counts overlapping byte occurrences. Empty patterns have no matches.
    /// Each backward step uses a Huffman path and rank/select on run starts.
    pub fn count(&self, pattern: &[u8]) -> usize {
        self.interval(pattern).len()
    }

    fn lf(&self, row: usize) -> (usize, usize) {
        let (run, start) = self.b_runs.predecessor(row);
        let (sym, rank) = self.wavelet.access_and_rank(run);
        (self.f_runs.at(self.c_runs[sym] as usize + rank) + row - start, sym)
    }

    fn sa_position(&self, mut row: usize) -> Option<usize> {
        // LF decrements SA by one. The preceding multiple of STRIDE is
        // reached before wrapping because SA = 0 is itself sampled.
        for distance in 0..STRIDE {
            let i = self.samples.rank(row);
            if i < self.samples.count && self.samples.at(i) == row {
                return Some(self.sample(i) * STRIDE + distance);
            }
            row = self.lf(row).0;
        }
        None
    }

    fn match_at(&self, row: usize) -> FmMatch {
        let pos = self.sa_position(row).expect("sampling covers each suffix within one stride");
        let (file_id, start) = self.files.predecessor(pos);
        FmMatch { file_id: file_id as u32, byte_offset: (pos - start) as u32 }
    }

    /// Streams overlapping occurrences in suffix-array order, with early exit.
    pub fn for_each_match(
        &self,
        pattern: &[u8],
        mut f: impl FnMut(FmMatch) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        for row in self.interval(pattern) {
            f(self.match_at(row))?;
        }
        ControlFlow::Continue(())
    }

    pub fn locate_into(
        &self,
        pattern: &[u8],
        out: &mut CompactVec<FmMatch>,
    ) -> Result<(), FmError>
    using alloc: Alloc<'_> {
        let rows = self.interval(pattern);
        out.try_reserve(rows.len()).map_err(|_| FmError::Allocation)?;
        for row in rows {
            out.push(self.match_at(row));
        }
        Ok(())
    }

    pub fn file_count(&self) -> usize {
        self.files.count
    }

    pub fn raw_source_bytes(&self) -> usize {
        self.n - self.file_count() - 1
    }

    pub fn encoded_bytes(&self) -> usize {
        self.encoded
    }

    pub fn compression_ratio_milli(&self) -> u32 {
        let raw = self.raw_source_bytes();
        if raw == 0 {
            0
        } else {
            u32::try_from((self.encoded as u64 * 1000) / raw as u64).unwrap_or(u32::MAX)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_sim::{Broke, Config, Origin, Tape, Verdict, check, search};

    #[derive(Clone, Copy)]
    enum FmPlant {
        None,
        CorruptCTableOffset,
    }

    const COUNT_MISMATCH: &str = "FM count disagrees with overlapping substring windows";

    fn oracle(view: &FmView<'_>, files: &[&[u8]], pattern: &[u8]) -> Result<(), Broke>
    using alloc: Alloc<'_> {
        let mut expected = scratch!(alloc, FmMatch);
        if !pattern.is_empty() {
            for (file_id, file) in files.iter().enumerate() {
                for (offset, candidate) in file.windows(pattern.len()).enumerate() {
                    if candidate == pattern {
                        expected
                            .push(FmMatch { file_id: file_id as u32, byte_offset: offset as u32 });
                    }
                }
            }
        }
        if view.count(pattern) != expected.len() {
            return Err(Broke::oracle(COUNT_MISMATCH));
        }
        let mut actual = scratch!(alloc, FmMatch);
        view.locate_into(pattern, &mut actual).expect("allocate locate output");
        actual.as_mut_slice().sort_unstable();
        if actual.as_slice() != expected.as_slice() {
            return Err(Broke::oracle("FM locations disagree with overlapping substring windows"));
        }
        Ok(())
    }

    fn corpus(tape: &Tape, plant: FmPlant) -> Result<(), Broke> {
        let mut storage = [[0u8; 160]; 5];
        let mut lengths = [0; 5];
        let file_count = tape.int_in(0usize..=storage.len(), "file count");
        let fragments: &[&[u8]] = &[b"a", b"b", b"aaaa", b"\0", "é".as_bytes(), "東京".as_bytes()];
        for i in 0..file_count {
            let size = tape.int_in(0usize..=24, "fragments in file");
            for _ in 0..size {
                let part = *tape.pick(fragments, "source fragment").expect("nonempty vocabulary");
                storage[i][lengths[i]..lengths[i] + part.len()].copy_from_slice(part);
                lengths[i] += part.len();
            }
        }
        let borrowed: [&[u8]; 5] = core::array::from_fn(|i| &storage[i][..lengths[i]]);
        let planted: &[&[u8]] = &[b"aaa"];
        let files = match plant {
            FmPlant::None => &borrowed[..file_count],
            // Guarantee that even the minimal tape has a byte query the fault affects.
            FmPlant::CorruptCTableOffset => planted,
        };
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let result = with alloc = handle { round_trip(tape, files, plant) };
        counting.assert_empty();
        result
    }

    fn round_trip(tape: &Tape, files: &[&[u8]], plant: FmPlant) -> Result<(), Broke>
    using alloc: Alloc<'_> {
        let image = LinearGuard::new(
            FmIndex::build(files).expect("build index"),
            |index: FmIndex| index.drop_with(alloc),
        );
        let mut view = FmView::from_bytes(image.as_bytes()).expect("decode index before planting");
        if matches!(plant, FmPlant::CorruptCTableOffset) {
            view.c[usize::from(b'a') + 2] += 1;
        }
        assert_eq!(view.file_count(), files.len());
        assert_eq!(view.raw_source_bytes(), files.iter().map(|file| file.len()).sum::<usize>());
        for pattern in [b"".as_slice(), b"a", b"aaa", b"\0", b"absent", "東京".as_bytes(), b"ba"]
        {
            oracle(&view, files, pattern)?;
        }
        for file in files.iter().copied().filter(|file| !file.is_empty()) {
            let start = tape.int_in(0usize..=file.len() - 1, "query start");
            let end = tape.int_in(start + 1..=file.len(), "query end");
            oracle(&view, files, &file[start..end])?;
        }
        Ok(())
    }

    #[test]
    fn dst_fm_matches_byte_windows_and_catches_c_table_plant() {
        check(Config::cases(256), |tape| corpus(tape, FmPlant::None));
        let Verdict::Failed(failure) =
            search(Config::cases(1), |tape| corpus(tape, FmPlant::CorruptCTableOffset))
        else {
            panic!("C-table fault must reach the substring oracle");
        };
        assert_eq!(failure.failure.origin, Origin::Oracle);
        assert!(failure.failure.text.as_str().contains(COUNT_MISMATCH));
    }

    #[test]
    fn full_alphabet_overlap_boundaries_and_empty_files() {
        let alphabet: [u8; 256] = core::array::from_fn(|i| i as u8);
        let files = [b"".as_slice(), b"aaaaa", b"", b"ab", b"cd", &alphabet];
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        with alloc = handle {
            let cases: &[&[&[u8]]] =
                &[&[], &[b"", b""], &[b"a"], &[b"aaaaaa"], &[b"abababab", b"abababab"]];
            for &files in cases {
                let image = LinearGuard::new(FmIndex::build(files).unwrap(), |index: FmIndex| {
                    index.drop_with(handle)
                });
                let view = FmView::from_bytes(image.as_bytes()).unwrap();
                let wavelet = &view.wavelet;
                let mut counts = [0; ALPHABET];
                for pos in 0..wavelet.runs {
                    let (sym, rank) = wavelet.access_and_rank(pos);
                    assert_eq!(rank, counts[sym]);
                    assert_eq!(wavelet.rank_and_contains(sym, pos), (rank, true));
                    counts[sym] += 1;
                }
                for (sym, count) in counts.into_iter().enumerate() {
                    assert_eq!(wavelet.rank_and_contains(sym, 0).0, 0);
                    assert_eq!(wavelet.rank_and_contains(sym, wavelet.runs), (count, false));
                }
                for pattern in [b"".as_slice(), b"a", b"b", b"ab", b"aaa", b"baba"] {
                    oracle(&view, files, pattern).unwrap();
                }
            }
            let image = LinearGuard::new(FmIndex::build(&files).unwrap(), |index: FmIndex| {
                index.drop_with(handle)
            });
            let view = FmView::from_bytes(image.as_bytes()).unwrap();
            for byte in alphabet {
                oracle(&view, &files, &[byte]).unwrap();
            }
            assert_eq!(view.count(b"aaa"), 3);
            assert_eq!(view.count(b"abcd"), 0);
            assert_eq!(view.count(b"\xff\0"), 0);
            let mut visits = 0;
            assert!(
                view.for_each_match(b"aaa", |_| {
                    visits += 1;
                    ControlFlow::Break(())
                })
                .is_break()
            );
            assert_eq!(visits, 1);
        }
        counting.assert_empty();
    }

    #[test]
    fn indexes_original_zir_source_at_file_relative_offsets() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        with alloc = handle {
            let source = " // needle\nfn needle() {}\n";
            let zir = LinearGuard::new(
                blaze_zir::outline(source, blaze_zir::Edition::CURRENT, handle).expect("outline"),
                |file: blaze_zir::ZirFile| file.drop_with(handle),
            );
            let image = LinearGuard::new(
                FmIndex::build_zir(&[zir.view().outline()]).unwrap(),
                |index: FmIndex| index.drop_with(handle),
            );
            oracle(&image.view(), &[source.as_bytes()], b"needle").unwrap();
        }
        counting.assert_empty();
    }

    #[test]
    fn bzfm01_is_borrowed_checked_and_smaller_than_half_of_real_rust() {
        let files = [include_bytes!("fst.rs").as_slice(), include_bytes!("query.rs").as_slice()];
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        with alloc = handle {
            let image = LinearGuard::new(FmIndex::build(&files).unwrap(), |index: FmIndex| {
                index.drop_with(handle)
            });
            let raw = files.iter().map(|file| file.len()).sum::<usize>();
            assert!(
                image.as_bytes().len() * 2 < raw,
                "{} encoded vs {raw} raw",
                image.as_bytes().len()
            );
            let mut unaligned = scratch!(handle, u8);
            unaligned.push(0);
            unaligned.try_extend_from_slice(image.as_bytes()).unwrap();
            let bytes = &unaligned.as_slice()[1..];
            let before = counting.allocations();
            let view = FmView::from_bytes(bytes).unwrap();
            assert_eq!(view.encoded_bytes(), image.as_bytes().len());
            let expected = view.count(b"pub fn ");
            let mut seen = 0;
            let result = view.for_each_match(b"pub fn ", |_| {
                seen += 1;
                ControlFlow::Continue(())
            });
            assert!(result.is_continue());
            assert_eq!(seen, expected);
            assert_ne!(seen, 0);
            assert_eq!(counting.allocations(), before);
            oracle(&view, &files, b"pub fn ").unwrap();
            for end in [0, 5, HEADER, bytes.len() / 2, bytes.len() - 1] {
                assert!(matches!(FmView::from_bytes(&bytes[..end]), Err(FmError::Malformed)));
            }
            // Give the first internal node a self-edge.
            unaligned.as_mut_slice()[1 + HEADER..1 + HEADER + 2]
                .copy_from_slice(&(ALPHABET as u16).to_le_bytes());
            let bytes = &mut unaligned.as_mut_slice()[1..];
            assert!(matches!(FmView::from_bytes(bytes), Err(FmError::Malformed)));
            // Recompute the digest to exercise structural validation independently.
            let (body, digest) = bytes.split_at_mut(bytes.len() - DIGEST);
            digest.copy_from_slice(&blaze_blake3::hash(body));
            assert!(matches!(FmView::from_bytes(bytes), Err(FmError::Malformed)));
        }
        counting.assert_empty();
    }
}
