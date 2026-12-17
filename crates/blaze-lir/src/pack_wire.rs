//! BZLP01. Little-endian prefix (magic, version, flags, LIR schema, Head,
//! column count), then (row count, byte length) u32 pairs in Func order.
//! Lengths exclude zero alignment to the next word. A 16-byte BLAKE3 suffix
//! covers the entire preceding record, including the directory and padding.
//! The digest detects damage, it does not replace validation of untrusted input.
//!
//! A record admits at most 64 MiB of decoded columns. Decoding checks
//! structural validity, operation tags and literal widths without allocating verifier
//! scratch. Call [`crate::verify_in`] for type and dominance proofs.
//! The packed bytes can start at any address. Word alignment is relative
//! to the start of the record.

use crate::func::{
    AsmOperandRec, AsmPieceRec, AsmRec, COLUMNS, CompoundRec, DataPositionRec, DataRec,
    DataRelocRec, InlinedRec, IntrinsicRec, MemAttrsRec, ParamFactsRec, ParamRec, RangeRec, RefRec,
    SigRec, SlotRec, VarRec, columns,
};
use crate::{Field, Flags, Func, Head, Layout, Op, Ty, VerifyError, View, persist, verify};
use alloc::vec::Vec;
use blaze_format::{Record, SpanRef, bytes_of_slice, record_at};
use blaze_own::Vec as Bytes;
use core::{alloc::Allocator, fmt, mem::size_of};

pub(crate) const MAGIC: &[u8; 6] = b"BZLP01";
const VERSION: u8 = 1;
const PREFIX: usize = 56;
const HEADER: usize = PREFIX + COLUMNS * 8;
const DIGEST: usize = 16;
// Per function, summed over *decoded* columns, even those with no payload.
const LIMIT: usize = 64 << 20;

/// Failure to encode or admit a BZLP01 function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackWireError {
    BadMagic,
    UnsupportedVersion,
    SchemaMismatch,
    Truncated,
    TrailingBytes,
    CorruptStream,
    BadPaletteIndex,
    InvalidOpcode,
    InvalidType,
    InvalidFlags(usize),
    InvalidData(VerifyError),
    CountOverflow,
    AllocationFailed,
}

use PackWireError as Error;
type Result<T> = core::result::Result<T, Error>;

impl fmt::Display for PackWireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidData(e) => write!(f, "invalid BZLP01 function: {e}"),
            Self::InvalidFlags(i) => write!(f, "invalid flags at instruction {i}"),
            Self::BadMagic | Self::UnsupportedVersion | Self::SchemaMismatch | Self::Truncated
            | Self::TrailingBytes | Self::CorruptStream | Self::BadPaletteIndex
            | Self::InvalidOpcode | Self::InvalidType | Self::CountOverflow
            | Self::AllocationFailed => write!(f, "BZLP01: {self:?}"),
        }
    }
}

impl core::error::Error for PackWireError {}

fn word(bytes: &[u8]) -> u32 {
    // Row chunks are exactly four bytes. Read the low word of a longer suffix.
    let mut raw = [0; 4];
    for (slot, &byte) in raw.iter_mut().zip(bytes) {
        *slot = byte;
    }
    u32::from_le_bytes(raw)
}

fn take<'a>(bytes: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    if bytes.len() < n {
        return Err(Error::Truncated);
    }
    let (prefix, tail) = bytes.split_at(n);
    *bytes = tail;
    Ok(prefix)
}

fn read_bytes<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N]> {
    let Ok(array) = take(bytes, N)?.try_into() else { return Err(Error::Truncated) };
    Ok(array)
}

fn read_word(bytes: &mut &[u8]) -> Result<u32> {
    Ok(u32::from_le_bytes(read_bytes(bytes)?))
}

fn wire_count(value: usize) -> Result<u32> {
    let Ok(count) = u32::try_from(value) else { return Err(Error::CountOverflow) };
    Ok(count)
}

fn charge(total: &mut usize, count: usize, width: usize) -> Result<()> {
    *total = count
        .checked_mul(width)
        .and_then(|bytes| total.checked_add(bytes))
        .filter(|&sum| sum <= LIMIT)
        .ok_or(Error::CountOverflow)?;
    Ok(())
}

// A tag describes four little-endian lanes. Offsets are independent so all
// four loads can issue together. The final group has zero-valued spare lanes.
#[derive(Clone, Copy)]
struct Group {
    offsets: [u8; 4],
    masks: [u32; 4],
    advance: u8,
}

static GROUPS: [Group; 256] = {
    let mut table = [Group { offsets: [0; 4], masks: [0; 4], advance: 0 }; 256];
    let mut tag = 0usize;
    while tag < 256 {
        let mut lane = 0usize;
        while lane < 4 {
            let [low, ..] = ((tag >> (lane * 2)) & 3usize).to_le_bytes();
            let len = 1 + low;
            table[tag].offsets[lane] = table[tag].advance;
            table[tag].masks[lane] = u32::MAX >> (32 - 8 * len);
            table[tag].advance += len;
            lane += 1;
        }
        tag += 1;
    }
    table
};

// Count and emit through the same codec so allocation cannot drift from the
// wire layout. Only the emission pass needs the contents of the group tags.
trait Output {
    fn write_bytes(&mut self, bytes: &[u8]);
    fn zeros(&mut self, n: usize) -> usize;
    fn tag_bits(&mut self, offset: usize, bits: u8) -> Result<()>;
}

impl Output for usize {
    fn write_bytes(&mut self, bytes: &[u8]) {
        *self += bytes.len();
    }

    fn zeros(&mut self, n: usize) -> usize {
        let start = *self;
        *self += n;
        start
    }

    fn tag_bits(&mut self, offset: usize, _bits: u8) -> Result<()> {
        if offset >= *self {
            return Err(Error::CorruptStream);
        }
        Ok(())
    }
}

impl<A: Allocator> Output for Bytes<u8, A> {
    fn write_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }

    fn zeros(&mut self, n: usize) -> usize {
        let start = self.len();
        self.resize(start + n, 0);
        start
    }

    fn tag_bits(&mut self, offset: usize, bits: u8) -> Result<()> {
        *self.get_mut(offset).ok_or(Error::CorruptStream)? |= bits;
        Ok(())
    }
}

fn put_groups(out: &mut impl Output, values: impl ExactSizeIterator<Item = u32>) -> Result<()> {
    let n = values.len();
    if n == 0 {
        return Ok(());
    }
    let tags = out.zeros(crate::arith::ceil_div_usize(n, 4));
    for (i, value) in values.enumerate() {
        let len = 4 - crate::index((value | 1).leading_zeros()) / 8;
        let Ok(code) = u8::try_from(len - 1) else { return Err(Error::CountOverflow) };
        out.tag_bits(tags + i / 4, code << (2 * (i % 4)))?;
        out.write_bytes(value.to_le_bytes().get(..len).ok_or(Error::CountOverflow)?);
    }
    out.zeros((4 - n % 4) % 4 + 4);
    Ok(())
}

#[derive(Clone, Copy)]
struct Column<'a> {
    n: usize,
    bytes: &'a [u8],
}

impl Column<'_> {
    fn check_groups(self, n: usize) -> Result<()> {
        if n == 0 {
            return self.exact(0);
        }
        let tags = crate::arith::ceil_div_usize(n, 4);
        let codes = self.bytes.get(..tags).ok_or(Error::Truncated)?;
        if n % 4 != 0 && *codes.last().ok_or(Error::Truncated)? >> (2 * (n % 4)) != 0 {
            return Err(Error::CorruptStream);
        }
        // Each lane was charged at least two decoded bytes. At most LIMIT / 8
        // tags each advance by at most 16 bytes, even on a 32-bit host.
        let mut size = 0usize;
        for &tag in codes {
            let group = GROUPS.get(usize::from(tag)).ok_or(Error::CorruptStream)?;
            size += usize::from(group.advance);
        }
        self.exact(tags + size + 4)?;
        // Zero spare tag bits give each spare lane exactly one byte.
        let spare = tags * 4 - n;
        if self.bytes.get(tags + size - spare..).ok_or(Error::Truncated)?.iter().any(|&b| b != 0) {
            return Err(Error::CorruptStream);
        }
        Ok(())
    }

    fn exact(self, len: usize) -> Result<()> {
        if self.bytes.len() != len {
            return Err(Error::CorruptStream);
        }
        Ok(())
    }

    // check_groups proved the length, including four readable bytes after
    // the final lane. Keep the incomplete group out of the common path.
    fn groups(self, n: usize, mut emit: impl FnMut(u32) -> Result<()>) -> Result<()> {
        let mut data = self.bytes;
        let tags = take(&mut data, crate::arith::ceil_div_usize(n, 4))?;
        for &tag in tags.iter().take(n / 4) {
            let values = unpack_group(tag, &mut data)?;
            for value in values {
                emit(value)?;
            }
        }
        if n % 4 != 0 {
            let values = unpack_group(*tags.last().ok_or(Error::Truncated)?, &mut data)?;
            for value in values.into_iter().take(n % 4) {
                emit(value)?;
            }
        }
        Ok(())
    }
}

#[inline]
fn unpack_group(tag: u8, data: &mut &[u8]) -> Result<[u32; 4]> {
    if tag == 0 {
        return Ok(read_bytes::<4>(data)?.map(u32::from));
    }
    let group = GROUPS.get(usize::from(tag)).ok_or(Error::CorruptStream)?;
    let mut values = [0; 4];
    for ((slot, offset), mask) in values.iter_mut().zip(group.offsets).zip(group.masks) {
        let mut tail = data.get(usize::from(offset)..).ok_or(Error::Truncated)?;
        *slot = read_word(&mut tail)? & mask;
    }
    take(data, usize::from(group.advance))?;
    Ok(values)
}

fn zig(value: u32) -> u32 {
    (value << 1) ^ 0u32.wrapping_sub(value >> 31)
}

fn unzig(value: u32) -> u32 {
    (value >> 1) ^ 0u32.wrapping_sub(value & 1)
}

// Delta each word against the same field in the preceding row. This also
// handles all CSR first offsets, block starts and the debug index columns.
fn put_rows<T: Record>(out: &mut impl Output, rows: &[T]) -> Result<()> {
    let bytes = bytes_of_slice(rows);
    let stride = size_of::<T>();
    let mut preceding = bytes.chunks_exact(4);
    put_groups(out, bytes.chunks_exact(4).enumerate().map(|(i, chunk)| {
        let prev = if i < stride / 4 { 0 } else { preceding.next().map_or(0, word) };
        zig(word(chunk).wrapping_sub(prev))
    }))
}

// A single aligned row, including record_at's required header space. The
// previous row doubles as the delta predictor. No aligned input copy.
const ROW: usize = blaze_format::HEADER_LEN.next_multiple_of(16);
#[repr(align(16))]
struct Scratch([u8; ROW + 64]);

fn get_rows<T: Record, A: Allocator>(col: Column<'_>, dst: &mut Vec<T, A>) -> Result<()> {
    let stride = size_of::<T>();
    let mut scratch = Scratch([0; ROW + 64]);
    let mut pos = ROW;
    col.groups(col.n * stride / 4, |delta| {
        let slot = scratch.0.get_mut(pos..pos + 4).ok_or(Error::CorruptStream)?;
        let value = word(slot).wrapping_add(unzig(delta));
        slot.copy_from_slice(&value.to_le_bytes());
        pos += 4;
        if pos == ROW + stride {
            let Ok(row) = record_at::<T>(&scratch.0, crate::size64(ROW)) else { return Err(Error::CorruptStream) };
            dst.push(**row);
            pos = ROW;
        }
        Ok(())
    })
}

// Data contains inline SSA values, offsets into extra, and arbitrary bits.
// Only Extra instructions advance the previous-offset predictor.
fn data_transform<const ENCODE: bool>(ops: &[u8]) -> impl FnMut(u32) -> u32 + '_ {
    let mut instructions = (0u32..).zip(ops.iter().copied().filter_map(Op::from_byte));
    let mut prev = 0u32;
    move |word| {
        // Both paths establish one valid opcode per word before applying the transform.
        let Some((i, op)) = instructions.next() else { return word };
        match op.info().layout {
            Layout::Data(field) => {
                if field == Field::Value {
                    i.wrapping_sub(word)
                } else {
                    word
                }
            }
            Layout::Extra(_) => {
                if ENCODE {
                    let delta = word.wrapping_sub(prev);
                    prev = word;
                    delta
                } else {
                    prev = prev.wrapping_add(word);
                    prev
                }
            }
            Layout::None => word,
        }
    }
}

// Every word between consecutive Extra offsets belongs to the same
// instruction. Subtraction is its own inverse, including for forward refs,
// wide constants, counts, condition codes, target blocks and switch masks.
fn extra_transform<'a>(ops: &'a [u8], data: &'a [u32]) -> impl FnMut(u32) -> u32 + 'a {
    let mut starts = (0u32..)
        .zip(ops.iter().zip(data))
        .filter_map(|(i, (&op, &value))| {
            matches!(Op::from_byte(op)?.info().layout, Layout::Extra(_)).then_some((value, i))
        })
        .peekable();
    let mut owner = 0u32;
    let mut at = 0u32;
    move |value| {
        while let Some(&(offset, i)) = starts.peek() {
            if offset > at {
                break;
            }
            owner = i;
            let _ = starts.next();
        }
        at += 1;
        owner.wrapping_sub(value)
    }
}

fn get_words<A: Allocator>(
    col: Column<'_>,
    dst: &mut Vec<u32, A>,
    mut transform: impl FnMut(u32) -> u32,
) -> Result<()> {
    col.groups(col.n, |word| {
        dst.push(transform(word));
        Ok(())
    })
}

// Literals 0..=158, 0xbf for a run, 0xc0..=0xff for a pair.
// Unassigned bytes remain invalid. The table is part of the wire version.
const RUN: u8 = 0xbf;
const PAIR: u8 = 0xc0;
const fn token_index(byte: u8) -> usize {
    crate::index(u32::from_le_bytes([byte, 0, 0, 0]))
}
const _: () = assert!(Op::COUNT <= token_index(RUN));
const PAIRS: [(Op, Op); 64] = {
    use Op::*;
    [
        (Param, Param),
        (Param, Iconst),
        (Param, Load),
        (Param, Add),
        (Iconst, Add),
        (Iconst, Sub),
        (Iconst, Mul),
        (Iconst, Icmp),
        (Iconst, Shl),
        (Iconst, And),
        (Iconst, Return),
        (Iconst, Iconst),
        (Add, Add),
        (Add, Mul),
        (Add, Icmp),
        (Add, Return),
        (Add, Xor),
        (Add, Jump),
        (Add, Iconst),
        (Add, Store),
        (Sub, Icmp),
        (Sub, Add),
        (Sub, Return),
        (Mul, Add),
        (Mul, Sub),
        (Mul, Xor),
        (Xor, Add),
        (Xor, Mul),
        (Shl, Or),
        (Lshr, And),
        (And, Icmp),
        (Or, Return),
        (Icmp, Br),
        (Icmp, Select),
        (Icmp, Return),
        (Icmp, Zext),
        (Select, Return),
        (Zext, Add),
        (Sext, PtrAdd),
        (Trunc, Return),
        (PtrAdd, Load),
        (PtrAdd, Store),
        (Load, Load),
        (Load, Add),
        (Load, Icmp),
        (Load, Store),
        (Load, Return),
        (Load, PtrAdd),
        (Store, Store),
        (Store, Return),
        (Store, Jump),
        (Store, Load),
        (Call, Return),
        (Call, Call),
        (Call, Project),
        (Call, Jump),
        (Project, Project),
        (Jump, Param),
        (Br, Param),
        (Br, Iconst),
        (Fmul, Fadd),
        (Fadd, Fmul),
        (Fadd, Return),
        (Fma, Fma),
    ]
};

static PAIR_TOKEN: [[u8; Op::COUNT]; Op::COUNT] = {
    let mut tokens = [[0; Op::COUNT]; Op::COUNT];
    let mut i = 0;
    let mut token = PAIR;
    while i < PAIRS.len() {
        let (a, b) = PAIRS[i];
        tokens[token_index(a.to_byte())][token_index(b.to_byte())] = token;
        token = token.wrapping_add(1);
        i += 1;
    }
    tokens
};

fn put_ops(out: &mut impl Output, mut ops: &[u8]) {
    while let Some((&op, rest)) = ops.split_first() {
        let run = rest.iter().zip(2..=u8::MAX).take_while(|&(&x, _)| x == op)
            .last().map_or(1, |(_, n)| n);
        if run >= 4 {
            out.write_bytes(&[RUN, run, op]);
            ops = ops.split_at(usize::from(run)).1;
        } else if let Some((&next, tail)) = rest.split_first() {
            let token = PAIR_TOKEN.get(usize::from(op))
                .and_then(|row| row.get(usize::from(next))).copied();
            if let Some(token @ 1..) = token {
                out.write_bytes(&[token]);
                ops = tail;
            } else {
                out.write_bytes(&[op]);
                ops = rest;
            }
        } else {
            out.write_bytes(&[op]);
            ops = rest;
        }
    }
}

fn get_ops<A: Allocator>(col: Column<'_>, dst: &mut Vec<u8, A>) -> Result<()> {
    let mut bytes = col.bytes;
    while !bytes.is_empty() {
        let [token] = read_bytes::<1>(&mut bytes)?;
        let left = col.n - dst.len();
        if token >= PAIR {
            if left < 2 {
                return Err(Error::CorruptStream);
            }
            let &(a, b) = PAIRS.get(usize::from(token - PAIR)).ok_or(Error::InvalidOpcode)?;
            dst.extend_from_slice(&[a.to_byte(), b.to_byte()]);
        } else if token == RUN {
            let [count, opcode] = read_bytes::<2>(&mut bytes)?;
            let n = usize::from(count);
            if Op::from_byte(opcode).is_none() {
                return Err(Error::InvalidOpcode);
            }
            if n < 4 || n > left {
                return Err(Error::CorruptStream);
            }
            dst.resize(dst.len() + n, opcode);
        } else {
            if Op::from_byte(token).is_none() {
                return Err(Error::InvalidOpcode);
            }
            if left == 0 {
                return Err(Error::CorruptStream);
            }
            dst.push(token);
        }
    }
    if dst.len() != col.n {
        return Err(Error::CorruptStream);
    }
    Ok(())
}

fn put_flags(out: &mut impl Output, mut flags: &[u8]) {
    if flags.iter().all(|&b| b == 0) {
        return;
    }
    while let Some((&flag, rest)) = flags.split_first() {
        out.write_bytes(&[flag]);
        if flag == 0 {
            let n = rest.iter().zip(2..=u8::MAX).take_while(|&(&x, _)| x == 0)
                .last().map_or(1, |(_, n)| n);
            out.write_bytes(&[n]);
            flags = flags.split_at(usize::from(n)).1;
        } else {
            flags = rest;
        }
    }
}

fn get_flags<A: Allocator>(col: Column<'_>, dst: &mut Vec<u8, A>) -> Result<()> {
    let mut bytes = col.bytes;
    if bytes.is_empty() {
        dst.resize(col.n, 0);
        return Ok(());
    }
    while !bytes.is_empty() {
        let [flag] = read_bytes::<1>(&mut bytes)?;
        let n = if flag == 0 {
            let [count] = read_bytes::<1>(&mut bytes)?;
            usize::from(count)
        } else {
            1
        };
        if n == 0 || n > col.n - dst.len() {
            return Err(Error::CorruptStream);
        }
        dst.resize(dst.len() + n, flag);
    }
    if dst.len() != col.n {
        return Err(Error::CorruptStream);
    }
    Ok(())
}

// Sparse bitset over all u16 types. Only occupied words need storage, at
// most one per palette entry plus the first type that forces raw encoding.
struct PaletteSet {
    word: [u16; 1024],
    bits: [u64; 257],
    used: usize,
}

impl PaletteSet {
    fn new() -> Self {
        Self { word: [u16::MAX; 1024], bits: [0; 257], used: 0 }
    }

    fn insert(&mut self, ty: u16) -> Result<bool> {
        let id = self.word.get_mut(usize::from(ty >> 6)).ok_or(Error::BadPaletteIndex)?;
        if *id == u16::MAX {
            let Ok(value) = u16::try_from(self.used) else { return Err(Error::CountOverflow) };
            *id = value;
            self.used += 1;
        }
        let word = self.bits.get_mut(usize::from(*id)).ok_or(Error::BadPaletteIndex)?;
        let bit = 1u64 << (ty & 63);
        let fresh = *word & bit == 0;
        *word |= bit;
        Ok(fresh)
    }
}

// A nonempty column starts with the u16 palette size (0 means raw).
// A singleton needs only the palette itself. Indices are low nibble first.
fn put_types(out: &mut impl Output, tys: &[u16]) -> Result<()> {
    if tys.is_empty() {
        return Ok(());
    }
    let mut palette = [0u16; 256];
    let mut seen = PaletteSet::new();
    let mut n = 0;
    for &ty in tys {
        if seen.insert(ty)? {
            if n == 256 {
                out.write_bytes(&0u16.to_le_bytes());
                for &t in tys {
                    out.write_bytes(&t.to_le_bytes());
                }
                return Ok(());
            }
            *palette.get_mut(n).ok_or(Error::BadPaletteIndex)? = ty;
            n += 1;
        }
    }
    let Ok(size) = u16::try_from(n) else { return Err(Error::CountOverflow) };
    out.write_bytes(&size.to_le_bytes());
    let palette = palette.get(..n).ok_or(Error::BadPaletteIndex)?;
    for &ty in palette {
        out.write_bytes(&ty.to_le_bytes());
    }
    if n == 1 {
        return Ok(());
    }
    // Rank within occupied words gives a dense key. Map it back to
    // first-use order so the wire encoding stays byte-for-byte stable.
    let mut start = [0u8; 256];
    let mut count = 0u32;
    let occupied = seen.bits.get(..seen.used).ok_or(Error::BadPaletteIndex)?;
    for (slot, &bits) in start.iter_mut().zip(occupied) {
        // Each word is nonempty, so its first index is at most 255.
        let Ok(value) = u8::try_from(count) else { return Err(Error::CountOverflow) };
        *slot = value;
        count += bits.count_ones();
    }
    let rank = |ty: u16| -> Option<usize> {
        let id = usize::from(*seen.word.get(usize::from(ty >> 6))?);
        let below = (1u64 << (ty & 63)) - 1;
        let base = *start.get(id)?;
        let bits = *occupied.get(id)?;
        Some(usize::from(base) + crate::index((bits & below).count_ones()))
    };
    let mut by_rank = [0u8; 256];
    for (i, &ty) in (0..=u8::MAX).zip(palette) {
        *rank(ty).and_then(|r| by_rank.get_mut(r)).ok_or(Error::BadPaletteIndex)? = i;
    }
    let index = |ty| rank(ty).and_then(|r| by_rank.get(r)).copied().ok_or(Error::BadPaletteIndex);
    if n <= 16 {
        let mut values = tys.iter().copied();
        while let Some(lo) = values.next() {
            let low = index(lo)?;
            let hi = match values.next() {
                Some(next) => index(next)? << 4,
                None => 0,
            };
            out.write_bytes(&[low | hi]);
        }
    } else {
        for &ty in tys {
            out.write_bytes(&[index(ty)?]);
        }
    }
    Ok(())
}

fn get_types<A: Allocator>(col: Column<'_>, dst: &mut Vec<u16, A>, compounds: usize) -> Result<()> {
    if col.n == 0 {
        return col.exact(0);
    }
    let mut bytes = col.bytes;
    let n = usize::from(u16::from_le_bytes(read_bytes(&mut bytes)?));
    if n > 256 || n > col.n {
        return Err(Error::CorruptStream);
    }
    let valid =
        |ty: Ty| ty.is_valid() && ty.compound_row().map_or(true, |r| crate::index(r) < compounds);
    if n == 0 {
        col.exact(2 + 2 * col.n)?;
        for pair in bytes.chunks_exact(2) {
            let Ok(pair) = pair.try_into() else { return Err(Error::Truncated) };
            let ty = u16::from_le_bytes(pair);
            if !valid(Ty(ty)) {
                return Err(Error::InvalidType);
            }
            dst.push(ty);
        }
        return Ok(());
    }
    let mut palette = [0u16; 256];
    let mut seen = PaletteSet::new();
    let palette = palette.get_mut(..n).ok_or(Error::BadPaletteIndex)?;
    for slot in palette.iter_mut() {
        let ty = u16::from_le_bytes(read_bytes(&mut bytes)?);
        if !valid(Ty(ty)) || !seen.insert(ty)? {
            return Err(Error::InvalidType);
        }
        *slot = ty;
    }
    let payload = if n == 1 {
        0
    } else if n <= 16 {
        crate::arith::ceil_div_usize(col.n, 2)
    } else {
        col.n
    };
    col.exact(2 + 2 * n + payload)?;
    let lookup = |index: u8| palette.get(usize::from(index)).copied().ok_or(Error::BadPaletteIndex);
    if n == 1 {
        dst.resize(col.n, lookup(0)?);
    } else if n <= 16 {
        for &b in take(&mut bytes, col.n / 2)? {
            dst.extend_from_slice(&[lookup(b & 15)?, lookup(b >> 4)?]);
        }
        if col.n % 2 != 0 {
            // A nonzero high padding nibble puts this outside every nibble palette.
            let [last] = read_bytes::<1>(&mut bytes)?;
            dst.push(lookup(last)?);
        }
    } else {
        for &b in bytes {
            dst.push(lookup(b)?);
        }
    }
    Ok(())
}

// Avoid an all-zero stream of group tags and lanes for absent locations
// and memory facts. The directory still charges the full decoded length.
fn put_optional(out: &mut impl Output, values: &[u32]) -> Result<()> {
    if values.iter().any(|&v| v != 0) {
        put_rows(out, values)?;
    }
    Ok(())
}

fn get_optional<A: Allocator>(col: Column<'_>, dst: &mut Vec<u32, A>) -> Result<()> {
    if col.bytes.is_empty() {
        dst.resize(col.n, 0);
        return Ok(());
    }
    let mut prev = 0u32;
    get_words(col, dst, |v| {
        prev = prev.wrapping_add(unzig(v));
        prev
    })
}

macro_rules! encode {
    (ops, u8, $v:ident, $out:ident) => {
        put_ops(&mut $out, $v.ops)
    };
    (flags, u8, $v:ident, $out:ident) => {
        put_flags(&mut $out, $v.flags)
    };
    (data, u32, $v:ident, $out:ident) => {
        put_groups(&mut $out, $v.data.iter().copied().map(data_transform::<true>($v.ops)))?
    };
    (extra, u32, $v:ident, $out:ident) => {
        put_groups(&mut $out, $v.extra.iter().copied().map(extra_transform($v.ops, $v.data)))?
    };
    (attrs, u32, $v:ident, $out:ident) => {
        put_optional(&mut $out, $v.attrs)?
    };
    (locs, u32, $v:ident, $out:ident) => {
        put_optional(&mut $out, $v.locs)?
    };
    ($name:ident, u8, $v:ident, $out:ident) => {
        $out.write_bytes($v.$name)
    };
    (tys, u16, $v:ident, $out:ident) => {
        put_types(&mut $out, $v.tys)?
    };
    // Unlike tys, this count is independent of the instruction stream.
    // Require at least one input byte per member even for a constant list.
    (compound_tys, u16, $v:ident, $out:ident) => {
        put_groups(&mut $out, $v.compound_tys.iter().copied().map(u32::from))?
    };
    ($name:ident, $ty:ident, $v:ident, $out:ident) => {
        put_rows(&mut $out, $v.$name)?
    };
}

macro_rules! check {
    (ops, u8, $c:expr) => {
        if crate::arith::ceil_div_usize($c.n, 85) > $c.bytes.len() || $c.bytes.len() > $c.n {
            return Err(Error::CorruptStream);
        }
    };
    (flags, u8, $c:expr) => {
        if $c.bytes.len() > 2 * $c.n {
            return Err(Error::CorruptStream);
        }
    };
    (attrs, u32, $c:expr) => {
        if !$c.bytes.is_empty() {
            $c.check_groups($c.n)?;
        }
    };
    (locs, u32, $c:expr) => {
        if !$c.bytes.is_empty() {
            $c.check_groups($c.n)?;
        }
    };
    ($name:ident, u8, $c:expr) => {
        $c.exact($c.n)?
    };
    (compound_tys, u16, $c:expr) => {
        $c.check_groups($c.n)?
    };
    (tys, u16, $c:expr) => {
        if $c.n == 0 {
            $c.exact(0)?;
        } else if $c.bytes.len() < 4 || $c.bytes.len() > 514 + 2 * $c.n {
            return Err(Error::CorruptStream);
        }
    };
    ($name:ident, $ty:ident, $c:expr) => {{
        const _: () = assert!(size_of::<$ty>() % 4 == 0 && size_of::<$ty>() <= 64);
        $c.check_groups($c.n * size_of::<$ty>() / 4)?;
    }};
}

macro_rules! decode {
    (ops, u8, $d:ident, $f:ident) => {
        get_ops($d.ops, &mut $f.ops)?
    };
    (flags, u8, $d:ident, $f:ident) => {
        get_flags($d.flags, &mut $f.flags)?
    };
    (data, u32, $d:ident, $f:ident) => {
        get_words($d.data, &mut $f.data, data_transform::<false>(&$f.ops))?
    };
    (extra, u32, $d:ident, $f:ident) => {
        get_words($d.extra, &mut $f.extra, extra_transform(&$f.ops, &$f.data))?
    };
    ($name:ident, u8, $d:ident, $f:ident) => {
        $f.$name.extend_from_slice($d.$name.bytes)
    };
    (tys, u16, $d:ident, $f:ident) => {
        get_types($d.tys, &mut $f.tys, $d.compounds.n)?
    };
    (compound_tys, u16, $d:ident, $f:ident) => {
        $d.compound_tys.groups($d.compound_tys.n, |v| {
            let Ok(ty) = u16::try_from(v) else { return Err(Error::InvalidType) };
            $f.compound_tys.push(ty);
            Ok(())
        })?
    };
    ($name:ident, u32, $d:ident, $f:ident) => {
        get_optional($d.$name, &mut $f.$name)?
    };
    ($name:ident, $ty:ident, $d:ident, $f:ident) => {
        get_rows($d.$name, &mut $f.$name)?
    };
}

fn next_column<'a>(
    dir: &mut &[u8],
    payload: &mut &'a [u8],
    total: &mut usize,
    width: usize,
) -> Result<Column<'a>> {
    let Ok(n) = usize::try_from(read_word(dir)?) else { return Err(Error::CountOverflow) };
    let Ok(len) = usize::try_from(read_word(dir)?) else { return Err(Error::CountOverflow) };
    charge(total, n, width)?;
    if len > 2 * LIMIT {
        return Err(Error::CountOverflow);
    }
    let bytes = take(payload, len)?;
    if take(payload, (4 - len % 4) % 4)?.iter().any(|&b| b != 0) {
        return Err(Error::CorruptStream);
    }
    Ok(Column { n, bytes })
}

macro_rules! wire {
    ($($(#[$meta:meta])* $name:ident: $ty:ident,)*) => {
        struct Directory<'a> {
            $( $name: Column<'a>, )*
        }

        /// Packs a structurally valid function into the caller's allocator.
        pub fn pack_lir<A: Allocator>(view: &View<'_>, alloc: A) -> Result<Bytes<u8, A>> {
            let mut total = 0;
            $( charge(&mut total, view.$name.len(), size_of::<$ty>())?; )*
            validate(*view)?;
            // At most five bytes per two decoded bytes (grouped u16),
            // plus the palette, spare lanes, load guard and alignment.
            const _: () = assert!(HEADER + 3 * LIMIT + 528 * COLUMNS + DIGEST <= crate::index(u32::MAX));
            let mut capacity = HEADER;
            $(
                encode!($name, $ty, view, capacity);
                capacity = capacity.next_multiple_of(4);
            )*
            capacity += DIGEST;
            let Ok(mut out) = Bytes::try_with_capacity_in(capacity, alloc) else { return Err(Error::AllocationFailed) };
            out.extend_from_slice(MAGIC);
            out.extend_from_slice(&[VERSION, 0]);
            out.extend_from_slice(&persist::SCHEMA.0.0);
            out.extend_from_slice(&view.head.ptr_bits.to_le_bytes());
            out.extend_from_slice(&view.head.sig.to_le_bytes());
            out.extend_from_slice(&view.head.attrs.to_le_bytes());
            out.extend_from_slice(&wire_count(COLUMNS)?.to_le_bytes());
            out.resize(HEADER, 0);
            let mut at = PREFIX;
            $(
                let start = out.len();
                encode!($name, $ty, view, out);
                let len = out.len() - start;
                let desc = out.get_mut(at..at + 8).ok_or(Error::CorruptStream)?;
                let (count, length) = desc.split_at_mut(4);
                count.copy_from_slice(&wire_count(view.$name.len())?.to_le_bytes());
                length.copy_from_slice(&wire_count(len)?.to_le_bytes());
                at += 8;
                out.resize(out.len().next_multiple_of(4), 0);
            )*
            if at != HEADER || out.len().checked_add(DIGEST) != Some(capacity) {
                return Err(Error::CorruptStream);
            }
            let digest = blaze_blake3::hash(&out);
            out.extend_from_slice(digest.get(..DIGEST).ok_or(Error::CorruptStream)?);
            Ok(out)
        }

        /// Checks all descriptors, the decoded size budget and the digest
        /// before reserving each nonempty Func column once in `alloc`.
        pub fn unpack_lir_in<A: Allocator + Copy>(buffer: &[u8], alloc: A) -> Result<Func<A>> {
            if buffer.get(..6).ok_or(Error::Truncated)? != MAGIC { return Err(Error::BadMagic); }
            if buffer.len() < HEADER { return Err(Error::Truncated); }
            let mut payload = buffer;
            let mut header = take(&mut payload, HEADER)?;
            take(&mut header, MAGIC.len())?;
            let [version, flags] = read_bytes::<2>(&mut header)?;
            if version != VERSION { return Err(Error::UnsupportedVersion); }
            if flags != 0 { return Err(Error::CorruptStream); }
            if take(&mut header, 32)? != persist::SCHEMA.0.0 {
                return Err(Error::SchemaMismatch);
            }
            let head = Head {
                ptr_bits: read_word(&mut header)?,
                sig: read_word(&mut header)?,
                attrs: read_word(&mut header)?,
            };
            if usize::try_from(read_word(&mut header)?) != Ok(COLUMNS) {
                return Err(Error::SchemaMismatch);
            }
            let mut dir = header;
            let mut total = 0;
            let d = Directory {
                $( $name: next_column(&mut dir, &mut payload, &mut total, size_of::<$ty>())?, )*
            };
            if payload.len() < DIGEST { return Err(Error::Truncated); }
            if payload.len() > DIGEST { return Err(Error::TrailingBytes); }
            let n = d.ops.n;
            if n == 0 || d.flags.n != n || d.tys.n != n || d.data.n != n || d.attrs.n != n
                || d.locs.n != n || d.block_kinds.n != d.block_starts.n
                || d.block_starts.n == 0 || d.block_starts.n > n || crate::index(head.sig) >= d.sigs.n
                || d.compounds.n > d.compound_tys.n || (d.compounds.n == 0 && d.compound_tys.n != 0)
                || (d.span_scopes.n != 0 && d.span_scopes.n != d.spans.n)
                || (d.span_inlined.n != 0 && d.span_inlined.n != d.spans.n)
                || !matches!(head.ptr_bits, 32 | 64) || head.attrs & !crate::func::FnAttrs::ALL != 0
            {
                return Err(Error::CorruptStream);
            }
            $( check!($name, $ty, d.$name); )*
            let content = buffer.get(..buffer.len() - DIGEST).ok_or(Error::Truncated)?;
            if blaze_blake3::hash(content).get(..DIGEST) != Some(payload) {
                return Err(Error::CorruptStream);
            }
            let mut f = Func::new_in(head, alloc);
            $(
                let Ok(()) = f.$name.try_reserve_exact(d.$name.n) else {
                    return Err(Error::AllocationFailed);
                };
                decode!($name, $ty, d, f);
            )*
            validate(f.view())?;
            Ok(f)
        }
    };
}

columns!(wire);

// Like persist::read, admit structure without allocating dominance/CFG
// scratch. Also check flag classes, result presence and enum-valued immediates
// which the verifier normally checks only during semantic verification.
fn validate(view: View<'_>) -> Result<()> {
    use crate::{Ordering, Res, gpu_barrier};

    // Bound the verifier's work even for forged overlapping ranges.
    let mut work = crate::size64(LIMIT);
    let mut spend = |cost: u64| -> Result<()> {
        work = work.checked_sub(cost).ok_or(Error::CountOverflow)?;
        Ok(())
    };
    for r in view.datas {
        spend(u64::from(r.relocs_len) + u64::from(r.positions_len))?;
        // After checking sorted positions, structure uses partition_point
        // per relocation: ceil(log2(len)) halvings and a final comparison.
        if r.positions_len != 0 {
            let probes = u32::BITS - (r.positions_len - 1).leading_zeros() + 1;
            spend(u64::from(r.relocs_len) * u64::from(probes))?;
        }
    }
    for r in view.intrinsics {
        spend(u64::from(r.name_len))?;
    }
    for r in view.asms {
        spend(u64::from(r.pieces_len) + u64::from(r.operands_len) + u64::from(r.clobbers_len))?;
        let pieces = view
            .asm_pieces
            .get(crate::index(r.pieces_first)..)
            .and_then(|s| s.get(..crate::index(r.pieces_len)))
            .ok_or(Error::CorruptStream)?;
        for p in pieces {
            if p.kind == AsmPieceRec::TEXT {
                spend(u64::from(p.b))?;
            }
        }
        let operands = view
            .asm_operands
            .get(crate::index(r.operands_first)..)
            .and_then(|s| s.get(..crate::index(r.operands_len)))
            .ok_or(Error::CorruptStream)?;
        for o in operands {
            spend(u64::from(o.reg_len))?;
        }
    }
    verify::structure(view).map_err(Error::InvalidData)?;
    for i in 0..view.len() {
        let op = view.op(i);
        let flags = Flags(*view.flags.get(i).ok_or(Error::CorruptStream)?);
        let info = op.info();
        if info.flags.check(flags).is_some()
            || (op == Op::AtomicLoad
                && matches!(flags.ordering(), Some(Ordering::Release | Ordering::AcqRel)))
            || (op == Op::AtomicStore
                && matches!(flags.ordering(), Some(Ordering::Acquire | Ordering::AcqRel)))
            || (matches!(op, Op::Fence | Op::GpuBarrier)
                && flags.ordering() == Some(Ordering::Relaxed))
        {
            return Err(Error::InvalidFlags(i));
        }
        let ty = Ty(*view.tys.get(i).ok_or(Error::CorruptStream)?);
        let none = ty.is_none();
        if (info.result == Res::Some && none) || (info.result == Res::None && !none) {
            return Err(Error::InvalidType);
        }
        if op == Op::Switch || op.constant_kind() != crate::op::ConstKind::None {
            verify::check_literal(&view, view.operands(i), op, ty, |_| {})
                .map_err(|rule| Error::InvalidData(verify::inst(&view, i, rule)))?;
        }
        let imm = || view.operands(i).imm();
        if (op == Op::SubgroupOp && crate::SubgroupKind::from_word(imm()).is_none())
            || (op == Op::GpuBuiltin && crate::GpuBuiltinKind::from_word(imm()).is_none())
            || (op == Op::GpuDeriv && crate::GpuDerivKind::from_word(imm()).is_none())
            || (op == Op::TexSample && crate::TexSampleKind::from_word(imm()).is_none())
            || (op == Op::RayQuery && crate::RayQueryKind::from_word(imm()).is_none())
            || (op == Op::GpuBarrier
                && (imm() & !gpu_barrier::VALID_MASK != 0
                    || imm() & gpu_barrier::SCOPE_MASK > gpu_barrier::SCOPE_DEVICE))
        {
            return Err(Error::CorruptStream);
        }
    }
    Ok(())
}

#[cfg(test)]
mod round_trips {
    use super::{pack_lir, unpack_lir_in};
    use crate::{
        BlockKind, Builder, Flags, IntCond, Op, Scalar, Ty,
        builder::{
            AsmOperand, AsmPiece, DataPosition, DataReloc, MemAttrs, Param, RegKind, Variadic,
        },
        func::{
            AsmOperandKind, AsmRec, Conv, FnAttrs, NONE, PositionField, RefKind, SCOPE_IN,
            SlotKind, VarRec,
        },
        persist, verify_in,
    };
    use blaze_format::SpanRef;
    use blaze_ids::ContentId;
    use blaze_own::testing::TestHeap;

    fn entry(params: &[Param], rets: &[Param]) -> Builder<TestHeap> {
        let mut b = Builder::<TestHeap>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, params, rets);
        b.set_signature(sig);
        let block = b.create_block(BlockKind::Normal);
        b.begin(block);
        b
    }

    fn round_trip(b: Builder<TestHeap>) -> usize {
        let func = b.finish_checked().unwrap();
        let view = func.view();
        let packed = pack_lir(&view, TestHeap).unwrap();
        let decoded = unpack_lir_in(&packed, TestHeap).unwrap();
        assert_eq!(decoded.view(), view);
        verify_in(decoded.view(), TestHeap).unwrap();
        packed.len()
    }

    #[test]
    fn empty_body_and_tiny_literal() {
        // Even an empty body needs an entry block and terminator to pass structure().
        let mut empty = entry(&[], &[]);
        empty.ret(&[]);
        round_trip(empty);

        let mut tiny = entry(&[], &[Param::of(Ty::I128)]);
        let literal = tiny.iconst(Ty::I128, 0xffff_ffff_8000_0000_0000_0000_00ff_ffff);
        tiny.ret(&[literal]);
        round_trip(tiny);
    }

    #[test]
    fn conditional_with_cold_exit() {
        let mut b = entry(&[Param::of(Ty::I1)], &[]);
        let condition = b.param(Ty::I1);
        let cold = b.create_block(BlockKind::Cold);
        let done = b.create_block(BlockKind::Normal);
        b.br(Flags::EXPECT_FALSE, condition, (cold, &[]), (done, &[]));
        b.begin(cold);
        b.trap(1);
        b.begin(done);
        b.ret(&[]);
        round_trip(b);
    }

    #[test]
    fn loop_carried_block_argument() {
        let mut b = entry(&[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        let limit = b.param(Ty::I32);
        let zero = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I32, 1);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.jump((body, &[zero]));
        b.begin(body);
        let index = b.param(Ty::I32);
        let next = b.binary(Op::Add, Flags::NONE, index, one);
        let again = b.icmp(IntCond::Ult, next, limit);
        b.br(Flags::EXPECT_TRUE, again, (body, &[next]), (exit, &[next]));
        b.begin(exit);
        let result = b.param(Ty::I32);
        b.ret(&[result]);
        round_trip(b);
    }

    #[test]
    fn direct_call_with_abi_facts() {
        let mut b = entry(&[], &[Param::of(Ty::I64)]);
        let mut arg = Param::of(Ty::I8);
        arg.facts.range = Some((1, 64));
        let sig = b.sig(Conv::SysV64, Variadic::No, &[arg], &[Param::of(Ty::I64)]);
        let callee = b.reference(RefKind::Func, 0xabcd_1234);
        let value = b.iconst(Ty::I8, 42);
        let result = b.call(Flags::COLD, callee, sig, &[value]);
        b.ret(&[result]);
        round_trip(b);
    }

    #[test]
    fn vectors_compounds_and_side_tables() {
        let mut b = entry(&[], &[Param::of(Ty::I32)]);
        b.set_attrs(FnAttrs(FnAttrs::NOUNWIND));
        b.set_features("+avx2,+fma");
        let span = SpanRef { anchor: ContentId([37; 32]), index: 9 };
        let scope = b.scope(NONE);
        let inlined = b.inlined(NONE, span);
        b.set_loc_in(span, SCOPE_IN + scope, inlined);
        let slot = b.slot(4, 2, SlotKind::Named);
        b.variable(VarRec {
            binding: 7,
            slot: slot.0,
            pointer: NONE,
            scope,
            param: 0,
            ty: ContentId([83; 32]),
        });
        let void = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.intrinsic("llvm.x86.sse2.pause", void);
        b.asm_block(
            &[AsmPiece::Text("inc "), AsmPiece::Operand { index: 0, modifier: None }],
            &[AsmOperand {
                kind: AsmOperandKind::InOut,
                reg: "reg",
                reg_kind: RegKind::Class,
                aux: 0,
            }],
            AsmRec::NOMEM,
            "",
        );
        let target = b.reference(RefKind::Func, 77);
        let data = b.data_with_positions(
            &[1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            3,
            &[DataReloc { offset: 8, target, addend: -4 }],
            &[DataPosition { offset: 4, item: u128::MAX, site: 22, field: PositionField::Line }],
        );
        let ptr = b.data_addr(data);
        let loaded = b.load(Ty::I32, Flags::NONE, ptr, 0, MemAttrs::aligned(2));
        let ty = Ty::vector(Scalar::I32, 4).unwrap();
        let vector = b.vconst(ty, &[0, 255, 0x8000_0000, u32::MAX]);
        let lane = b.extract(vector, 3);
        let pair = b.overflow(Op::UaddOverflow, loaded, lane);
        let result = b.project(pair, 0);
        b.ret(&[result]);
        round_trip(b);
    }

    #[test]
    fn multi_block_integer_mix_compresses_at_least_threefold() {
        for blocks in [8, 20] {
            let word = Param::of(Ty::I32);
            let mut b = entry(&[word], &[word]);
            for block in 0..blocks {
                // Each block takes a running hash, mixes it with a new salt, and
                // forwards it. One parameter + two literals + 96 ALU ops + one exit.
                let mut state = b.param(Ty::I32);
                let salt = b.iconst(Ty::I32, 0x9e37_79b9 + block as u128);
                let shift = b.iconst(Ty::I32, 13);
                for _ in 0..24 {
                    let rotated = b.binary(Op::Rotl, Flags::NONE, state, shift);
                    let keyed = b.binary(Op::Xor, Flags::NONE, rotated, salt);
                    let mixed = b.binary(Op::Mul, Flags::NONE, keyed, salt);
                    state = b.binary(Op::Add, Flags::NONE, state, mixed);
                }
                if block + 1 == blocks {
                    b.ret(&[state]);
                } else {
                    let next = b.create_block(BlockKind::Normal);
                    b.jump((next, &[state]));
                    b.begin(next);
                }
            }
            assert_eq!(b.view().ops.len(), blocks * 100);
            let raw = persist::to_bytes_in(&b.view(), TestHeap).len();
            let packed = round_trip(b);
            assert!(packed * 3 <= raw, "{blocks} blocks: {packed} packed bytes, {raw} raw");
        }
    }
}

#[cfg(test)]
mod codec_tests {
    use super::*;
    use crate::{BlockKind, Builder, builder::Variadic, func::Conv};
    use blaze_own::testing::TestHeap;

    fn sample() -> Bytes<u8, TestHeap> {
        let mut b = Builder::<TestHeap>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.iconst(Ty::I32, 0x1234_5678);
        b.binary(Op::Add, Flags::NUW, x, x);
        b.ret(&[]);
        pack_lir(&b.finish_checked().unwrap().view(), TestHeap).unwrap()
    }

    fn reject(bytes: &[u8]) -> Error {
        unpack_lir_in(bytes, TestHeap).unwrap_err()
    }

    fn start(bytes: &[u8], column: usize) -> usize {
        let mut offset = HEADER;
        for i in 0..column {
            offset += (word(&bytes[PREFIX + 8 * i + 4..]) as usize).next_multiple_of(4);
        }
        offset
    }

    // Recompute the digest to exercise individual checks on untrusted data.
    fn tamper(column: usize, index: usize, value: u8) -> Error {
        let mut bytes = sample();
        let at = start(&bytes, column) + index;
        bytes[at] = value;
        let end = bytes.len() - DIGEST;
        let hash = blaze_blake3::hash(&bytes[..end]);
        bytes[end..].copy_from_slice(&hash[..DIGEST]);
        reject(&bytes)
    }

    #[test]
    fn unbuilt_function_is_not_a_verified_empty_body() {
        let f = Func::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, TestHeap);
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
    }

    #[test]
    fn one_allocation_per_nonempty_column_and_none_on_bad_counts() {
        use blaze_own::testing::FailAt;
        let mut bytes = sample();
        let counter = FailAt::never(TestHeap);
        let decoded = unpack_lir_in(&bytes, &counter).unwrap();
        let columns = decoded.view().lengths().iter().filter(|(_, n)| *n > 0).count();
        assert_eq!(counter.seen(), columns);
        let encoder = FailAt::never(TestHeap);
        assert_eq!(pack_lir(&decoded.view(), &encoder).unwrap().as_slice(), bytes.as_slice());
        assert_eq!(encoder.seen(), 1);
        encoder.fail_at(1);
        assert!(matches!(pack_lir(&decoded.view(), &encoder), Err(Error::AllocationFailed)));
        for i in 0..columns {
            let fail = FailAt::at(TestHeap, i);
            assert!(matches!(unpack_lir_in(&bytes, &fail), Err(Error::AllocationFailed)));
        }
        bytes[PREFIX..PREFIX + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        let fail = FailAt::at(TestHeap, 0);
        assert!(matches!(unpack_lir_in(&bytes, &fail), Err(Error::CountOverflow)));
        assert_eq!(fail.seen(), 0);
    }

    #[test]
    fn framing_and_budgets() {
        let mut bytes = sample();
        for n in 0..bytes.len() {
            assert!(unpack_lir_in(&bytes[..n], TestHeap).is_err(), "accepted {n} bytes");
        }
        bytes.push(0);
        assert_eq!(reject(&bytes), Error::TrailingBytes);
        assert_eq!(bytes.pop(), Some(0));
        for (i, expected) in [
            (0, Error::BadMagic),
            (6, Error::UnsupportedVersion),
            (7, Error::CorruptStream),
            (8, Error::SchemaMismatch),
            (HEADER, Error::CorruptStream),
            (bytes.len() - 1, Error::CorruptStream),
        ] {
            bytes[i] ^= 1;
            assert_eq!(reject(&bytes), expected);
            bytes[i] ^= 1;
        }
        bytes[PREFIX..PREFIX + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(reject(&bytes), Error::CountOverflow);
        let mut total = LIMIT - 3;
        assert_eq!(charge(&mut total, 1, 4), Err(Error::CountOverflow));
    }

    #[test]
    fn reject_forged_columns() {
        assert_eq!(tamper(0, 0, RUN - 1), Error::InvalidOpcode);
        // Flags are a one-zero run, one Add flag, then another zero run.
        assert_eq!(tamper(1, 2, Flags::VOLATILE.0), Error::InvalidFlags(1));
        assert_eq!(tamper(1, 1, 255), Error::CorruptStream);
        // Two palette entries, I32 and NONE. Reserved bit 13 is invalid.
        assert_eq!(tamper(2, 3, 0x20), Error::InvalidType);
        // The type is legal, but narrowing the palette leaves high bits in the literal.
        assert!(matches!(tamper(2, 2, Ty::I8.0 as u8), Error::InvalidData(_)));
        assert_eq!(tamper(2, 4, Ty::I32.0 as u8), Error::InvalidType);
        assert_eq!(tamper(2, 6, 0x20), Error::BadPaletteIndex);
        // Three indices leave the last high nibble unused, even for an in-range index.
        assert_eq!(tamper(2, 7, 0x11), Error::BadPaletteIndex);
        assert_eq!(tamper(3, 0, 255), Error::CorruptStream);
        assert!(matches!(tamper(8, 0, 255), Error::InvalidData(_)));
    }

    #[test]
    fn literal_padding_and_widths_are_checked_before_packing() {
        let mut b = Builder::<TestHeap>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.iconst(Ty::I8, 255);
        let half = b.fconst(Ty::F16, 0xffff);
        let vector = b.vconst(Ty::vector(crate::Scalar::I1, 4).unwrap(), &[15]);
        let full_ty = Ty::vector(crate::Scalar::I8, 4).unwrap();
        let full = b.vconst(full_ty, &[u32::MAX]);
        let wide = b.iconst(Ty::I64, 1u128 << 32);
        let quad = b.fconst(Ty::F128, u128::MAX);
        let null = b.null();
        b.switch(x, (exit, &[]), &[(u128::MAX, (exit, &[]))]);
        b.begin(exit);
        b.ret(&[]);
        let mut f = b.finish_checked().unwrap();
        let bytes = pack_lir(&f.view(), TestHeap).unwrap();
        assert_eq!(unpack_lir_in(&bytes, TestHeap).unwrap().view(), f.view());

        f.data[half.index()] |= 1 << 16;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
        f.data[half.index()] = 0xffff;
        let at = f.data[vector.index()] as usize;
        f.extra[at] |= 16;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
        f.extra[at] = 15;
        f.tys[full.index()] = full_ty.with_elem(crate::Scalar::Sampler).0;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
        f.tys[full.index()] = full_ty.0;
        let at = f.data[wide.index()] as usize + 1;
        f.extra[at] = 0;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
        f.extra[at] = 1;
        f.tys[quad.index()] = Ty::I128.0;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
        f.tys[quad.index()] = Ty::F128.0;
        f.tys[null.index()] = Ty::I64.0;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
        f.tys[null.index()] = Ty::PTR.0;
        // Scrutinee, default block, zero arguments, case count, first case.
        let at = f.data[f.view().terminator(entry)] as usize + 4;
        assert_eq!(f.extra[at], 255);
        f.extra[at] |= 256;
        assert!(matches!(pack_lir(&f.view(), TestHeap), Err(Error::InvalidData(_))));
    }

    #[test]
    fn every_tag_and_partial_group() {
        let boundaries = [0, 1, 255, 256, 65535, 65536, 0xff_ffff, 0x100_0000, u32::MAX];
        for n in 0..=boundaries.len() {
            let mut packed = Bytes::<u8, TestHeap>::new_in(TestHeap);
            put_groups(&mut packed, boundaries[..n].iter().copied()).unwrap();
            let col = Column { n, bytes: &packed };
            col.check_groups(n).unwrap();
            let mut values = Vec::with_capacity_in(n, TestHeap);
            get_words(col, &mut values, |x| x).unwrap();
            assert_eq!(values.as_slice(), &boundaries[..n]);
            if n % 4 != 0 {
                let spare = packed.len() - 5;
                packed[spare] = 1;
                let bad = Column { n, bytes: &packed };
                assert_eq!(bad.check_groups(n), Err(Error::CorruptStream));
            }
        }
        for tag in 0..=255usize {
            let mut words = [0; 4];
            for (i, w) in words.iter_mut().enumerate() {
                *w = u32::MAX >> (24 - 8 * ((tag >> (2 * i)) & 3));
                assert_eq!(unzig(zig(*w)), *w);
            }
            for n in 1..=4 {
                let mut packed = Bytes::<u8, TestHeap>::new_in(TestHeap);
                put_groups(&mut packed, words[..n].iter().copied()).unwrap();
                if n == 4 {
                    assert_eq!(packed[0] as usize, tag);
                }
                let col = Column { n, bytes: &packed };
                col.check_groups(n).unwrap();
                let mut values = Vec::with_capacity_in(n, TestHeap);
                get_words(col, &mut values, |x| x).unwrap();
                assert_eq!(values.as_slice(), &words[..n]);
                let last = packed.len() - 1;
                packed[last] = 1;
                assert_eq!(Column { n, bytes: &packed }.check_groups(n), Err(Error::CorruptStream));
            }
        }
    }

    #[test]
    fn every_opcode_bigram_and_long_run() {
        let mut ops = Vec::new_in(TestHeap);
        for &op in Op::ALL {
            ops.push(op.to_byte());
        }
        ops.resize(ops.len() + 700, Op::Mul.to_byte());
        for (a, b) in PAIRS {
            ops.extend_from_slice(&[a.to_byte(), b.to_byte()]);
        }
        let mut bytes = Bytes::<u8, TestHeap>::new_in(TestHeap);
        put_ops(&mut bytes, &ops);
        let mut dst = Vec::with_capacity_in(ops.len(), TestHeap);
        get_ops(Column { n: ops.len(), bytes: &bytes }, &mut dst).unwrap();
        assert_eq!(ops, dst);
        for (i, &(a, b)) in PAIRS.iter().enumerate() {
            let pair = [a.to_byte(), b.to_byte()];
            bytes.clear();
            put_ops(&mut bytes, &pair);
            assert_eq!(&bytes[..], &[PAIR + i as u8]);
            dst.clear();
            get_ops(Column { n: 2, bytes: &bytes }, &mut dst).unwrap();
            assert_eq!(dst.as_slice(), &pair);
        }
        for n in [0, 1, 2, 3, 4, 255, 1000] {
            ops.clear();
            ops.resize(n, Op::Add.to_byte());
            bytes.clear();
            put_ops(&mut bytes, &ops);
            dst.clear();
            get_ops(Column { n, bytes: &bytes }, &mut dst).unwrap();
            assert_eq!(ops, dst);
        }
        dst.clear();
        assert_eq!(get_ops(Column { n: 4, bytes: &[RUN, 4] }, &mut dst), Err(Error::Truncated));
        assert_eq!(
            get_ops(Column { n: 4, bytes: &[RUN, 4, RUN] }, &mut dst),
            Err(Error::InvalidOpcode)
        );
        assert_eq!(
            get_ops(Column { n: 1, bytes: &[RUN, 9, 0] }, &mut dst),
            Err(Error::CorruptStream)
        );
    }

    #[test]
    fn flags_cross_long_zero_runs() {
        let n = 65538;
        let mut flags = Vec::with_capacity_in(n, TestHeap);
        flags.resize(n, 0);
        let mut bytes = Bytes::<u8, TestHeap>::new_in(TestHeap);
        put_flags(&mut bytes, &flags);
        assert!(bytes.is_empty());
        flags[0] = Flags::NUW.0;
        flags[n - 1] = Flags::VOLATILE.0;
        put_flags(&mut bytes, &flags);
        let mut dst = Vec::with_capacity_in(n, TestHeap);
        get_flags(Column { n, bytes: &bytes }, &mut dst).unwrap();
        assert_eq!(flags, dst);
        dst.clear();
        assert_eq!(get_flags(Column { n, bytes: &[0] }, &mut dst), Err(Error::Truncated));
        assert_eq!(get_flags(Column { n, bytes: &[0, 0] }, &mut dst), Err(Error::CorruptStream));
    }

    #[test]
    fn palette_preserves_first_use_across_sparse_words_and_rejects_duplicates() {
        let types = [0xffff, 0x8000, 0xffc0, 0xffff, 0x8000];
        let mut bytes = Bytes::<u8, TestHeap>::new_in(TestHeap);
        put_types(&mut bytes, &types).unwrap();
        assert_eq!(&bytes[..], &[3, 0, 255, 255, 0, 128, 192, 255, 0x10, 0x02, 0x01]);
        bytes[6] = 255;
        let mut decoded = Vec::new_in(TestHeap);
        assert_eq!(
            get_types(Column { n: types.len(), bytes: &bytes }, &mut decoded, 32768),
            Err(Error::InvalidType)
        );
    }

    #[test]
    fn one_type_per_word_fills_palette_then_switches_to_raw() {
        let mut types = Vec::new_in(TestHeap);
        for i in 0..257 {
            types.push(Ty::compound(i * 64).unwrap().0);
        }
        for n in [256, 257] {
            let mut bytes = Bytes::<u8, TestHeap>::new_in(TestHeap);
            put_types(&mut bytes, &types[..n]).unwrap();
            assert_eq!(&bytes[..2], if n == 256 { &[0, 1] } else { &[0, 0] });
            let mut decoded = Vec::new_in(TestHeap);
            get_types(Column { n, bytes: &bytes }, &mut decoded, 32768).unwrap();
            assert_eq!(&decoded[..], &types[..n]);
        }
    }

    #[test]
    fn type_modes_and_odd_nibbles() {
        for n in [0, 1, 2, 3, 16, 17, 256, 257] {
            let mut types = Vec::new_in(TestHeap);
            for i in 0..n {
                types.push(Ty::compound(i as u32).unwrap().0);
            }
            if n > 0 {
                types.push(types[0]);
            }
            let mut bytes = Bytes::<u8, TestHeap>::new_in(TestHeap);
            put_types(&mut bytes, &types).unwrap();
            let count = types.len();
            let expected = match n {
                0 => 0,
                1 => 4,
                2..=16 => 2 + 2 * n + crate::arith::ceil_div_usize(count, 2),
                17..=256 => 2 + 2 * n + count,
                257.. => 2 + 2 * count,
            };
            assert_eq!(bytes.len(), expected);
            let mut decoded = Vec::with_capacity_in(count, TestHeap);
            get_types(Column { n: count, bytes: &bytes }, &mut decoded, n).unwrap();
            assert_eq!(types, decoded);
            if n == 17 {
                bytes[2 + n * 2] = 17;
                decoded.clear();
                assert_eq!(
                    get_types(Column { n: count, bytes: &bytes }, &mut decoded, n),
                    Err(Error::BadPaletteIndex)
                );
            }
        }
    }
}
