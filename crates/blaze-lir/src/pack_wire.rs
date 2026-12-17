//! BZLP01. Little-endian prefix (magic, version, flags, LIR schema, Head,
//! column count), then (row count, byte length) u32 pairs in Func order.
//! Lengths exclude zero alignment to the next word. A 16-byte BLAKE3 suffix
//! covers the entire preceding record, including the directory and padding.
//! The digest detects damage, it does not replace validation of untrusted input.
//!
//! A record admits at most 64 MiB of decoded columns. Decoding checks
//! block shape, value references, operation tags and literal widths without allocating verifier
//! scratch. Call [`crate::verify_in`] for type and dominance proofs.
//! The packed bytes can start at any address. Word alignment is relative
//! to the start of the record.

use crate::func::{
    AsmOperandRec, AsmPieceRec, AsmRec, COLUMNS, CompoundRec, DataPositionRec, DataRec,
    DataRelocRec, InlinedRec, IntrinsicRec, MemAttrsRec, ParamFactsRec, ParamRec, RangeRec, RefRec,
    SigRec, SlotRec, VarRec,
};
use crate::{Field, Flags, Func, Head, Layout, Op, Ty, VerifyError, View, persist, verify};
use alloc::vec::Vec;
use blaze_format::{Record, SpanRef, bytes_of_slice, record_at};
use blaze_own::{Alloc, LinearGuard, cap};
use core::{alloc::Allocator, fmt, mem::size_of};

pub(crate) const MAGIC: &[u8; 6] = b"BZLP01";
const VERSION: u8 = 1;
const PREFIX: usize = 56;
const HEADER: usize = PREFIX + COLUMNS * 8;
const DIGEST: usize = 16;
// Per function, summed over *decoded* columns, even those with no payload.
const LIMIT: usize = 64 << 20;

/// Failure to encode or admit a BZLP01 function.
#[derive(Debug, Clone, PartialEq, Eq)]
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
    Allocation(blaze_own::AllocFailure),
    Reserve(alloc::collections::TryReserveError),
    Row(blaze_format::FormatError),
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
            | Self::Allocation(_) | Self::Reserve(_) | Self::Row(_) => write!(f, "BZLP01: {self:?}"),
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

// The same codec measures each payload and then writes into the exact allocation.
trait Output {
    fn position(&self) -> usize;
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<()>;
    fn zeros(&mut self, n: usize) -> Result<usize>;
    fn tag_bits(&mut self, offset: usize, bits: u8) -> Result<()>;
}

impl Output for usize {
    fn position(&self) -> usize {
        *self
    }

    fn write_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        *self += bytes.len();
        Ok(())
    }

    fn zeros(&mut self, n: usize) -> Result<usize> {
        let start = *self;
        *self += n;
        Ok(start)
    }

    fn tag_bits(&mut self, offset: usize, _bits: u8) -> Result<()> {
        if offset >= *self {
            return Err(Error::CorruptStream);
        }
        Ok(())
    }
}

struct Payload<'a> {
    bytes: &'a mut [u8],
    cursor: usize,
}

impl Output for Payload<'_> {
    fn position(&self) -> usize {
        self.cursor
    }

    fn write_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        let end = self.cursor.checked_add(bytes.len()).ok_or(Error::CountOverflow)?;
        self.bytes.get_mut(self.cursor..end).ok_or(Error::CorruptStream)?.copy_from_slice(bytes);
        self.cursor = end;
        Ok(())
    }

    fn zeros(&mut self, n: usize) -> Result<usize> {
        // The destination was zero-initialized before emission.
        let start = self.cursor;
        self.cursor = start.checked_add(n).filter(|&end| end <= self.bytes.len()).ok_or(Error::CountOverflow)?;
        Ok(start)
    }

    fn tag_bits(&mut self, offset: usize, bits: u8) -> Result<()> {
        *self.bytes.get_mut(offset).ok_or(Error::CorruptStream)? |= bits;
        Ok(())
    }
}

#[cfg(test)]
impl<A: Allocator> Output for Vec<u8, A> {
    fn position(&self) -> usize {
        self.len()
    }

    fn write_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        self.extend_from_slice(bytes);
        Ok(())
    }

    fn zeros(&mut self, n: usize) -> Result<usize> {
        let start = self.len();
        self.resize(start + n, 0);
        Ok(start)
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
    let tags = out.zeros(crate::arith::ceil_div_usize(n, 4))?;
    for (i, value) in values.enumerate() {
        let len = 4 - crate::index((value | 1).leading_zeros()) / 8;
        let Ok(code) = u8::try_from(len - 1) else { return Err(Error::CountOverflow) };
        out.tag_bits(tags + i / 4, code << (2 * (i % 4)))?;
        out.write_bytes(value.to_le_bytes().get(..len).ok_or(Error::CountOverflow)?)?;
    }
    let _guard = out.zeros((4 - n % 4) % 4 + 4)?;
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
    let _consumed = take(data, usize::from(group.advance))?;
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
const ROW: usize = 64;
const _: () = assert!(ROW == blaze_format::HEADER_LEN.next_multiple_of(16));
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
            let row = record_at::<T>(&scratch.0, crate::size64(ROW)).map_err(Error::Row)?;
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
const PAIRS: [(Op, Op); 64] = [
    (Op::Param, Op::Param),
    (Op::Param, Op::Iconst),
    (Op::Param, Op::Load),
    (Op::Param, Op::Add),
    (Op::Iconst, Op::Add),
    (Op::Iconst, Op::Sub),
    (Op::Iconst, Op::Mul),
    (Op::Iconst, Op::Icmp),
    (Op::Iconst, Op::Shl),
    (Op::Iconst, Op::And),
    (Op::Iconst, Op::Return),
    (Op::Iconst, Op::Iconst),
    (Op::Add, Op::Add),
    (Op::Add, Op::Mul),
    (Op::Add, Op::Icmp),
    (Op::Add, Op::Return),
    (Op::Add, Op::Xor),
    (Op::Add, Op::Jump),
    (Op::Add, Op::Iconst),
    (Op::Add, Op::Store),
    (Op::Sub, Op::Icmp),
    (Op::Sub, Op::Add),
    (Op::Sub, Op::Return),
    (Op::Mul, Op::Add),
    (Op::Mul, Op::Sub),
    (Op::Mul, Op::Xor),
    (Op::Xor, Op::Add),
    (Op::Xor, Op::Mul),
    (Op::Shl, Op::Or),
    (Op::Lshr, Op::And),
    (Op::And, Op::Icmp),
    (Op::Or, Op::Return),
    (Op::Icmp, Op::Br),
    (Op::Icmp, Op::Select),
    (Op::Icmp, Op::Return),
    (Op::Icmp, Op::Zext),
    (Op::Select, Op::Return),
    (Op::Zext, Op::Add),
    (Op::Sext, Op::PtrAdd),
    (Op::Trunc, Op::Return),
    (Op::PtrAdd, Op::Load),
    (Op::PtrAdd, Op::Store),
    (Op::Load, Op::Load),
    (Op::Load, Op::Add),
    (Op::Load, Op::Icmp),
    (Op::Load, Op::Store),
    (Op::Load, Op::Return),
    (Op::Load, Op::PtrAdd),
    (Op::Store, Op::Store),
    (Op::Store, Op::Return),
    (Op::Store, Op::Jump),
    (Op::Store, Op::Load),
    (Op::Call, Op::Return),
    (Op::Call, Op::Call),
    (Op::Call, Op::Project),
    (Op::Call, Op::Jump),
    (Op::Project, Op::Project),
    (Op::Jump, Op::Param),
    (Op::Br, Op::Param),
    (Op::Br, Op::Iconst),
    (Op::Fmul, Op::Fadd),
    (Op::Fadd, Op::Fmul),
    (Op::Fadd, Op::Return),
    (Op::Fma, Op::Fma),
];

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

fn put_ops(out: &mut impl Output, mut ops: &[u8]) -> Result<()> {
    while let Some((&op, rest)) = ops.split_first() {
        let run = rest.iter().zip(2..=u8::MAX).take_while(|&(&x, _)| x == op)
            .last().map_or(1, |(_, n)| n);
        if run >= 4 {
            out.write_bytes(&[RUN, run, op])?;
            ops = ops.split_at(usize::from(run)).1;
        } else if let Some((&next, tail)) = rest.split_first() {
            let token = PAIR_TOKEN.get(usize::from(op))
                .and_then(|row| row.get(usize::from(next))).copied();
            if let Some(token @ 1..) = token {
                out.write_bytes(&[token])?;
                ops = tail;
            } else {
                out.write_bytes(&[op])?;
                ops = rest;
            }
        } else {
            out.write_bytes(&[op])?;
            ops = rest;
        }
    }
    Ok(())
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

fn put_flags(out: &mut impl Output, mut flags: &[u8]) -> Result<()> {
    if flags.iter().all(|&b| b == 0) {
        return Ok(());
    }
    while let Some((&flag, rest)) = flags.split_first() {
        out.write_bytes(&[flag])?;
        if flag == 0 {
            let n = rest.iter().zip(2..=u8::MAX).take_while(|&(&x, _)| x == 0)
                .last().map_or(1, |(_, n)| n);
            out.write_bytes(&[n])?;
            flags = flags.split_at(usize::from(n)).1;
        } else {
            flags = rest;
        }
    }
    Ok(())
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
                out.write_bytes(&0u16.to_le_bytes())?;
                for &t in tys {
                    out.write_bytes(&t.to_le_bytes())?;
                }
                return Ok(());
            }
            *palette.get_mut(n).ok_or(Error::BadPaletteIndex)? = ty;
            n += 1;
        }
    }
    let Ok(size) = u16::try_from(n) else { return Err(Error::CountOverflow) };
    out.write_bytes(&size.to_le_bytes())?;
    let palette = palette.get(..n).ok_or(Error::BadPaletteIndex)?;
    for &ty in palette {
        out.write_bytes(&ty.to_le_bytes())?;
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
            out.write_bytes(&[low | hi])?;
        }
    } else {
        for &ty in tys {
            out.write_bytes(&[index(ty)?])?;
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

// Keep the order of View::lengths and the uncompressed record.
const WIDTHS: [usize; COLUMNS] = [
    size_of::<u8>(), // ops
    size_of::<u8>(), // flags
    size_of::<u16>(), // tys
    size_of::<u32>(), // data
    size_of::<u32>(), // extra
    size_of::<u32>(), // attrs
    size_of::<u32>(), // locs
    size_of::<u32>(), // block_starts
    size_of::<u8>(), // block_kinds
    size_of::<CompoundRec>(), // compounds
    size_of::<u16>(), // compound_tys
    size_of::<SigRec>(), // sigs
    size_of::<ParamRec>(), // sig_params
    size_of::<ParamFactsRec>(), // param_facts
    size_of::<MemAttrsRec>(), // mem_attrs
    size_of::<RangeRec>(), // ranges
    size_of::<RefRec>(), // refs
    size_of::<DataRec>(), // datas
    size_of::<u8>(), // data_bytes
    size_of::<DataRelocRec>(), // data_relocs
    size_of::<DataPositionRec>(), // data_positions
    size_of::<IntrinsicRec>(), // intrinsics
    size_of::<SlotRec>(), // slots
    size_of::<AsmRec>(), // asms
    size_of::<AsmPieceRec>(), // asm_pieces
    size_of::<AsmOperandRec>(), // asm_operands
    size_of::<u8>(), // names
    size_of::<u8>(), // asm_text
    size_of::<SpanRef>(), // spans
    size_of::<u32>(), // span_scopes
    size_of::<u32>(), // span_inlined
    size_of::<VarRec>(), // variables
    size_of::<u32>(), // scope_parents
    size_of::<InlinedRec>(), // inlined
    size_of::<u8>(), // features
];

fn encode_columns<O: Output>(view: &View<'_>, out: &mut O) -> Result<[u32; COLUMNS]> {
    fn column<T, O: Output>(
        out: &mut O,
        values: &[T],
        encode: impl FnOnce(&mut O, &[T]) -> Result<()>,
    ) -> Result<u32> {
        let start = out.position();
        encode(out, values)?;
        let len = out.position() - start;
        let _padding = out.zeros((4 - len % 4) % 4)?;
        wire_count(len)
    }

    Ok([
        column(out, view.ops, put_ops)?,
        column(out, view.flags, put_flags)?,
        column(out, view.tys, put_types)?,
        column(out, view.data, |out, rows| put_groups(out, rows.iter().copied().map(data_transform::<true>(view.ops))))?,
        column(out, view.extra, |out, rows| put_groups(out, rows.iter().copied().map(extra_transform(view.ops, view.data))))?,
        column(out, view.attrs, put_optional)?,
        column(out, view.locs, put_optional)?,
        column(out, view.block_starts, put_rows)?,
        column(out, view.block_kinds, |out, rows| out.write_bytes(rows))?,
        column(out, view.compounds, put_rows)?,
        column(out, view.compound_tys, |out, rows| put_groups(out, rows.iter().copied().map(u32::from)))?,
        column(out, view.sigs, put_rows)?,
        column(out, view.sig_params, put_rows)?,
        column(out, view.param_facts, put_rows)?,
        column(out, view.mem_attrs, put_rows)?,
        column(out, view.ranges, put_rows)?,
        column(out, view.refs, put_rows)?,
        column(out, view.datas, put_rows)?,
        column(out, view.data_bytes, |out, rows| out.write_bytes(rows))?,
        column(out, view.data_relocs, put_rows)?,
        column(out, view.data_positions, put_rows)?,
        column(out, view.intrinsics, put_rows)?,
        column(out, view.slots, put_rows)?,
        column(out, view.asms, put_rows)?,
        column(out, view.asm_pieces, put_rows)?,
        column(out, view.asm_operands, put_rows)?,
        column(out, view.names, |out, rows| out.write_bytes(rows))?,
        column(out, view.asm_text, |out, rows| out.write_bytes(rows))?,
        column(out, view.spans, put_rows)?,
        column(out, view.span_scopes, put_rows)?,
        column(out, view.span_inlined, put_rows)?,
        column(out, view.variables, put_rows)?,
        column(out, view.scope_parents, put_rows)?,
        column(out, view.inlined, put_rows)?,
        column(out, view.features, |out, rows| out.write_bytes(rows))?,
    ])
}

/// Packs a function into one allocation. The caller must free it with the same capability.
pub fn pack_lir(view: &View<'_>, arena: Alloc<'_>) -> Result<cap::Vec<u8>> {
    let mut total = 0;
    let lengths = view.lengths();
    for ((_, count), width) in lengths.into_iter().zip(WIDTHS) {
        charge(&mut total, count, width)?;
    }
    validate(*view)?;
    const _: () = assert!(HEADER + 3 * LIMIT + 528 * COLUMNS + DIGEST <= crate::index(u32::MAX));
    let mut size = 0usize;
    let measured = encode_columns(view, &mut size)?;
    let capacity = HEADER + size + DIGEST;
    let bytes = (with alloc = arena { cap::Vec::<u8>::try_with_capacity(capacity) })
        .map_err(Error::Allocation)?;
    let mut bytes = LinearGuard::new(bytes, move |v: cap::Vec<u8>| {
        with alloc = arena { v.free() }
    });
    (with alloc = arena { bytes.try_resize(capacity, 0) }).map_err(Error::Allocation)?;
    let content = bytes.as_mut_slice().get_mut(..HEADER + size).ok_or(Error::CorruptStream)?;
    let mut out = Payload { bytes: content, cursor: 0 };
    out.write_bytes(MAGIC)?;
    out.write_bytes(&[VERSION, 0])?;
    out.write_bytes(&persist::SCHEMA.0.0)?;
    out.write_bytes(&view.head.ptr_bits.to_le_bytes())?;
    out.write_bytes(&view.head.sig.to_le_bytes())?;
    out.write_bytes(&view.head.attrs.to_le_bytes())?;
    out.write_bytes(&wire_count(COLUMNS)?.to_le_bytes())?;
    for ((_, count), len) in lengths.into_iter().zip(measured) {
        out.write_bytes(&wire_count(count)?.to_le_bytes())?;
        out.write_bytes(&len.to_le_bytes())?;
    }
    if out.position() != HEADER || encode_columns(view, &mut out)? != measured || out.position() != HEADER + size {
        return Err(Error::CorruptStream);
    }
    let hash = blaze_blake3::hash(content);
    let digest = bytes.as_mut_slice().get_mut(HEADER + size..capacity).ok_or(Error::CorruptStream)?;
    digest.copy_from_slice(hash.get(..DIGEST).ok_or(Error::CorruptStream)?);
    Ok(LinearGuard::dismiss(bytes))
}

struct Directory<'a> {
    ops: Column<'a>,
    flags: Column<'a>,
    tys: Column<'a>,
    data: Column<'a>,
    extra: Column<'a>,
    attrs: Column<'a>,
    locs: Column<'a>,
    block_starts: Column<'a>,
    block_kinds: Column<'a>,
    compounds: Column<'a>,
    compound_tys: Column<'a>,
    sigs: Column<'a>,
    sig_params: Column<'a>,
    param_facts: Column<'a>,
    mem_attrs: Column<'a>,
    ranges: Column<'a>,
    refs: Column<'a>,
    datas: Column<'a>,
    data_bytes: Column<'a>,
    data_relocs: Column<'a>,
    data_positions: Column<'a>,
    intrinsics: Column<'a>,
    slots: Column<'a>,
    asms: Column<'a>,
    asm_pieces: Column<'a>,
    asm_operands: Column<'a>,
    names: Column<'a>,
    asm_text: Column<'a>,
    spans: Column<'a>,
    span_scopes: Column<'a>,
    span_inlined: Column<'a>,
    variables: Column<'a>,
    scope_parents: Column<'a>,
    inlined: Column<'a>,
    features: Column<'a>,
}

impl Column<'_> {
    fn check_rows<T: Record>(self) -> Result<()> {
        let stride = size_of::<T>();
        if stride == 0 || stride % 4 != 0 || stride > 64 {
            return Err(Error::CorruptStream);
        }
        self.check_groups(self.n * stride / 4)
    }

    fn decode<T, A: Allocator>(
        self,
        dst: &mut Vec<T, A>,
        get: impl FnOnce(Column<'_>, &mut Vec<T, A>) -> Result<()>,
    ) -> Result<()> {
        dst.try_reserve_exact(self.n).map_err(Error::Reserve)?;
        get(self, dst)
    }
}

fn get_bytes<A: Allocator>(column: Column<'_>, dst: &mut Vec<u8, A>) -> Result<()> {
    dst.extend_from_slice(column.bytes);
    Ok(())
}

fn get_compound_tys<A: Allocator>(column: Column<'_>, dst: &mut Vec<u16, A>) -> Result<()> {
    column.groups(column.n, |v| {
        let Ok(ty) = u16::try_from(v) else { return Err(Error::InvalidType) };
        dst.push(ty);
        Ok(())
    })
}

/// Checks all descriptors, the decoded size budget and the digest
/// before reserving each nonempty Func column once in `alloc`.
pub fn unpack_lir_in<A: Allocator + Copy>(buffer: &[u8], alloc: A) -> Result<Func<A>> {
    if buffer.get(..6).ok_or(Error::Truncated)? != MAGIC { return Err(Error::BadMagic); }
    if buffer.len() < HEADER { return Err(Error::Truncated); }
    let mut payload = buffer;
    let mut header = take(&mut payload, HEADER)?;
    let _magic = take(&mut header, MAGIC.len())?;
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
    let mut widths = WIDTHS.into_iter();
    let mut next = || {
        let width = widths.next().ok_or(Error::SchemaMismatch)?;
        next_column(&mut dir, &mut payload, &mut total, width)
    };
    let d = Directory {
        ops: next()?,
        flags: next()?,
        tys: next()?,
        data: next()?,
        extra: next()?,
        attrs: next()?,
        locs: next()?,
        block_starts: next()?,
        block_kinds: next()?,
        compounds: next()?,
        compound_tys: next()?,
        sigs: next()?,
        sig_params: next()?,
        param_facts: next()?,
        mem_attrs: next()?,
        ranges: next()?,
        refs: next()?,
        datas: next()?,
        data_bytes: next()?,
        data_relocs: next()?,
        data_positions: next()?,
        intrinsics: next()?,
        slots: next()?,
        asms: next()?,
        asm_pieces: next()?,
        asm_operands: next()?,
        names: next()?,
        asm_text: next()?,
        spans: next()?,
        span_scopes: next()?,
        span_inlined: next()?,
        variables: next()?,
        scope_parents: next()?,
        inlined: next()?,
        features: next()?,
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
    if crate::arith::ceil_div_usize(n, 85) > d.ops.bytes.len() || d.ops.bytes.len() > n
        || d.flags.bytes.len() > 2 * n || d.tys.bytes.len() < 4 || d.tys.bytes.len() > 514 + 2 * n
    {
        return Err(Error::CorruptStream);
    }
    for optional in [d.attrs, d.locs] {
        if !optional.bytes.is_empty() {
            optional.check_groups(n)?;
        }
    }
    d.data.check_rows::<u32>()?;
    d.extra.check_rows::<u32>()?;
    d.block_starts.check_rows::<u32>()?;
    d.block_kinds.exact(d.block_kinds.n)?;
    d.compounds.check_rows::<CompoundRec>()?;
    d.compound_tys.check_groups(d.compound_tys.n)?;
    d.sigs.check_rows::<SigRec>()?;
    d.sig_params.check_rows::<ParamRec>()?;
    d.param_facts.check_rows::<ParamFactsRec>()?;
    d.mem_attrs.check_rows::<MemAttrsRec>()?;
    d.ranges.check_rows::<RangeRec>()?;
    d.refs.check_rows::<RefRec>()?;
    d.datas.check_rows::<DataRec>()?;
    d.data_bytes.exact(d.data_bytes.n)?;
    d.data_relocs.check_rows::<DataRelocRec>()?;
    d.data_positions.check_rows::<DataPositionRec>()?;
    d.intrinsics.check_rows::<IntrinsicRec>()?;
    d.slots.check_rows::<SlotRec>()?;
    d.asms.check_rows::<AsmRec>()?;
    d.asm_pieces.check_rows::<AsmPieceRec>()?;
    d.asm_operands.check_rows::<AsmOperandRec>()?;
    d.names.exact(d.names.n)?;
    d.asm_text.exact(d.asm_text.n)?;
    d.spans.check_rows::<SpanRef>()?;
    d.span_scopes.check_rows::<u32>()?;
    d.span_inlined.check_rows::<u32>()?;
    d.variables.check_rows::<VarRec>()?;
    d.scope_parents.check_rows::<u32>()?;
    d.inlined.check_rows::<InlinedRec>()?;
    d.features.exact(d.features.n)?;
    let content = buffer.get(..buffer.len() - DIGEST).ok_or(Error::Truncated)?;
    if blaze_blake3::hash(content).get(..DIGEST) != Some(payload) {
        return Err(Error::CorruptStream);
    }
    let mut f = Func::new_in(head, alloc);
    d.ops.decode(&mut f.ops, get_ops)?;
    d.flags.decode(&mut f.flags, get_flags)?;
    d.tys.decode(&mut f.tys, |col, dst| get_types(col, dst, d.compounds.n))?;
    d.data.decode(&mut f.data, |col, dst| get_words(col, dst, data_transform::<false>(&f.ops)))?;
    d.extra.decode(&mut f.extra, |col, dst| get_words(col, dst, extra_transform(&f.ops, &f.data)))?;
    d.attrs.decode(&mut f.attrs, get_optional)?;
    d.locs.decode(&mut f.locs, get_optional)?;
    d.block_starts.decode(&mut f.block_starts, get_optional)?;
    d.block_kinds.decode(&mut f.block_kinds, get_bytes)?;
    d.compounds.decode(&mut f.compounds, get_rows)?;
    d.compound_tys.decode(&mut f.compound_tys, get_compound_tys)?;
    d.sigs.decode(&mut f.sigs, get_rows)?;
    d.sig_params.decode(&mut f.sig_params, get_rows)?;
    d.param_facts.decode(&mut f.param_facts, get_rows)?;
    d.mem_attrs.decode(&mut f.mem_attrs, get_rows)?;
    d.ranges.decode(&mut f.ranges, get_rows)?;
    d.refs.decode(&mut f.refs, get_rows)?;
    d.datas.decode(&mut f.datas, get_rows)?;
    d.data_bytes.decode(&mut f.data_bytes, get_bytes)?;
    d.data_relocs.decode(&mut f.data_relocs, get_rows)?;
    d.data_positions.decode(&mut f.data_positions, get_rows)?;
    d.intrinsics.decode(&mut f.intrinsics, get_rows)?;
    d.slots.decode(&mut f.slots, get_rows)?;
    d.asms.decode(&mut f.asms, get_rows)?;
    d.asm_pieces.decode(&mut f.asm_pieces, get_rows)?;
    d.asm_operands.decode(&mut f.asm_operands, get_rows)?;
    d.names.decode(&mut f.names, get_bytes)?;
    d.asm_text.decode(&mut f.asm_text, get_bytes)?;
    d.spans.decode(&mut f.spans, get_rows)?;
    d.span_scopes.decode(&mut f.span_scopes, get_optional)?;
    d.span_inlined.decode(&mut f.span_inlined, get_optional)?;
    d.variables.decode(&mut f.variables, get_rows)?;
    d.scope_parents.decode(&mut f.scope_parents, get_optional)?;
    d.inlined.decode(&mut f.inlined, get_rows)?;
    d.features.decode(&mut f.features, get_bytes)?;
    validate(f.view())?;
    Ok(f)
}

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
type PackedSample = LinearGuard<cap::Vec<u8>, fn(cap::Vec<u8>)>;

#[cfg(test)]
fn pack_sample(view: &View<'_>) -> Result<PackedSample> {
    fn release(bytes: cap::Vec<u8>) {
        with alloc = blaze_own::testing::heap().alloc() { bytes.free() }
    }
    let bytes = pack_lir(view, blaze_own::testing::heap().alloc())?;
    Ok(LinearGuard::new(bytes, release))
}

#[cfg(test)]
mod round_trips {
    use super::{pack_sample, unpack_lir_in};
    use crate::tests::{must_ok, must_some};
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
        let func = must_ok(b.finish_checked());
        let view = func.view();
        let packed = must_ok(pack_sample(&view));
        let decoded = must_ok(unpack_lir_in(&packed, TestHeap));
        assert_eq!(decoded.view(), view);
        must_ok(verify_in(decoded.view(), TestHeap));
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
        let ty = must_some(Ty::vector(Scalar::I32, 4));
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
                let salt = b.iconst(Ty::I32, 0x9e37_79b9 + must_ok(u128::try_from(block)));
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
    use super::{
        Column, DIGEST, Error, HEADER, LIMIT, PAIR, PAIRS, PAIR_TOKEN, PREFIX, PackedSample, RUN,
        charge, get_flags, get_ops, get_types, get_words, pack_lir, pack_sample, put_flags,
        put_groups, put_ops, put_types, token_index, unpack_lir_in, unzig, word, zig,
    };
    use alloc::vec::Vec;
    use blaze_own::{LinearGuard, cap, testing::TestHeap};
    use crate::tests::{must_err, must_ok, must_some};
    use crate::{BlockKind, Builder, Flags, Func, Head, Op, Ty, builder::Variadic, func::Conv};

    fn sample() -> PackedSample {
        let mut b = Builder::<TestHeap>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.iconst(Ty::I32, 0x1234_5678);
        b.binary(Op::Add, Flags::NUW, x, x);
        b.ret(&[]);
        must_ok(pack_sample(&must_ok(b.finish_checked()).view()))
    }

    fn reject(bytes: &[u8]) -> Error {
        must_err(unpack_lir_in(bytes, TestHeap))
    }

    fn start(bytes: &[u8], column: usize) -> usize {
        let mut offset = HEADER;
        for i in 0..column {
            offset += crate::index(word(&bytes[PREFIX + 8 * i + 4..])).next_multiple_of(4);
        }
        offset
    }

    // Recompute the digest to exercise individual checks on untrusted data.
    fn tamper(column: usize, index: usize, value: u8) -> Error {
        tamper_record(&mut sample(), column, index, value)
    }

    fn tamper_record(bytes: &mut [u8], column: usize, index: usize, value: u8) -> Error {
        let at = start(bytes, column) + index;
        bytes[at] = value;
        let end = bytes.len() - DIGEST;
        let hash = blaze_blake3::hash(&bytes[..end]);
        bytes[end..].copy_from_slice(&hash[..DIGEST]);
        reject(bytes)
    }

    #[test]
    fn unbuilt_function_is_not_a_verified_empty_body() {
        let f = Func::new_in(Head { ptr_bits: 64, sig: 0, attrs: 0 }, TestHeap);
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
    }

    #[test]
    fn one_allocation_per_nonempty_column_and_none_on_bad_counts() {
        use blaze_own::testing::FailAt;
        let mut bytes = sample();
        let counter = FailAt::never(TestHeap);
        let decoded = must_ok(unpack_lir_in(&bytes, &counter));
        let columns = decoded.view().lengths().iter().filter(|(_, n)| *n > 0).count();
        assert_eq!(counter.seen(), columns);
        let encoder = FailAt::never(TestHeap);
        let provider = blaze_own::Erased::new(&encoder);
        let arena = provider.handle();
        let encoded = LinearGuard::new(must_ok(pack_lir(&decoded.view(), arena)), |v: cap::Vec<u8>| {
            with alloc = arena { v.free() }
        });
        assert_eq!(encoded.as_slice(), bytes.as_slice());
        assert_eq!(encoder.seen(), 1);
        encoder.fail_at(1);
        let refused = pack_lir(&decoded.view(), arena).map(|v| LinearGuard::new(v, |v: cap::Vec<u8>| {
            with alloc = arena { v.free() }
        }));
        assert!(matches!(refused, Err(Error::Allocation(_))));
        for i in 0..columns {
            let fail = FailAt::at(TestHeap, i);
            assert!(matches!(unpack_lir_in(&bytes, &fail), Err(Error::Reserve(_))));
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
        with alloc = blaze_own::testing::heap().alloc() { bytes.push(0) };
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
        assert!(matches!(tamper(2, 2, must_ok(u8::try_from(Ty::I8.0))), Error::InvalidData(_)));
        assert_eq!(tamper(2, 4, must_ok(u8::try_from(Ty::I32.0))), Error::InvalidType);
        assert_eq!(tamper(2, 6, 0x20), Error::BadPaletteIndex);
        // Three indices leave the last high nibble unused, even for an in-range index.
        assert_eq!(tamper(2, 7, 0x11), Error::BadPaletteIndex);
        assert_eq!(tamper(3, 0, 255), Error::CorruptStream);
        assert!(matches!(tamper(8, 0, 255), Error::InvalidData(_)));
    }

    #[test]
    fn packed_blocks_reject_bad_boundaries_entry_edges_and_void_uses() {
        let mut b = Builder::<TestHeap>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.iconst(Ty::I32, 0);
        b.jump((exit, &[]));
        b.begin(exit);
        b.iconst(Ty::I32, 0);
        b.binary(Op::Add, Flags::NONE, x, x);
        b.trap(0);
        let mut f = must_ok(b.finish_checked());
        let packed = must_ok(pack_sample(&f.view()));
        assert_eq!(must_ok(unpack_lir_in(&packed, TestHeap)).view(), f.view());

        // The first pair token is Iconst + Add. Substitute Param + Add
        // without adding a corresponding argument to the incoming jump.
        let param_add = PAIR_TOKEN[token_index(Op::Param.to_byte())][token_index(Op::Add.to_byte())];
        // Block starts and extra each have one tag and one-byte lanes.
        // The former use zigzag deltas, the latter owner index minus value.
        for (column, offset, encoded, rule) in [
            (0, 2, param_add, "arguments that are not their block's parameters"),
            (7, 2, 2, "a block whose last instruction is not a terminator"),
            (7, 2, 6, "a terminator before its block's end"),
            (4, 1, 1, "an edge to the entry block, which has no predecessors"),
            (4, 3, 2, "a use of an instruction that makes no value"),
        ] {
            let mut bytes = must_ok(pack_sample(&f.view()));
            let error = tamper_record(&mut bytes, column, offset, encoded);
            assert!(matches!(error, Error::InvalidData(e) if e.rule == rule));
        }
        f.extra[2] = 1;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(e))
            if e.rule == "a use of an instruction that makes no value"));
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
        let vector = b.vconst(must_some(Ty::vector(crate::Scalar::I1, 4)), &[15]);
        let full_ty = must_some(Ty::vector(crate::Scalar::I8, 4));
        let full = b.vconst(full_ty, &[u32::MAX]);
        let wide = b.iconst(Ty::I64, 1u128 << 32);
        let quad = b.fconst(Ty::F128, u128::MAX);
        let null = b.null();
        b.switch(x, (exit, &[]), &[(u128::MAX, (exit, &[]))]);
        b.begin(exit);
        b.ret(&[]);
        let mut f = must_ok(b.finish_checked());
        let bytes = must_ok(pack_sample(&f.view()));
        assert_eq!(must_ok(unpack_lir_in(&bytes, TestHeap)).view(), f.view());

        f.data[half.index()] |= 1 << 16;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
        f.data[half.index()] = 0xffff;
        let at = crate::index(f.data[vector.index()]);
        f.extra[at] |= 16;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
        f.extra[at] = 15;
        f.tys[full.index()] = full_ty.with_elem(crate::Scalar::Sampler).0;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
        f.tys[full.index()] = full_ty.0;
        let at = crate::index(f.data[wide.index()]) + 1;
        f.extra[at] = 0;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
        f.extra[at] = 1;
        f.tys[quad.index()] = Ty::I128.0;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
        f.tys[quad.index()] = Ty::F128.0;
        f.tys[null.index()] = Ty::I64.0;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
        f.tys[null.index()] = Ty::PTR.0;
        // Scrutinee, default block, zero arguments, case count, first case.
        let at = crate::index(f.data[f.view().terminator(entry)]) + 4;
        assert_eq!(f.extra[at], 255);
        f.extra[at] |= 256;
        assert!(matches!(pack_sample(&f.view()), Err(Error::InvalidData(_))));
    }

    #[test]
    fn every_tag_and_partial_group() {
        let boundaries = [0, 1, 255, 256, 65535, 65536, 0xff_ffff, 0x100_0000, u32::MAX];
        for n in 0..=boundaries.len() {
            let mut packed = Vec::<u8, TestHeap>::new_in(TestHeap);
            must_ok(put_groups(&mut packed, boundaries[..n].iter().copied()));
            let col = Column { n, bytes: &packed };
            must_ok(col.check_groups(n));
            let mut values = Vec::with_capacity_in(n, TestHeap);
            must_ok(get_words(col, &mut values, |x| x));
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
                let mut packed = Vec::<u8, TestHeap>::new_in(TestHeap);
                must_ok(put_groups(&mut packed, words[..n].iter().copied()));
                if n == 4 {
                    assert_eq!(usize::from(packed[0]), tag);
                }
                let col = Column { n, bytes: &packed };
                must_ok(col.check_groups(n));
                let mut values = Vec::with_capacity_in(n, TestHeap);
                must_ok(get_words(col, &mut values, |x| x));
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
        let mut bytes = Vec::<u8, TestHeap>::new_in(TestHeap);
        must_ok(put_ops(&mut bytes, &ops));
        let mut dst = Vec::with_capacity_in(ops.len(), TestHeap);
        must_ok(get_ops(Column { n: ops.len(), bytes: &bytes }, &mut dst));
        assert_eq!(ops, dst);
        for (i, &(a, b)) in PAIRS.iter().enumerate() {
            let pair = [a.to_byte(), b.to_byte()];
            bytes.clear();
            must_ok(put_ops(&mut bytes, &pair));
            assert_eq!(&bytes[..], &[PAIR + must_ok(u8::try_from(i))]);
            dst.clear();
            must_ok(get_ops(Column { n: 2, bytes: &bytes }, &mut dst));
            assert_eq!(dst.as_slice(), &pair);
        }
        for n in [0, 1, 2, 3, 4, 255, 1000] {
            ops.clear();
            ops.resize(n, Op::Add.to_byte());
            bytes.clear();
            must_ok(put_ops(&mut bytes, &ops));
            dst.clear();
            must_ok(get_ops(Column { n, bytes: &bytes }, &mut dst));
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
        let mut bytes = Vec::<u8, TestHeap>::new_in(TestHeap);
        must_ok(put_flags(&mut bytes, &flags));
        assert!(bytes.is_empty());
        flags[0] = Flags::NUW.0;
        flags[n - 1] = Flags::VOLATILE.0;
        must_ok(put_flags(&mut bytes, &flags));
        let mut dst = Vec::with_capacity_in(n, TestHeap);
        must_ok(get_flags(Column { n, bytes: &bytes }, &mut dst));
        assert_eq!(flags, dst);
        dst.clear();
        assert_eq!(get_flags(Column { n, bytes: &[0] }, &mut dst), Err(Error::Truncated));
        assert_eq!(get_flags(Column { n, bytes: &[0, 0] }, &mut dst), Err(Error::CorruptStream));
    }

    #[test]
    fn palette_preserves_first_use_across_sparse_words_and_rejects_duplicates() {
        let types = [0xffff, 0x8000, 0xffc0, 0xffff, 0x8000];
        let mut bytes = Vec::<u8, TestHeap>::new_in(TestHeap);
        must_ok(put_types(&mut bytes, &types));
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
            types.push(must_some(Ty::compound(i * 64)).0);
        }
        for n in [256, 257] {
            let mut bytes = Vec::<u8, TestHeap>::new_in(TestHeap);
            must_ok(put_types(&mut bytes, &types[..n]));
            assert_eq!(&bytes[..2], if n == 256 { &[0, 1] } else { &[0, 0] });
            let mut decoded = Vec::new_in(TestHeap);
            must_ok(get_types(Column { n, bytes: &bytes }, &mut decoded, 32768));
            assert_eq!(&decoded[..], &types[..n]);
        }
    }

    #[test]
    fn type_modes_and_odd_nibbles() {
        for n in [0, 1, 2, 3, 16, 17, 256, 257] {
            let mut types = Vec::new_in(TestHeap);
            for i in 0..n {
                types.push(must_some(Ty::compound(must_ok(u32::try_from(i)))).0);
            }
            if n > 0 {
                types.push(types[0]);
            }
            let mut bytes = Vec::<u8, TestHeap>::new_in(TestHeap);
            must_ok(put_types(&mut bytes, &types));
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
            must_ok(get_types(Column { n: count, bytes: &bytes }, &mut decoded, n));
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
