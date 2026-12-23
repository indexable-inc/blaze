//! DWARF 4 line tables for linked, little-endian executables.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use blaze_code::record::Symbol;
use blaze_leb128::{encode_i64, encode_u64, read_i64, read_u64, LebError};
use blaze_own::{Alloc, Bump, DropWith, LinearGuard, cap::Vec, replace_linear};
use core::{fmt, marker::PhantomData, num::{NonZeroU8, NonZeroU64}};

const LINE_BASE: i64 = -5;
const LINE_RANGE: u8 = 14;
const OPCODE_BASE: u8 = 13;
const STANDARD_LENGTHS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DebugLineRow {
    /// Function-relative offset in `DebugFunctionLines`, virtual address in `DebugLineSequence`.
    pub address_offset: u64,
    /// One-based index into the file table.
    pub file_idx: u32,
    pub line: u32,
    pub column: u32,
    pub is_stmt: bool,
    pub prologue_end: bool,
    pub epilogue_begin: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DebugLineFile<'r> {
    pub name: &'r str,
    /// One-based index into the directory table, or zero for the compilation directory.
    pub dir_index: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct DebugFunctionLines<'r> {
    pub symbol: Symbol,
    pub rows: &'r [DebugLineRow],
}

#[derive(Clone, Copy, Debug)]
pub struct DebugLineInfo<'r> {
    pub directories: &'r [&'r str],
    pub files: &'r [DebugLineFile<'r>],
    pub functions: &'r [DebugFunctionLines<'r>],
}

/// One linked address range. Addresses in its rows are already absolute.
#[derive(Clone, Copy, Debug)]
pub struct DebugLineSequence<'r> {
    pub start: u64,
    pub end: u64,
    pub rows: &'r [DebugLineRow],
}

#[derive(Clone, Copy, Debug)]
pub struct DebugLineProgram<'r> {
    pub directories: &'r [&'r str],
    pub files: &'r [DebugLineFile<'r>],
    pub sequences: &'r [DebugLineSequence<'r>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DwarfError {
    Allocation(blaze_own::AllocFailure),
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    PathEncoding(core::str::Utf8Error),
    Invalid(&'static str),
    MissingFunction { symbol: Symbol, insertion: usize },
    DuplicateFunction(Symbol),
    Leb(LebError),
}

impl fmt::Display for DwarfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allocation(cause) => write!(f, "DWARF line table allocation: {cause}"),
            Self::Integer { what, cause } => write!(f, "{what}: {cause}"),
            Self::PathEncoding(cause) => write!(f, "DWARF path is not UTF-8: {cause}"),
            Self::Invalid(why) => f.write_str(why),
            Self::MissingFunction { symbol, insertion } => {
                write!(f, "debug lines name an unplaced function {symbol:?} at symbol insertion index {insertion}")
            }
            Self::DuplicateFunction(symbol) => write!(f, "duplicate debug lines for function {symbol:?}"),
            Self::Leb(e) => fmt::Display::fmt(e, f),
        }
    }
}

impl core::error::Error for DwarfError {}

impl From<LebError> for DwarfError {
    fn from(error: LebError) -> Self {
        Self::Leb(error)
    }
}

fn refused<T: Copy>(error: blaze_own::Refused<T>) -> DwarfError {
    DwarfError::Allocation(error.why)
}

fn append_leb(
    out: &mut Vec<u8>,
    encoded: ([u8; blaze_leb128::MAX_LEN], usize),
) -> Result<(), DwarfError> using alloc: Alloc<'_> {
    let (bytes, len) = encoded;
    let used = bytes.get(..len).ok_or(DwarfError::Invalid("invalid LEB128 encoding length"))?;
    out.try_extend_from_slice(used).map_err(DwarfError::Allocation)
}

// DWARF32 reserves initial lengths 0xfffffff0 through 0xffffffff. Include
// the prologue in the same budget, even though it also has its own length.
fn unit_length(total: usize) -> Result<u32, DwarfError> {
    let payload = total.checked_sub(4).ok_or(DwarfError::Invalid("truncated DWARF unit"))?;
    let len = u32::try_from(payload)
        .map_err(|cause| DwarfError::Integer { what: "DWARF line unit too large", cause })?;
    if len >= 0xffff_fff0 {
        return Err(DwarfError::Invalid("DWARF line unit too large"));
    }
    Ok(len)
}

fn name(out: &mut Vec<u8>, text: &str) -> Result<(), DwarfError> using alloc: Alloc<'_> {
    // Reject an unrepresentable path before scanning or copying its bytes.
    let end = out.len().checked_add(text.len()).and_then(|n| n.checked_add(1))
        .ok_or(DwarfError::Invalid("DWARF path length overflow"))?;
    let _unit_len = unit_length(end)?;
    if text.is_empty() || text.as_bytes().contains(&0) {
        return Err(DwarfError::Invalid("invalid DWARF path component"));
    }
    out.try_extend_from_slice(text.as_bytes()).map_err(DwarfError::Allocation)?;
    out.try_push(0).map_err(refused)?;
    Ok(())
}

struct Encoder<'a> {
    bytes: &'a mut Vec<u8>,
    min_inst_len: NonZeroU64,
    file_count: usize,
}

impl<'a> Encoder<'a> {
    fn new(
        directories: &[&str],
        files: &[DebugLineFile<'_>],
        min_inst_len: u8,
        bytes: &'a mut Vec<u8>,
    ) -> Result<Self, DwarfError> using alloc: Alloc<'_> {
        let stride = NonZeroU64::new(u64::from(min_inst_len))
            .ok_or(DwarfError::Invalid("zero DWARF minimum instruction length"))?;
        bytes.try_extend_from_slice(&[0, 0, 0, 0, 4, 0, 0, 0, 0, 0]).map_err(DwarfError::Allocation)?;
        let [line_base, ..] = LINE_BASE.to_le_bytes();
        bytes.try_extend_from_slice(&[min_inst_len, 1, 1, line_base, LINE_RANGE, OPCODE_BASE]).map_err(DwarfError::Allocation)?;
        bytes.try_extend_from_slice(&STANDARD_LENGTHS).map_err(DwarfError::Allocation)?;
        for dir in directories {
            name(bytes, dir)?;
        }
        bytes.try_push(0).map_err(refused)?;
        for file in files {
            let dir = usize::try_from(file.dir_index)
                .map_err(|cause| DwarfError::Integer { what: "DWARF directory index overflow", cause })?;
            if dir > directories.len() {
                return Err(DwarfError::Invalid("DWARF directory index out of bounds"));
            }
            name(bytes, file.name)?;
            append_leb(bytes, encode_u64(u64::from(file.dir_index)))?;
            bytes.try_extend_from_slice(&[0, 0]).map_err(DwarfError::Allocation)?; // Modification time and file size.
        }
        bytes.try_push(0).map_err(refused)?;
        let header_len = unit_length(bytes.len())?.checked_sub(6)
            .ok_or(DwarfError::Invalid("truncated DWARF header"))?;
        bytes.get_mut(6..10).ok_or(DwarfError::Invalid("truncated DWARF header"))?
            .copy_from_slice(&header_len.to_le_bytes());
        Ok(Self { bytes, min_inst_len: stride, file_count: files.len() })
    }

    fn sequence(
        &mut self,
        start: u64,
        end: u64,
        row_base: u64,
        rows: &[DebugLineRow],
        order: &mut Vec<usize>,
    ) -> Result<(), DwarfError> using alloc: Alloc<'_> {
        if rows.is_empty() {
            return Ok(());
        }
        // Each row needs at least one opcode. Check before allocating the
        // permutation for an unsorted sequence.
        let _minimum_len = unit_length(self.bytes.len().checked_add(rows.len())
            .ok_or(DwarfError::Invalid("DWARF row count overflow"))?)?;
        order.clear();
        let sorted = rows.iter().zip(rows.iter().skip(1)).all(|(a, b)| a.address_offset <= b.address_offset);
        if !sorted {
            order.try_extend_from_iter(0..rows.len()).map_err(DwarfError::Allocation)?;
            // Preserve input order for rows at the same address.
            order.sort_unstable_by_key(|&i| (rows.get(i).map(|row| row.address_offset), i));
        }
        self.bytes.try_extend_from_slice(&[0, 9, 2]).map_err(DwarfError::Allocation)?;
        self.bytes.try_extend_from_slice(&start.to_le_bytes()).map_err(DwarfError::Allocation)?;
        let mut previous = DebugLineRow {
            address_offset: start,
            file_idx: 1,
            line: 1,
            column: 0,
            is_stmt: true,
            prologue_end: false,
            epilogue_begin: false,
        };
        for (i, &original) in rows.iter().enumerate() {
            let mut row = if sorted {
                original
            } else {
                *order.get(i).and_then(|&at| rows.get(at)).ok_or(DwarfError::Invalid("invalid DWARF row order"))?
            };
            row.address_offset = row_base.checked_add(row.address_offset)
                .ok_or(DwarfError::Invalid("DWARF row address overflow"))?;
            if row.address_offset < start || row.address_offset >= end {
                return Err(DwarfError::Invalid("DWARF row outside its function"));
            }
            let file = usize::try_from(row.file_idx)
                .map_err(|cause| DwarfError::Integer { what: "DWARF file index overflow", cause })?;
            if file == 0 || file > self.file_count {
                return Err(DwarfError::Invalid("DWARF file index out of bounds"));
            }
            self.row(previous, row)?;
            let _unit_len = unit_length(self.bytes.len())?;
            previous = row;
        }
        self.advance_pc(end.checked_sub(previous.address_offset)
            .ok_or(DwarfError::Invalid("DWARF sequence end before last row"))?)?;
        self.bytes.try_extend_from_slice(&[0, 1, 1]).map_err(DwarfError::Allocation)?;
        Ok(())
    }

    fn row(&mut self, previous: DebugLineRow, row: DebugLineRow) -> Result<(), DwarfError> using alloc: Alloc<'_> {
        let out = &mut *self.bytes;
        if row.file_idx != previous.file_idx {
            out.try_push(4).map_err(refused)?;
            append_leb(out, encode_u64(u64::from(row.file_idx)))?;
        }
        if row.column != previous.column {
            out.try_push(5).map_err(refused)?;
            append_leb(out, encode_u64(u64::from(row.column)))?;
        }
        if row.is_stmt != previous.is_stmt {
            out.try_push(6).map_err(refused)?;
        }
        if row.prologue_end {
            out.try_push(10).map_err(refused)?;
        }
        if row.epilogue_begin {
            out.try_push(11).map_err(refused)?;
        }
        let pc_delta = row.address_offset.checked_sub(previous.address_offset)
            .ok_or(DwarfError::Invalid("DWARF row address decreased"))?;
        let line_delta = i64::from(row.line).strict_sub(i64::from(previous.line));
        let min_inst_len = self.min_inst_len;
        let line_range = u64::from(LINE_RANGE);
        if (LINE_BASE..LINE_BASE.strict_add(i64::from(LINE_RANGE))).contains(&line_delta)
            && pc_delta % min_inst_len == 0
        {
            let opcode = u64::from(OPCODE_BASE).strict_add(line_delta.abs_diff(LINE_BASE));
            let operations = pc_delta / min_inst_len;
            // Encode a single special opcode only when the whole advance fits one byte.
            if let Some(byte) = operations.checked_mul(line_range)
                .and_then(|delta| opcode.checked_add(delta))
                .and_then(|value| u8::try_from(value).ok())
            {
                out.try_push(byte).map_err(refused)?;
                return Ok(());
            }
        }
        if line_delta != 0 {
            out.try_push(3).map_err(refused)?;
            append_leb(out, encode_i64(line_delta))?;
        }
        self.advance_pc(pc_delta)?;
        self.bytes.try_push(1).map_err(refused)?;
        Ok(())
    }

    fn advance_pc(&mut self, delta: u64) -> Result<(), DwarfError> using alloc: Alloc<'_> {
        let out = &mut *self.bytes;
        let min_inst_len = self.min_inst_len;
        let operations = delta / min_inst_len;
        let remainder = delta % min_inst_len;
        let const_operations = u64::from((u8::MAX - OPCODE_BASE) / LINE_RANGE);
        if operations == const_operations {
            out.try_push(8).map_err(refused)?;
        } else if operations != 0 {
            out.try_push(2).map_err(refused)?;
            append_leb(out, encode_u64(operations))?;
        }
        if remainder != 0 {
            // DW_LNS_fixed_advance_pc measures bytes even on fixed-width targets.
            out.try_push(9).map_err(refused)?;
            let advance = u16::try_from(remainder)
                .map_err(|cause| DwarfError::Integer { what: "DWARF fixed advance overflow", cause })?;
            out.try_extend_from_slice(&advance.to_le_bytes()).map_err(DwarfError::Allocation)?;
        }
        Ok(())
    }

    fn finish(self) -> Result<(), DwarfError> {
        let unit_len = unit_length(self.bytes.len())?;
        self.bytes.get_mut(..4).ok_or(DwarfError::Invalid("truncated DWARF unit"))?
            .copy_from_slice(&unit_len.to_le_bytes());
        Ok(())
    }
}

pub fn encode_debug_line(
    program: &DebugLineProgram<'_>,
    min_inst_len: u8,
) -> Result<Vec<u8>, DwarfError> using alloc: Alloc<'_> {
    if program.sequences.iter().all(|sequence| sequence.rows.is_empty()) {
        return Ok(Vec::new());
    }
    let mut bytes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut encoder = Encoder::new(program.directories, program.files, min_inst_len, &mut bytes)?;
    let mut order = LinearGuard::new(Vec::<usize>::new(), move |v| v.drop_with(alloc));
    for sequence in program.sequences {
        encoder.sequence(sequence.start, sequence.end, 0, sequence.rows, &mut order)?;
    }
    encoder.finish()?;
    Ok(LinearGuard::dismiss(bytes))
}

#[derive(Clone, Copy)]
pub struct FunctionRange {
    pub symbol: Symbol,
    pub at: u64,
    pub len: u64,
    pub folded: bool,
}

pub fn encode_placed(
    info: &DebugLineInfo<'_>,
    placed: impl Iterator<Item = FunctionRange>,
    min_inst_len: u8,
    image_base: u64,
) -> Result<Vec<u8>, DwarfError> using alloc: Alloc<'_> {
    if info.functions.iter().all(|function| function.rows.is_empty()) {
        return Ok(Vec::new());
    }
    let mut by_symbol = LinearGuard::new(Vec::<FunctionRange>::new(), move |v| v.drop_with(alloc));
    by_symbol.try_extend_from_iter(placed).map_err(DwarfError::Allocation)?;
    by_symbol.sort_unstable_by_key(|item| item.symbol);
    for (a, b) in by_symbol.iter().zip(by_symbol.iter().skip(1)) {
        if a.symbol == b.symbol {
            return Err(DwarfError::Invalid("ambiguous DWARF function placement"));
        }
    }
    let mut resolved = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    for function in info.functions.iter().filter(|function| !function.rows.is_empty()) {
        let i = by_symbol.binary_search_by_key(&function.symbol, |item| item.symbol)
            .map_err(|insertion| DwarfError::MissingFunction { symbol: function.symbol, insertion })?;
        let item = by_symbol.get(i).ok_or(DwarfError::MissingFunction { symbol: function.symbol, insertion: i })?;
        resolved.try_push((*item, function.rows)).map_err(refused)?;
    }
    resolved.sort_unstable_by_key(|(item, _)| (item.at, item.folded, item.symbol));
    for ((a, _), (b, _)) in resolved.iter().zip(resolved.iter().skip(1)) {
        if a.symbol == b.symbol {
            return Err(DwarfError::DuplicateFunction(a.symbol));
        }
        if a.at == b.at && (!b.folded || a.len != b.len) {
            return Err(DwarfError::Invalid("inconsistent DWARF folded function range"));
        }
    }
    // The canonical function may have no lines of its own. Its code still
    // bounds the sequence emitted for an alias at the same address.
    if resolved.iter().any(|(item, _)| item.folded) {
        for canonical in by_symbol.iter().filter(|item| !item.folded && item.len != 0) {
            if let Ok(i) = resolved.binary_search_by_key(&canonical.at, |(item, _)| item.at) {
                let (item, _) = resolved.get(i).ok_or(DwarfError::Invalid("missing DWARF range"))?;
                if item.folded && item.len != canonical.len {
                    return Err(DwarfError::Invalid("inconsistent DWARF folded function range"));
                }
            }
        }
    }
    let mut bytes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut encoder = Encoder::new(info.directories, info.files, min_inst_len, &mut bytes)?;
    let mut order = LinearGuard::new(Vec::<usize>::new(), move |v| v.drop_with(alloc));
    let mut previous = None;
    for &(item, rows) in resolved.as_slice() {
        if previous == Some(item.at) {
            continue;
        }
        previous = Some(item.at);
        let start = image_base.checked_add(item.at).ok_or(DwarfError::Invalid("DWARF function address overflow"))?;
        let end = start.checked_add(item.len).ok_or(DwarfError::Invalid("DWARF function end overflow"))?;
        encoder.sequence(start, end, start, rows, &mut order)?;
    }
    encoder.finish()?;
    Ok(LinearGuard::dismiss(bytes))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResolvedLine<'r> {
    /// Address at which this line becomes active.
    pub address: u64,
    /// None denotes a file relative to the compilation directory.
    pub directory: Option<&'r str>,
    pub file: &'r str,
    pub line: u32,
    pub column: u32,
    pub is_stmt: bool,
    pub basic_block: bool,
    pub prologue_end: bool,
    pub epilogue_begin: bool,
    pub isa: u64,
    pub discriminator: u64,
}

#[derive(Clone, Copy)]
struct LineRange<'r> {
    line: ResolvedLine<'r>,
    end: u64,
    max_end: u64,
}

pub struct DecodedLineTable<'r, 'a> {
    ranges: Vec<LineRange<'r>>,
    // The range storage borrows the bump arena, while paths borrow the section.
    arena: PhantomData<&'a [LineRange<'r>]>,
}

impl Drop for DecodedLineTable<'_, '_> {
    fn drop(&mut self) {
        replace_linear(&mut self.ranges, Vec::new()).drop_in_bump();
    }
}

impl<'r> DecodedLineTable<'r, '_> {
    /// Find the line covering this address. An end-sequence address is exclusive.
    pub fn lookup_address(&self, addr: u64) -> Option<ResolvedLine<'r>> {
        // Search right first to preserve the last matching row for overlapping sequences.
        fn lookup<'line>(ranges: &[LineRange<'line>], addr: u64) -> Option<ResolvedLine<'line>> {
            let mid = ranges.len() / 2;
            let root = ranges.get(mid)?;
            if addr >= root.max_end {
                return None;
            }
            if root.line.address <= addr {
                if let Some(line) = lookup(ranges.get(mid + 1..)?, addr) {
                    return Some(line);
                }
                if addr < root.end {
                    return Some(root.line);
                }
            }
            lookup(ranges.get(..mid)?, addr)
        }
        lookup(&self.ranges, addr)
    }
}

struct Reader<'r> {
    bytes: &'r [u8],
    at: usize,
}

impl<'r> Reader<'r> {
    fn new(bytes: &'r [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn empty(&self) -> bool {
        self.at == self.bytes.len()
    }

    fn take(&mut self, len: usize) -> Result<&'r [u8], DwarfError> {
        let end = self.at.checked_add(len).ok_or(DwarfError::Invalid("DWARF length overflow"))?;
        let bytes = self.bytes.get(self.at..end).ok_or(DwarfError::Invalid("truncated DWARF line table"))?;
        self.at = end;
        Ok(bytes)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], DwarfError> {
        let mut field = [0; N];
        field.copy_from_slice(self.take(N)?);
        Ok(field)
    }

    fn byte(&mut self) -> Result<u8, DwarfError> {
        self.fixed::<1>().map(|[byte]| byte)
    }

    fn uleb(&mut self) -> Result<u64, DwarfError> {
        Ok(read_u64(self.bytes, &mut self.at)?)
    }

    fn sleb(&mut self) -> Result<i64, DwarfError> {
        Ok(read_i64(self.bytes, &mut self.at)?)
    }

    fn string(&mut self) -> Result<&'r str, DwarfError> {
        let tail = self.bytes.get(self.at..).ok_or(DwarfError::Invalid("DWARF cursor out of bounds"))?;
        let len = tail.iter().position(|&b| b == 0)
            .ok_or(DwarfError::Invalid("unterminated DWARF path component"))?;
        let bytes = self.take(len)?;
        self.take(1)?;
        core::str::from_utf8(bytes).map_err(DwarfError::PathEncoding)
    }

    fn file(&mut self, name: &'r str, directory_count: usize) -> Result<DebugLineFile<'r>, DwarfError> {
        let dir_index = u32::try_from(self.uleb()?)
            .map_err(|cause| DwarfError::Integer { what: "DWARF directory index overflow", cause })?;
        let dir = usize::try_from(dir_index)
            .map_err(|cause| DwarfError::Integer { what: "DWARF directory index overflow", cause })?;
        if dir > directory_count {
            return Err(DwarfError::Invalid("DWARF directory index out of bounds"));
        }
        self.uleb()?; // Modification time.
        self.uleb()?; // File size.
        Ok(DebugLineFile { name, dir_index })
    }
}

struct LineHeader<'r> {
    min_inst_len: u64,
    max_ops: NonZeroU64,
    default_is_stmt: bool,
    line_base: i64,
    line_range: NonZeroU8,
    opcode_base: u8,
    standard_lengths: &'r [u8],
}

impl<'r> LineHeader<'r> {
    fn read(reader: &mut Reader<'r>) -> Result<Self, DwarfError> {
        let [min_inst_len, max_ops, default_is_stmt, line_base, line_range, opcode_base] = reader.fixed()?;
        let invalid = || DwarfError::Invalid("invalid DWARF line header");
        if min_inst_len == 0 || default_is_stmt > 1 {
            return Err(invalid());
        }
        let max_ops = NonZeroU64::new(u64::from(max_ops)).ok_or_else(invalid)?;
        let line_range = NonZeroU8::new(line_range).ok_or_else(invalid)?;
        let count = opcode_base.checked_sub(1).ok_or_else(invalid)?;
        let standard_lengths = reader.take(usize::from(count))?;
        // Known opcodes consume a fixed number of operands. A conflicting
        // header would put readers skipping the opcode at a different byte.
        if standard_lengths.iter().zip(STANDARD_LENGTHS).any(|(&given, expected)| given != expected) {
            return Err(DwarfError::Invalid("invalid DWARF standard opcode length"));
        }
        Ok(Self {
            min_inst_len: u64::from(min_inst_len),
            max_ops,
            default_is_stmt: default_is_stmt == 1,
            line_base: i64::from(i8::from_le_bytes([line_base])),
            line_range,
            opcode_base,
            standard_lengths,
        })
    }
}

struct State {
    address: u64,
    op_index: u64,
    file: u64,
    line: i64,
    column: u64,
    is_stmt: bool,
    basic_block: bool,
    prologue_end: bool,
    epilogue_begin: bool,
    isa: u64,
    discriminator: u64,
}

impl State {
    fn new(is_stmt: bool) -> Self {
        Self {
            address: 0, op_index: 0, file: 1, line: 1, column: 0, is_stmt, basic_block: false,
            prologue_end: false, epilogue_begin: false, isa: 0, discriminator: 0,
        }
    }

    fn advance_bytes(&mut self, bytes: u64) -> Result<(), DwarfError> {
        self.address = self.address.checked_add(bytes).ok_or(DwarfError::Invalid("DWARF address overflow"))?;
        Ok(())
    }

    fn advance_ops(&mut self, ops: u64, header: &LineHeader<'_>) -> Result<(), DwarfError> {
        // Both residues are below the one-byte maximum, even for u64::MAX ops.
        let partial = (ops % header.max_ops).strict_add(self.op_index);
        let instructions = (ops / header.max_ops).checked_add(partial / header.max_ops)
            .ok_or(DwarfError::Invalid("DWARF operation count overflow"))?;
        self.op_index = partial % header.max_ops;
        let bytes = instructions.checked_mul(header.min_inst_len)
            .ok_or(DwarfError::Invalid("DWARF address overflow"))?;
        self.advance_bytes(bytes)
    }

    fn advance_line(&mut self, delta: i64) -> Result<(), DwarfError> {
        self.line = self.line.checked_add(delta).ok_or(DwarfError::Invalid("DWARF line overflow"))?;
        Ok(())
    }

    fn emit<'r>(
        &mut self,
        directories: &[&'r str],
        files: &[DebugLineFile<'r>],
    ) -> Result<ResolvedLine<'r>, DwarfError> {
        let file_idx = usize::try_from(self.file)
            .map_err(|cause| DwarfError::Integer { what: "DWARF file index overflow", cause })?;
        let file = file_idx.checked_sub(1).and_then(|index| files.get(index))
            .ok_or(DwarfError::Invalid("DWARF file index out of bounds"))?;
        let dir = match file.dir_index.checked_sub(1) {
            None => None,
            Some(index) => {
                let index = usize::try_from(index)
                    .map_err(|cause| DwarfError::Integer { what: "DWARF directory index overflow", cause })?;
                Some(*directories.get(index).ok_or(DwarfError::Invalid("DWARF directory index out of bounds"))?)
            }
        };
        let row = ResolvedLine {
            address: self.address,
            directory: dir,
            file: file.name,
            line: u32::try_from(self.line)
                .map_err(|cause| DwarfError::Integer { what: "DWARF line out of bounds", cause })?,
            column: u32::try_from(self.column)
                .map_err(|cause| DwarfError::Integer { what: "DWARF column out of bounds", cause })?,
            is_stmt: self.is_stmt,
            basic_block: self.basic_block,
            prologue_end: self.prologue_end,
            epilogue_begin: self.epilogue_begin,
            isa: self.isa,
            discriminator: self.discriminator,
        };
        self.basic_block = false;
        self.prologue_end = false;
        self.epilogue_begin = false;
        self.discriminator = 0;
        Ok(row)
    }
}

fn close_row<'r>(
    ranges: &mut Vec<LineRange<'r>>,
    previous: Option<ResolvedLine<'r>>,
    end: u64,
) -> Result<(), DwarfError> using alloc: Alloc<'_> {
    if let Some(line) = previous {
        if end < line.address {
            return Err(DwarfError::Invalid("DWARF line sequence goes backwards"));
        }
        if line.address < end {
            // Until index() fills max_end, use its slot for the input ordinal. Equal
            // ranges then resolve to the last row without allocating a stable sort.
            let ordinal = u64::try_from(ranges.len())
                .map_err(|cause| DwarfError::Integer { what: "DWARF line range count", cause })?;
            ranges.try_push(LineRange { line, end, max_end: ordinal }).map_err(refused)?;
        }
    }
    Ok(())
}

fn decode_unit<'r>(
    bytes: &'r [u8],
    dwarf64: bool,
    ranges: &mut Vec<LineRange<'r>>,
) -> Result<(), DwarfError> using alloc: Alloc<'_> {
    let mut unit = Reader::new(bytes);
    if u16::from_le_bytes(unit.fixed()?) != 4 {
        return Err(DwarfError::Invalid("expected DWARF version 4 line table"));
    }
    let header_len = if dwarf64 {
        u64::from_le_bytes(unit.fixed()?)
    } else {
        u64::from(u32::from_le_bytes(unit.fixed()?))
    };
    let header_len = usize::try_from(header_len)
        .map_err(|cause| DwarfError::Integer { what: "DWARF header too large", cause })?;
    let mut prologue = Reader::new(unit.take(header_len)?);
    let header = LineHeader::read(&mut prologue)?;
    let mut directories = LinearGuard::new(Vec::<&str>::new(), move |v| v.drop_with(alloc));
    loop {
        let name = prologue.string()?;
        if name.is_empty() {
            break;
        }
        directories.try_push(name).map_err(refused)?;
    }
    let mut files = LinearGuard::new(Vec::<DebugLineFile<'_>>::new(), move |v| v.drop_with(alloc));
    loop {
        let name = prologue.string()?;
        if name.is_empty() {
            break;
        }
        files.try_push(prologue.file(name, directories.len())?).map_err(refused)?;
    }
    if !prologue.empty() {
        return Err(DwarfError::Invalid("extra bytes in DWARF line header"));
    }
    let mut state = State::new(header.default_is_stmt);
    let mut previous = None;
    let mut in_sequence = false;
    // DWARF 4 has no address-size field in the line prologue. A set_address
    // operand fixes the width for the whole unit, even across end_sequence.
    let mut address_size = None;
    while !unit.empty() {
        let opcode = unit.byte()?;
        let emit = match opcode {
            0 => {
                let len = usize::try_from(unit.uleb()?)
                    .map_err(|cause| DwarfError::Integer { what: "DWARF extended opcode too long", cause })?;
                if len == 0 {
                    return Err(DwarfError::Invalid("empty DWARF extended opcode"));
                }
                let mut operand = Reader::new(unit.take(len)?);
                match operand.byte()? {
                    0 => return Err(DwarfError::Invalid("reserved DWARF extended opcode")),
                    1 => {
                        if !operand.empty() {
                            return Err(DwarfError::Invalid("extra bytes in DWARF end_sequence"));
                        }
                        close_row(ranges, previous.take(), state.address)?;
                        state = State::new(header.default_is_stmt);
                        in_sequence = false;
                        continue;
                    }
                    2 => {
                        let width = len - 1;
                        state.address = match width {
                            4 => u64::from(u32::from_le_bytes(operand.fixed()?)),
                            8 => u64::from_le_bytes(operand.fixed()?),
                            _ => return Err(DwarfError::Invalid("invalid DWARF set_address size")),
                        };
                        if address_size.replace(width).is_some_and(|old| old != width) {
                            return Err(DwarfError::Invalid("inconsistent DWARF address size"));
                        }
                        state.op_index = 0;
                    }
                    3 => {
                        let name = operand.string()?;
                        if name.is_empty() {
                            return Err(DwarfError::Invalid("empty DWARF define_file name"));
                        }
                        files.try_push(operand.file(name, directories.len())?).map_err(refused)?;
                    }
                    4 => state.discriminator = operand.uleb()?,
                    _ => {
                        // Unknown extended opcodes have a length and can be skipped.
                        continue;
                    }
                }
                if !operand.empty() {
                    return Err(DwarfError::Invalid("extra bytes in DWARF extended opcode"));
                }
                false
            }
            special if special >= header.opcode_base => {
                let adjusted = special.strict_sub(header.opcode_base);
                state.advance_ops(u64::from(adjusted / header.line_range), &header)?;
                state.advance_line(header.line_base.strict_add(i64::from(adjusted % header.line_range)))?;
                true
            }
            1 => true,
            standard => {
                match standard {
                    2 => state.advance_ops(unit.uleb()?, &header)?,
                    3 => state.advance_line(unit.sleb()?)?,
                    4 => state.file = unit.uleb()?,
                    5 => state.column = unit.uleb()?,
                    6 => state.is_stmt = !state.is_stmt,
                    7 => state.basic_block = true,
                    8 => state.advance_ops(u64::from(u8::MAX.strict_sub(header.opcode_base) / header.line_range), &header)?,
                    9 => {
                        state.advance_bytes(u64::from(u16::from_le_bytes(unit.fixed()?)))?;
                        state.op_index = 0;
                    }
                    10 => state.prologue_end = true,
                    11 => state.epilogue_begin = true,
                    12 => state.isa = unit.uleb()?,
                    _ => {
                        let count = header.standard_lengths.get(usize::from(standard.strict_sub(1)))
                            .ok_or(DwarfError::Invalid("missing DWARF standard opcode length"))?;
                        for _ in 0..*count {
                            blaze_leb128::skip(unit.bytes, &mut unit.at)?;
                        }
                        continue;
                    }
                }
                false
            }
        };
        in_sequence = true;
        if state.address > u64::from(u32::MAX) {
            if address_size == Some(4) {
                return Err(DwarfError::Invalid("DWARF address exceeds 32 bits"));
            }
            // A later set_address cannot retroactively narrow earlier PCs.
            address_size = Some(8);
        }
        if emit {
            let row = state.emit(&directories, &files)?;
            close_row(ranges, previous.replace(row), row.address)?;
        }
    }
    if in_sequence {
        return Err(DwarfError::Invalid("DWARF line sequence missing end_sequence"));
    }
    Ok(())
}

/// Decode DWARF 4 line units and build an address index in the arena. Path strings borrow the section.
pub fn decode_debug_line<'r: 'a, 'a>(
    bytes: &'r [u8],
    bump: Bump<'a>,
) -> Result<DecodedLineTable<'r, 'a>, DwarfError> {
    let mut section = Reader::new(bytes);
    let mut table = DecodedLineTable { ranges: Vec::new(), arena: PhantomData };
    while !section.empty() {
        let initial = u32::from_le_bytes(section.fixed()?);
        let dwarf64 = initial == u32::MAX;
        let unit_len = match initial {
            u32::MAX => u64::from_le_bytes(section.fixed()?),
            0xffff_fff0..=0xffff_fffe => return Err(DwarfError::Invalid("reserved DWARF initial length")),
            _ => u64::from(initial),
        };
        let unit_len = usize::try_from(unit_len)
            .map_err(|cause| DwarfError::Integer { what: "DWARF line unit too large", cause })?;
        with alloc = bump.alloc() {
            decode_unit(section.take(unit_len)?, dwarf64, &mut table.ranges)?;
        }
    }
    table.ranges.sort_unstable_by_key(|range| (range.line.address, range.end, range.max_end));
    // Store each balanced subtree's largest end at its midpoint. One long sequence
    // overlapping many short ones can otherwise force a linear scan per lookup.
    fn index(ranges: &mut [LineRange<'_>]) -> Option<u64> {
        if ranges.is_empty() {
            return Some(0);
        }
        let mid = ranges.len() / 2;
        let left = index(ranges.get_mut(..mid)?)?;
        let right = index(ranges.get_mut(mid + 1..)?)?;
        let root = ranges.get_mut(mid)?;
        root.max_end = root.end.max(left).max(right);
        Some(root.max_end)
    }
    index(&mut table.ranges).ok_or(DwarfError::Invalid("invalid DWARF line range index"))?;
    Ok(table)
}

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("unexpected test failure: {error:?}"),
    }
}

#[cfg(test)]
#[path = "dwarf_tests.rs"]
mod tests;

#[cfg(test)]
mod decoder_tests {
    use super::{DwarfError, LebError, State, decode_debug_line, must_ok};
    use blaze_mem::{Frame, Tag};

    // Independent DWARF32 fixture with no directories and one file.
    const UNIT: [u8; 35] = [
        31, 0, 0, 0, 4, 0, 25, 0, 0, 0,
        1, 1, 1, 251, 14, 13, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1,
        0, b'x', 0, 0, 0, 0, 0,
    ];

    fn decode(program: &[u8]) -> Result<(), DwarfError> {
        let frame = must_ok(Frame::new(Tag::Other));
        let mut bytes = [0; 80];
        let end = UNIT.len() + program.len();
        bytes[..UNIT.len()].copy_from_slice(&UNIT);
        bytes[UNIT.len()..end].copy_from_slice(program);
        bytes[0] = must_ok(u8::try_from(end - 4));
        decode_debug_line(&bytes[..end], frame.arena().bump()).map(drop)
    }

    #[test]
    fn rejects_bad_unit_and_prologue_boundaries() {
        let frame = must_ok(Frame::new(Tag::Other));
        let bump = frame.arena().bump();
        for (at, value) in [
            (0, 32), (4, 5), (6, 26), (6, 24), (10, 0), (11, 0), (12, 2),
            (14, 0), (15, 0), (15, 255), (16, 1), (28, b'd'), (34, b'y'),
        ] {
            let mut unit = UNIT;
            unit[at] = value;
            assert!(decode_debug_line(&unit, bump).is_err());
        }
        assert!(decode_debug_line(&0xffff_fff0_u32.to_le_bytes(), bump).is_err());
        assert!(decode_debug_line(&[0xff; 12], bump).is_err());
    }

    #[test]
    fn rejects_malformed_instructions_without_reading_past_their_operands() {
        for program in [
            &[0, 0][..], &[0, 1, 0], &[0, 2, 1, 0], &[0, 4, 0xff, 1],
            &[0, 1, 2], &[0, 2, 3, b'x'], &[0, 2, 4, 0x80, 0, 1, 1],
            &[2, 0x80], &[3, 0x80], &[4], &[5], &[9, 1], &[12],
        ] {
            assert!(decode(program).is_err());
        }
        // A length-delimited extension must neither execute its payload nor
        // begin another sequence after the preceding end_sequence.
        assert_eq!(decode(&[1, 2, 1, 0, 1, 1, 0, 3, 0xff, 2, 0x80]), Ok(()));
        assert!(decode(&[1, 0, 1, 0xff]).is_err());
    }

    #[test]
    fn skips_only_complete_unknown_standard_operands() {
        let frame = must_ok(Frame::new(Tag::Other));
        let bump = frame.arena().bump();
        let mut bytes = [0; 39];
        bytes[..28].copy_from_slice(&UNIT[..28]);
        bytes[29..36].copy_from_slice(&UNIT[28..]);
        bytes[0] = 35;
        bytes[6] = 26;
        bytes[15] = 14;
        bytes[28] = 1; // Opcode 13 has one LEB operand.
        bytes[36..].copy_from_slice(&[13, 0x80, 0]);
        assert!(decode_debug_line(&bytes, bump).is_ok());
        bytes[0] = 34;
        assert!(matches!(decode_debug_line(&bytes, bump), Err(DwarfError::Leb(LebError::Truncated))));
    }

    #[test]
    fn enforces_address_size_across_operations_and_sequences() {
        assert_eq!(decode(&[0, 5, 2, 255, 255, 255, 255, 0, 1, 1]), Ok(()));
        for program in [
            &[0, 5, 2, 255, 255, 255, 255, 2, 1, 0, 1, 1][..],
            &[0, 5, 2, 255, 255, 255, 255, 9, 1, 0, 0, 1, 1],
            &[0, 5, 2, 255, 255, 255, 255, 8, 0, 1, 1],
            &[0, 5, 2, 255, 255, 255, 255, 32, 0, 1, 1],
        ] {
            assert_eq!(decode(program), Err(DwarfError::Invalid("DWARF address exceeds 32 bits")));
        }
        assert_eq!(decode(&[
            0, 5, 2, 0, 0, 0, 0, 0, 1, 1,
            0, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
        ]), Err(DwarfError::Invalid("inconsistent DWARF address size")));
        let mut state = State::new(true);
        must_ok(state.advance_line(i64::MIN));
        assert!(state.advance_line(-2).is_err());
        state.address = u64::MAX;
        assert!(state.advance_bytes(1).is_err());
    }
}
