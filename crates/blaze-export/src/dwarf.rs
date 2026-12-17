//! DWARF 4 line tables for linked, little-endian executables.

#![forbid(unsafe_code)]

use blaze_code::record::Symbol;
use blaze_leb128::{encode_i64, encode_u64, read_i64, read_u64, LebError};
use blaze_own::{Alloc, Bump, DropWith, LinearGuard, cap::Vec, replace_linear};
use core::{fmt, marker::PhantomData};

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

fn allocation(error: blaze_own::AllocFailure) -> DwarfError {
    match error {
        blaze_own::AllocFailure::CapacityOverflow { .. } => DwarfError::Invalid("DWARF line table capacity overflow"),
        blaze_own::AllocFailure::Refused { .. } => DwarfError::Invalid("DWARF line table allocation refused"),
    }
}

fn refused<T: Copy>(error: blaze_own::Refused<T>) -> DwarfError {
    allocation(error.why)
}

fn append_leb(
    out: &mut Vec<u8>,
    encoded: ([u8; blaze_leb128::MAX_LEN], usize),
) -> Result<(), DwarfError> using alloc: Alloc<'_> {
    let (bytes, len) = encoded;
    let used = bytes.get(..len).ok_or(DwarfError::Invalid("invalid LEB128 encoding length"))?;
    out.try_extend_from_slice(used).map_err(allocation)
}

// Encode directly into the public return buffer without copying the finished section.
fn name(out: &mut Vec<u8>, text: &str) -> Result<(), DwarfError> using alloc: Alloc<'_> {
    if text.is_empty() || text.as_bytes().contains(&0) {
        return Err(DwarfError::Invalid("invalid DWARF path component"));
    }
    out.try_extend_from_slice(text.as_bytes()).map_err(allocation)?;
    out.try_push(0).map_err(refused)?;
    Ok(())
}

struct Encoder<'a> {
    bytes: &'a mut Vec<u8>,
    min_inst_len: u8,
    file_count: usize,
}

impl<'a> Encoder<'a> {
    fn new(
        directories: &[&str],
        files: &[DebugLineFile<'_>],
        min_inst_len: u8,
        bytes: &'a mut Vec<u8>,
    ) -> Result<Self, DwarfError> using alloc: Alloc<'_> {
        if min_inst_len == 0 {
            return Err(DwarfError::Invalid("zero DWARF minimum instruction length"));
        }
        bytes.try_extend_from_slice(&[0, 0, 0, 0, 4, 0, 0, 0, 0, 0]).map_err(allocation)?;
        let [line_base, ..] = LINE_BASE.to_le_bytes();
        bytes.try_extend_from_slice(&[min_inst_len, 1, 1, line_base, LINE_RANGE, OPCODE_BASE]).map_err(allocation)?;
        bytes.try_extend_from_slice(&STANDARD_LENGTHS).map_err(allocation)?;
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
            bytes.try_extend_from_slice(&[0, 0]).map_err(allocation)?; // Modification time and file size.
        }
        bytes.try_push(0).map_err(refused)?;
        let header_len = u32::try_from(bytes.len() - 10)
            .map_err(|cause| DwarfError::Integer { what: "DWARF header too large", cause })?;
        bytes.get_mut(6..10).ok_or(DwarfError::Invalid("truncated DWARF header"))?
            .copy_from_slice(&header_len.to_le_bytes());
        Ok(Self { bytes, min_inst_len, file_count: files.len() })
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
        order.clear();
        let sorted = rows.iter().zip(rows.iter().skip(1)).all(|(a, b)| a.address_offset <= b.address_offset);
        if !sorted {
            order.try_extend_from_iter(0..rows.len()).map_err(allocation)?;
            // Preserve input order for rows at the same address.
            order.sort_unstable_by_key(|&i| (rows.get(i).map(|row| row.address_offset), i));
        }
        self.bytes.try_extend_from_slice(&[0, 9, 2]).map_err(allocation)?;
        self.bytes.try_extend_from_slice(&start.to_le_bytes()).map_err(allocation)?;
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
            previous = row;
        }
        self.advance_pc(end - previous.address_offset)?;
        self.bytes.try_extend_from_slice(&[0, 1, 1]).map_err(allocation)?;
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
        let pc_delta = row.address_offset - previous.address_offset;
        let line_delta = i64::from(row.line) - i64::from(previous.line);
        let min_inst_len = u64::from(self.min_inst_len);
        let line_range = u64::from(LINE_RANGE);
        if (LINE_BASE..LINE_BASE + i64::from(LINE_RANGE)).contains(&line_delta)
            && pc_delta % min_inst_len == 0
        {
            let opcode = u64::from(OPCODE_BASE) + line_delta.abs_diff(LINE_BASE);
            let operations = pc_delta / min_inst_len;
            if operations <= (u64::from(u8::MAX) - opcode) / line_range {
                let byte = u8::try_from(opcode + operations * line_range)
                    .map_err(|cause| DwarfError::Integer { what: "DWARF special opcode overflow", cause })?;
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
        let min_inst_len = u64::from(self.min_inst_len);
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
            out.try_extend_from_slice(&advance.to_le_bytes()).map_err(allocation)?;
        }
        Ok(())
    }

    fn finish(self) -> Result<(), DwarfError> {
        // 0xfffffff0 through 0xffffffff are reserved DWARF initial lengths.
        let unit_len = u32::try_from(self.bytes.len() - 4)
            .map_err(|cause| DwarfError::Integer { what: "DWARF line unit too large", cause })?;
        if unit_len >= 0xffff_fff0 {
            return Err(DwarfError::Invalid("DWARF line unit too large"));
        }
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

// Keep exporter-specific types at the API boundary. Projection is lazy so the
// encoder only allocates the one sorted copy it already needs.
mod adapter {
    use super::{DebugLineInfo, DwarfError, FunctionRange, encode_placed};
    use blaze_own::{Alloc, cap::Vec};
    use super::super::{input::Platform, layout::Placed};

    /// Resolve functions after final placement. Folded functions share bytes, so their address uses
    /// the canonical function's lines if present, or the lowest-symbol alias with lines otherwise.
    pub fn encode_debug_line_for_layout(
        info: &DebugLineInfo<'_>,
        placed: &[Placed],
        platform: Platform,
        image_base: u64,
    ) -> Result<Vec<u8>, DwarfError> using alloc: Alloc<'_> {
        let min_inst_len = if platform.is_x86_64() { 1 } else { 4 };
        let ranges = placed.iter().map(|item| FunctionRange {
            symbol: item.symbol, at: item.at, len: item.len, folded: item.folded,
        });
        encode_placed(info, ranges, min_inst_len, image_base)
    }
}

pub use adapter::encode_debug_line_for_layout;

#[derive(Clone, Copy)]
struct FunctionRange {
    symbol: Symbol,
    at: u64,
    len: u64,
    folded: bool,
}

fn encode_placed(
    info: &DebugLineInfo<'_>,
    placed: impl Iterator<Item = FunctionRange>,
    min_inst_len: u8,
    image_base: u64,
) -> Result<Vec<u8>, DwarfError> using alloc: Alloc<'_> {
    if info.functions.iter().all(|function| function.rows.is_empty()) {
        return Ok(Vec::new());
    }
    let mut by_symbol = LinearGuard::new(Vec::<FunctionRange>::new(), move |v| v.drop_with(alloc));
    by_symbol.try_extend_from_iter(placed).map_err(allocation)?;
    by_symbol.sort_unstable_by_key(|item| item.symbol);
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
        self.take(N)?.try_into().map_err(|_| DwarfError::Invalid("invalid DWARF field width"))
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
    max_ops: u64,
    default_is_stmt: bool,
    line_base: i64,
    line_range: u8,
    opcode_base: u8,
    standard_lengths: &'r [u8],
}

impl<'r> LineHeader<'r> {
    fn read(reader: &mut Reader<'r>) -> Result<Self, DwarfError> {
        let [min_inst_len, max_ops, default_is_stmt, line_base, line_range, opcode_base] = reader.fixed()?;
        if min_inst_len == 0 || max_ops == 0 || line_range == 0 || opcode_base == 0 || default_is_stmt > 1 {
            return Err(DwarfError::Invalid("invalid DWARF line header"));
        }
        let standard_lengths = reader.take(usize::from(opcode_base - 1))?;
        // Known opcodes consume a fixed number of operands. A conflicting
        // header would put readers skipping the opcode at a different byte.
        if standard_lengths.iter().zip(STANDARD_LENGTHS).any(|(&given, expected)| given != expected) {
            return Err(DwarfError::Invalid("invalid DWARF standard opcode length"));
        }
        Ok(Self {
            min_inst_len: u64::from(min_inst_len),
            max_ops: u64::from(max_ops),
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
        let partial = ops % header.max_ops + self.op_index;
        let instructions = ops / header.max_ops + partial / header.max_ops;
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
    while !unit.empty() {
        let opcode = unit.byte()?;
        in_sequence = true;
        let emit = match opcode {
            0 => {
                let len = usize::try_from(unit.uleb()?)
                    .map_err(|cause| DwarfError::Integer { what: "DWARF extended opcode too long", cause })?;
                let mut operand = Reader::new(unit.take(len)?);
                match operand.byte()? {
                    1 => {
                        close_row(ranges, previous.take(), state.address)?;
                        state = State::new(header.default_is_stmt);
                        in_sequence = false;
                    }
                    2 => {
                        state.address = match len {
                            5 => u64::from(u32::from_le_bytes(operand.fixed()?)),
                            9 => u64::from_le_bytes(operand.fixed()?),
                            _ => return Err(DwarfError::Invalid("invalid DWARF set_address size")),
                        };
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
                let adjusted = special - header.opcode_base;
                state.advance_ops(u64::from(adjusted / header.line_range), &header)?;
                state.advance_line(header.line_base + i64::from(adjusted % header.line_range))?;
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
                    8 => state.advance_ops(u64::from((u8::MAX - header.opcode_base) / header.line_range), &header)?,
                    9 => {
                        state.advance_bytes(u64::from(u16::from_le_bytes(unit.fixed()?)))?;
                        state.op_index = 0;
                    }
                    10 => state.prologue_end = true,
                    11 => state.epilogue_begin = true,
                    12 => state.isa = unit.uleb()?,
                    _ => {
                        let count = header.standard_lengths.get(usize::from(standard - 1))
                            .ok_or(DwarfError::Invalid("missing DWARF standard opcode length"))?;
                        for _ in 0..*count {
                            blaze_leb128::skip(unit.bytes, &mut unit.at)?;
                        }
                    }
                }
                false
            }
        };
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
mod tests {
    use super::*;
    use super::super::{input::Platform, layout::Placed};
    use blaze_mem::{Frame, Tag};

    const START: u64 = 0xf000_0000_0000_0000;
    const DIRS: [&str; 1] = ["src"];
    const FILES: [DebugLineFile<'static>; 2] = [
        DebugLineFile { name: "main.rs", dir_index: 1 },
        DebugLineFile { name: "other.rs", dir_index: 0 },
    ];

    fn program_offset(bytes: &[u8]) -> usize {
        let len = u32::from_le_bytes(bytes[6..10].try_into().unwrap());
        10 + usize::try_from(len).unwrap()
    }

    const fn row(address_offset: u64, line: u32) -> DebugLineRow {
        DebugLineRow {
            address_offset, file_idx: 1, line, column: 0, is_stmt: true,
            prologue_end: false, epilogue_begin: false,
        }
    }

    #[test]
    fn rejects_conflicting_opcode_lengths_and_overflowing_operands() {
        let mut reader = Reader::new(&[1, 1, 1, 0, 14, 3, 0, 0]);
        assert!(matches!(LineHeader::read(&mut reader), Err(DwarfError::Invalid("invalid DWARF standard opcode length"))));
        let oversized = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 2];
        assert!(matches!(Reader::new(&oversized).uleb(), Err(DwarfError::Leb(LebError::Overflow))));
        assert!(matches!(Reader::new(&oversized).sleb(), Err(DwarfError::Leb(LebError::Overflow))));
        let mut state = State::new(true);
        assert!(state.advance_line(i64::MAX).is_err());
    }

    #[test]
    fn rejects_untrusted_file_and_directory_indices() {
        let mut state = State::new(true);
        state.file = u64::MAX;
        assert!(state.emit(&DIRS, &FILES).is_err());
        state.file = 1;
        let files = [DebugLineFile { name: "bad.rs", dir_index: 2 }];
        assert!(matches!(
            state.emit(&DIRS, &files),
            Err(DwarfError::Invalid("DWARF directory index out of bounds"))
        ));
    }

    #[test]
    fn line_program_round_trips_both_instruction_sizes() {
        let frame = Frame::new(Tag::Other).unwrap();
        let bump = frame.arena().bump();
        let alloc = bump.alloc();
        for min_inst_len in [1, 4] {
            let step = u64::from(min_inst_len);
            let large = START + 9000 * step;
            let first_end = large + 2 * step + 1;
            let second_start = first_end + 32;
            let rows = [
                DebugLineRow {
                    file_idx: 2, column: 42, is_stmt: false, epilogue_begin: true,
                    ..row(large, 1700)
                },
                DebugLineRow { prologue_end: true, ..row(START, 5) },
                row(START + step, 3),
                DebugLineRow { file_idx: 2, column: 1, is_stmt: false, ..row(large + step, 3) },
            ];
            let second_rows = [row(second_start, 1)];
            let sequences = [
                DebugLineSequence { start: START, end: first_end, rows: &rows },
                DebugLineSequence { start: first_end, end: second_start, rows: &[] },
                DebugLineSequence { start: second_start, end: second_start + 4, rows: &second_rows },
            ];
            let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
            let bytes = with alloc = alloc { encode_debug_line(&program, min_inst_len).unwrap() };
            let bytes = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
            assert_eq!(bytes[10], min_inst_len);
            let start_of_code = program_offset(&bytes);
            // `set_address`, then `prologue_end` and two known special opcodes.
            assert_eq!(&bytes[start_of_code..start_of_code + 3], &[0, 9, 2]);
            assert_eq!(&bytes[start_of_code + 11..start_of_code + 14], &[10, 22, 30]);
            let table = decode_debug_line(&bytes, bump).unwrap();
            let first = table.lookup_address(START).unwrap();
            assert_eq!((first.directory, first.file, first.line, first.column), (Some("src"), "main.rs", 5, 0));
            assert!(first.is_stmt && first.prologue_end);
            let second = table.lookup_address(large - 1).unwrap();
            assert_eq!((second.address, second.line), (START + step, 3));
            assert!(!second.prologue_end);
            let third = table.lookup_address(large).unwrap();
            assert_eq!((third.directory, third.file, third.line, third.column), (None, "other.rs", 1700, 42));
            assert!(!third.is_stmt && third.epilogue_begin);
            let last = table.lookup_address(first_end - 1).unwrap();
            assert_eq!((last.address, last.file, last.line, last.column), (large + step, "other.rs", 3, 1));
            assert!(!last.is_stmt && !last.epilogue_begin);
            assert!(table.lookup_address(START - 1).is_none());
            assert!(table.lookup_address(first_end).is_none());
            assert!(table.lookup_address(second_start - 1).is_none());
            let next = table.lookup_address(second_start).unwrap();
            assert_eq!((next.directory, next.file, next.line, next.column), (Some("src"), "main.rs", 1, 0));
            assert!(next.is_stmt);
            assert!(table.lookup_address(second_start + 4).is_none());
        }
    }

    #[test]
    fn the_oracle_catches_corrupted_line_delta() -> Result<(), core::num::TryFromIntError> {
        let frame = Frame::new(Tag::Other).unwrap();
        let bump = frame.arena().bump();
        let alloc = bump.alloc();
        let rows = [row(START, 17)];
        let sequences = [DebugLineSequence { start: START, end: START + 4, rows: &rows }];
        let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
        let bytes = with alloc = alloc { encode_debug_line(&program, 4).unwrap() };
        let mut bytes = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
        let delta_opcode = program_offset(&bytes) + 11;
        assert_eq!(&bytes[delta_opcode..delta_opcode + 2], &[3, 16]);
        assert_eq!(decode_debug_line(&bytes, bump).unwrap().lookup_address(START).unwrap().line, 17);
        bytes[delta_opcode + 1] = 15;
        assert_eq!(decode_debug_line(&bytes, bump).unwrap().lookup_address(START).unwrap().line, 16);
        assert_eq!(&bytes[bytes.len() - 3..], &[0, 1, 1]);
        let truncated = bytes.len() - 3;
        bytes.truncate(truncated);
        let unit_len = u32::try_from(bytes.len() - 4)?;
        bytes[..4].copy_from_slice(&unit_len.to_le_bytes());
        assert!(matches!(
            decode_debug_line(&bytes, bump),
            Err(DwarfError::Invalid("DWARF line sequence missing end_sequence"))
        ));
        Ok(())
    }

    #[test]
    fn decoder_handles_extended_and_operation_index_state() {
        let frame = Frame::new(Tag::Other).unwrap();
        let bump = frame.arena().bump();
        let alloc = bump.alloc();
        let mut bytes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
        with alloc = alloc {
            let encoder = Encoder::new(&DIRS, &FILES[..1], 4, &mut bytes).unwrap();
            let bytes = &mut *encoder.bytes;
            bytes[11] = 2; // Two operations per instruction.
            bytes.extend_from_slice(&[0, 9, 2]);
            bytes.extend_from_slice(&START.to_le_bytes());
            bytes.extend_from_slice(&[
                0, 10, 3, b'd', b'y', b'n', b'.', b'c', 0, 1, 0, 0, // define_file
                4, 2,    // set_file(dynamic)
                12, 3,   // set_isa(3)
                0, 2, 4, 7, // set_discriminator(7)
                7,       // set_basic_block
                2, 1,    // advance one operation, still at START
                1,       // copy
                2, 1,    // next operation advances one instruction
                19,      // special opcode: no address change, line delta +1
                8,       // const_add_pc: 17 operations, 8 instructions
                0, 1, 1, // end_sequence
            ]);
            encoder.finish().unwrap();
        }
        let table = decode_debug_line(&bytes, bump).unwrap();
        let first = table.lookup_address(START + 3).unwrap();
        assert_eq!((first.address, first.directory, first.file, first.line), (START, Some("src"), "dyn.c", 1));
        assert_eq!((first.basic_block, first.isa, first.discriminator), (true, 3, 7));
        let next = table.lookup_address(START + 4).unwrap();
        assert_eq!((next.address, next.line, next.basic_block, next.isa, next.discriminator), (START + 4, 2, false, 3, 0));
        assert!(table.lookup_address(START + 36).is_none());
    }

    #[test]
    fn empty_debug_info_has_no_section_payload() {
        let frame = Frame::new(Tag::Other).unwrap();
        let bump = frame.arena().bump();
        let program = DebugLineProgram { directories: &[], files: &[], sequences: &[] };
        let bytes = with alloc = bump.alloc() { encode_debug_line(&program, 4).unwrap() };
        assert!(bytes.is_empty());
        bytes.drop_with(bump.alloc());
        assert!(decode_debug_line(&[], bump).unwrap().lookup_address(0).is_none());
    }

    #[test]
    fn address_advance_can_span_the_full_operation_range() {
        let frame = Frame::new(Tag::Other).unwrap();
        let bump = frame.arena().bump();
        let rows = [row(0, 1), row(1 << 63, 2)];
        let sequences = [DebugLineSequence { start: 0, end: u64::MAX, rows: &rows }];
        let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
        let bytes = with alloc = bump.alloc() { encode_debug_line(&program, 1).unwrap() };
        let bytes = LinearGuard::new(bytes, move |v| v.drop_with(bump.alloc()));
        let table = decode_debug_line(&bytes, bump).unwrap();
        assert_eq!(table.lookup_address((1 << 63) - 1).unwrap().line, 1);
        assert_eq!(table.lookup_address(u64::MAX - 1).unwrap().line, 2);
        assert!(table.lookup_address(u64::MAX).is_none());
    }

    #[test]
    fn folded_functions_use_the_canonical_lines_for_shared_addresses() {
        let frame = Frame::new(Tag::Other).unwrap();
        let bump = frame.arena().bump();
        let canonical = Symbol([2; 32]);
        let alias = Symbol([1; 32]);
        let placed = [
            Placed { symbol: alias, at: 32, len: 8, tier: None, folded: true },
            Placed { symbol: canonical, at: 32, len: 8, tier: None, folded: false },
        ];
        let functions = [
            DebugFunctionLines { symbol: alias, rows: &[row(0, 100)] },
            DebugFunctionLines { symbol: canonical, rows: &[row(0, 200)] },
        ];
        let info = DebugLineInfo { directories: &DIRS, files: &FILES, functions: &functions };
        let bytes = with alloc = bump.alloc() { encode_debug_line_for_layout(&info, &placed, Platform::MacosArm64, START).unwrap() };
        let bytes = LinearGuard::new(bytes, move |v| v.drop_with(bump.alloc()));
        let table = decode_debug_line(&bytes, bump).unwrap();
        assert_eq!(table.lookup_address(START + 32).unwrap().line, 200);
        assert!(table.lookup_address(START + 40).is_none());
    }
}
