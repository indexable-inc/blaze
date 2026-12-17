//! Structural inspection and comparison of little-endian 64-bit executable images.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use crate::par::usize_to_u64;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use core::fmt;

#[path = "linker_diff_elf.rs"]
mod elf;
#[path = "linker_diff_macho.rs"]
mod macho;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryFormat {
    MachO64,
    Elf64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiffError {
    Allocation { field: &'static str, cause: blaze_own::AllocFailure },
    Integer { field: &'static str, cause: core::num::TryFromIntError },
    Encoding { field: &'static str, cause: core::str::Utf8Error },
    ExportTrieLeb(blaze_leb128::LebError),
    UnknownFormat,
    Malformed(&'static str),
    Unsupported(&'static str),
}

impl core::error::Error for DiffError {}

impl fmt::Display for DiffError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allocation { field, cause } => write!(out, "allocating {field}: {cause}"),
            Self::Integer { field, cause } => write!(out, "malformed {field}: {cause}"),
            Self::Encoding { field, cause } => write!(out, "malformed {field}: {cause}"),
            Self::ExportTrieLeb(cause) => write!(out, "malformed Mach-O export trie ULEB128: {cause}"),
            Self::UnknownFormat => out.write_str("unknown executable format"),
            Self::Malformed(field) => write!(out, "malformed {field}"),
            Self::Unsupported(field) => write!(out, "unsupported {field}"),
        }
    }
}

pub struct SectionInfo {
    pub name: String,
    pub flags: u64,
    pub align: u64,
    pub vaddr: u64,
    pub file_offset: u64,
    pub size: u64,
    pub content_blake3: [u8; 32],
}

impl DropWith<Alloc<'_>> for SectionInfo {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.name.drop_with(alloc);
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SymbolKind {
    Exported,
    Local,
    Imported,
}

pub struct SymbolInfo {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub kind: SymbolKind,
    pub section_index: u32,
}

impl DropWith<Alloc<'_>> for SymbolInfo {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.name.drop_with(alloc);
    }
}

pub struct RelocInfo {
    pub offset: u64,
    /// Mach-O binds pack the pointer format, weak-import bit, and library ordinal.
    pub kind: u32,
    pub symbol: String,
    pub addend: i64,
    pub is_bind: bool,
}

impl RelocInfo {
    fn value(&self) -> (u32, i64, &str, bool) {
        (self.kind, self.addend, self.symbol.as_str(), self.is_bind)
    }
}

impl DropWith<Alloc<'_>> for RelocInfo {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.symbol.drop_with(alloc);
    }
}

pub struct IntegrityInfo {
    pub uuid_or_build_id: Vec<u8>,
    pub code_signature_present: bool,
    pub code_signature_valid: bool,
    pub bad_signature_page: Option<u32>,
    pub build_id_present: bool,
}

impl DropWith<Alloc<'_>> for IntegrityInfo {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.uuid_or_build_id.drop_with(alloc);
    }
}

pub struct BinaryImage {
    pub format: BinaryFormat,
    pub machine: u32,
    pub entry: u64,
    pub dylibs: Vec<String>,
    pub sections: Vec<SectionInfo>,
    pub symbols: Vec<SymbolInfo>,
    pub relocs: Vec<RelocInfo>,
    pub integrity: IntegrityInfo,
}

impl DropWith<Alloc<'_>> for BinaryImage {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.dylibs.drop_with_alloc_elems(alloc);
        self.sections.drop_with_alloc_elems(alloc);
        self.symbols.drop_with_alloc_elems(alloc);
        self.relocs.drop_with_alloc_elems(alloc);
        self.integrity.drop_with(alloc);
    }
}

impl BinaryImage {
    pub fn has_section(&self, name: &str) -> bool {
        self.sections.iter().any(|section| {
            let full = section.name.as_str();
            full == name || (self.format == BinaryFormat::MachO64
                && full.rsplit_once(',').map_or(false, |(_, tail)| tail == name))
        })
    }

    pub fn has_cold_text_section(&self) -> bool {
        self.has_section("__text_cold") || self.has_section(".text.unlikely")
    }

    pub fn has_dylib_matching(&self, needle: &str) -> bool {
        self.dylibs.iter().any(|name| name.as_str().contains(needle))
    }

    pub fn find_symbol_containing(&self, needle: &str) -> Option<&str> {
        self.symbols.iter().map(|symbol| symbol.name.as_str()).find(|name| name.contains(needle))
    }

    pub fn enclosing_symbol_for_vaddr(&self, vaddr: u64) -> Option<&str> {
        self.symbols.iter().filter(|symbol| {
            symbol.kind != SymbolKind::Imported && !symbol.name.is_empty()
                && vaddr.checked_sub(symbol.addr).map_or(false, |delta| delta < symbol.size.max(1))
        }).max_by_key(|symbol| (symbol.addr, symbol.kind == SymbolKind::Exported))
            .map(|symbol| symbol.name.as_str())
    }
}

pub enum DiffItem {
    FormatMismatch,
    MachineMismatch { left: u32, right: u32 },
    EntryMismatch { left: u64, right: u64 },
    DylibAdded(String),
    DylibRemoved(String),
    SectionAdded(String),
    SectionRemoved(String),
    SectionMetadataMismatch { section: String },
    SectionRangeInvalid { section: String, left_invalid: bool, right_invalid: bool },
    SectionContentMismatch {
        section: String,
        /// Byte offset from the beginning of the section.
        first_diff_offset: u64,
        left_byte: Option<u8>,
        right_byte: Option<u8>,
        symbol: Option<String>,
    },
    SymbolAdded(String),
    SymbolRemoved(String),
    SymbolChanged { symbol: String },
    RelocAdded { offset: u64 },
    RelocRemoved { offset: u64 },
    RelocChanged {
        offset: u64,
        left_kind: u32,
        right_kind: u32,
        left_is_bind: bool,
        right_is_bind: bool,
        left_addend: i64,
        right_addend: i64,
        left_symbol: String,
        right_symbol: String,
    },
    UuidOrBuildIdMismatch,
    CodeSignatureMismatch,
    /// Bytes changed without changing any of the decoded structures.
    FileContentMismatch { first_diff_offset: u64 },
}

impl DropWith<Alloc<'_>> for DiffItem {
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::DylibAdded(name) | Self::DylibRemoved(name) | Self::SectionAdded(name)
            | Self::SectionRemoved(name) | Self::SectionMetadataMismatch { section: name }
            | Self::SectionRangeInvalid { section: name, .. }
            | Self::SymbolAdded(name) | Self::SymbolRemoved(name) | Self::SymbolChanged { symbol: name } => {
                name.drop_with(alloc);
            }
            Self::SectionContentMismatch { section, symbol, .. } => {
                section.drop_with(alloc);
                if let Some(name) = symbol {
                    name.drop_with(alloc);
                }
            }
            Self::RelocChanged { left_symbol, right_symbol, .. } => {
                left_symbol.drop_with(alloc);
                right_symbol.drop_with(alloc);
            }
            Self::FormatMismatch | Self::MachineMismatch { .. } | Self::EntryMismatch { .. }
            | Self::RelocAdded { .. } | Self::RelocRemoved { .. } | Self::UuidOrBuildIdMismatch
            | Self::CodeSignatureMismatch | Self::FileContentMismatch { .. } => {}
        }
    }
}

pub struct DiffReport {
    pub identical: bool,
    pub format_left: BinaryFormat,
    pub format_right: BinaryFormat,
    pub items: Vec<DiffItem>,
}

impl DropWith<Alloc<'_>> for DiffReport {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.items.drop_with_alloc_elems(alloc);
    }
}

impl DiffReport {
    pub fn format_summary(&self, out: &mut dyn fmt::Write) -> fmt::Result {
        if self.identical {
            return writeln!(out, "{:?} images are identical", self.format_left);
        }
        writeln!(out, "{:?} vs {:?} ({} differences)", self.format_left, self.format_right, self.items.len())?;
        for item in self.items.iter() {
            match item {
                DiffItem::FormatMismatch => writeln!(out, "binary format changed"),
                DiffItem::MachineMismatch { left, right } => writeln!(out, "machine {left:#x} -> {right:#x}"),
                DiffItem::EntryMismatch { left, right } => writeln!(out, "entry {left:#x} -> {right:#x}"),
                DiffItem::DylibAdded(name) => writeln!(out, "library added: {}", name.as_str()),
                DiffItem::DylibRemoved(name) => writeln!(out, "library removed: {}", name.as_str()),
                DiffItem::SectionAdded(name) => writeln!(out, "section added: {}", name.as_str()),
                DiffItem::SectionRemoved(name) => writeln!(out, "section removed: {}", name.as_str()),
                DiffItem::SectionMetadataMismatch { section } => {
                    writeln!(out, "section metadata changed: {}", section.as_str())
                }
                DiffItem::SectionRangeInvalid { section, left_invalid, right_invalid } => {
                    let side = match (left_invalid, right_invalid) {
                        (true, true) => "both files",
                        (true, false) => "the left file",
                        (false, true) | (false, false) => "the right file",
                    };
                    writeln!(out, "section {} is out of bounds in {side}", section.as_str())
                }
                DiffItem::SectionContentMismatch { section, first_diff_offset, left_byte, right_byte, symbol } => {
                    write!(out, "section {} at +{first_diff_offset:#x}", section.as_str())?;
                    if let Some(name) = symbol {
                        write!(out, " ({})", name.as_str())?;
                    }
                    writeln!(out, ": {left_byte:02x?} -> {right_byte:02x?}")
                }
                DiffItem::SymbolAdded(name) => writeln!(out, "symbol added: {}", name.as_str()),
                DiffItem::SymbolRemoved(name) => writeln!(out, "symbol removed: {}", name.as_str()),
                DiffItem::SymbolChanged { symbol } => writeln!(out, "symbol changed: {}", symbol.as_str()),
                DiffItem::RelocAdded { offset } => writeln!(out, "relocation added at {offset:#x}"),
                DiffItem::RelocRemoved { offset } => writeln!(out, "relocation removed at {offset:#x}"),
                DiffItem::RelocChanged {
                    offset, left_kind, right_kind, left_addend, right_addend, left_symbol, right_symbol,
                    left_is_bind, right_is_bind,
                } => {
                    let left_mode = if *left_is_bind { "bind" } else { "rebase" };
                    let right_mode = if *right_is_bind { "bind" } else { "rebase" };
                    writeln!(
                        out, "relocation at {offset:#x}: {left_mode} kind {left_kind:#x} addend {left_addend} symbol {:?} -> {right_mode} kind {right_kind:#x} addend {right_addend} symbol {:?}",
                        left_symbol.as_str(), right_symbol.as_str()
                    )
                }
                DiffItem::UuidOrBuildIdMismatch => writeln!(out, "UUID or build ID changed"),
                DiffItem::CodeSignatureMismatch => writeln!(out, "code signature status changed"),
                DiffItem::FileContentMismatch { first_diff_offset } => {
                    writeln!(out, "file bytes changed at {first_diff_offset:#x}")
                }
            }?;
        }
        Ok(())
    }
}

pub fn parse_binary(bytes: &[u8], alloc: Alloc<'_>) -> Result<BinaryImage, DiffError> {
    let format = match bytes.get(..4) {
        Some(b"\xcf\xfa\xed\xfe") => BinaryFormat::MachO64,
        Some(b"\x7fELF") => BinaryFormat::Elf64,
        Some(_) | None => return Err(DiffError::UnknownFormat),
    };
    let mut image = LinearGuard::new(BinaryImage {
        format,
        machine: 0,
        entry: 0,
        dylibs: Vec::new(),
        sections: Vec::new(),
        symbols: Vec::new(),
        relocs: Vec::new(),
        integrity: IntegrityInfo {
            uuid_or_build_id: Vec::new(),
            code_signature_present: false,
            code_signature_valid: false,
            bad_signature_page: None,
            build_id_present: false,
        },
    }, move |image| image.drop_with(alloc));
    with alloc = alloc {
        match format {
            BinaryFormat::MachO64 => macho::parse(bytes, &mut image)?,
            BinaryFormat::Elf64 => elf::parse(bytes, &mut image)?,
        }
    }
    Ok(LinearGuard::dismiss(image))
}

pub fn diff_binaries(left: &[u8], right: &[u8], alloc: Alloc<'_>) -> Result<DiffReport, DiffError> {
    let left_image = LinearGuard::new(parse_binary(left, alloc)?, move |image| image.drop_with(alloc));
    if left == right {
        return Ok(DiffReport {
            identical: true,
            format_left: left_image.format,
            format_right: left_image.format,
            items: Vec::new(),
        });
    }
    let right_image = LinearGuard::new(parse_binary(right, alloc)?, move |image| image.drop_with(alloc));
    Ok(diff_images(&left_image, left, &right_image, right, alloc))
}

pub fn diff_images(
    left: &BinaryImage,
    left_bytes: &[u8],
    right: &BinaryImage,
    right_bytes: &[u8],
    alloc: Alloc<'_>,
) -> DiffReport {
    let mut items = Vec::new();
    with alloc = alloc {
        if left.format != right.format {
            items.push(DiffItem::FormatMismatch);
        }
        if left.machine != right.machine {
            items.push(DiffItem::MachineMismatch { left: left.machine, right: right.machine });
        }
        if left.entry != right.entry {
            items.push(DiffItem::EntryMismatch { left: left.entry, right: right.entry });
        }
        for (source, other, added) in [(left, right, false), (right, left, true)] {
            let mut names = blaze_hash::cap::Set::<&str>::with_capacity(other.dylibs.len());
            for name in other.dylibs.iter() {
                names.insert(name.as_str());
            }
            for name in source.dylibs.iter().filter(|name| !names.contains(&name.as_str())) {
                let name = String::from_str(name.as_str());
                items.push(if added { DiffItem::DylibAdded(name) } else { DiffItem::DylibRemoved(name) });
            }
            names.free();
        }
        diff_sections(left, left_bytes, right, right_bytes, &mut items);
        diff_symbols(&left.symbols, &right.symbols, &mut items);
        diff_relocs(&left.relocs, &right.relocs, &mut items);
        let a = &left.integrity;
        let b = &right.integrity;
        if a.uuid_or_build_id.as_slice() != b.uuid_or_build_id.as_slice() || a.build_id_present != b.build_id_present {
            items.push(DiffItem::UuidOrBuildIdMismatch);
        }
        if (a.code_signature_present, a.code_signature_valid, a.bad_signature_page)
            != (b.code_signature_present, b.code_signature_valid, b.bad_signature_page)
        {
            items.push(DiffItem::CodeSignatureMismatch);
        }
        if items.is_empty() && left_bytes != right_bytes {
            items.push(DiffItem::FileContentMismatch {
                first_diff_offset: usize_to_u64(first_diff(left_bytes, right_bytes)),
            });
        }
    }
    DiffReport { identical: items.is_empty(), format_left: left.format, format_right: right.format, items }
}

fn first_diff(left: &[u8], right: &[u8]) -> usize {
    left.iter().zip(right).position(|(a, b)| a != b).unwrap_or(left.len().min(right.len()))
}

fn section_bytes<'a>(section: &SectionInfo, bytes: &'a [u8]) -> Result<&'a [u8], DiffError> {
    if section.content_blake3 == [0; 32] {
        Ok(&[])
    } else {
        range(bytes, section.file_offset, section.size, "section contents")
    }
}

enum Pair<'a, T> {
    Left(&'a T),
    Right(&'a T),
    Both(&'a T, &'a T),
}

fn compare_by_key<'a, T, K: Copy + Ord, V: Ord>(
    left: &'a [T],
    right: &'a [T],
    key: impl Fn(&'a T) -> K,
    value: impl Fn(&'a T) -> V,
    mut compare: impl FnMut(Pair<'a, T>),
) using alloc: Alloc<'_> {
    // Each existing row contributes exactly one key. Retain its original
    // position as the tie-breaker and its reference for the merge.
    let mut left_keys = LinearGuard::new(Vec::with_capacity(left.len()), move |v| v.drop_with(alloc));
    let mut right_keys = LinearGuard::new(Vec::with_capacity(right.len()), move |v| v.drop_with(alloc));
    for (index, item) in left.iter().enumerate() {
        left_keys.push(((key(item), value(item), index), item));
    }
    for (index, item) in right.iter().enumerate() {
        right_keys.push(((key(item), value(item), index), item));
    }
    left_keys.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0));
    right_keys.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let mut left_sorted = left_keys.iter().map(|((k, _, _), row)| (*k, *row));
    let mut right_sorted = right_keys.iter().map(|((k, _, _), row)| (*k, *row));
    let mut l = left_sorted.next();
    let mut r = right_sorted.next();
    loop {
        let pair = match (l, r) {
            (Some((a, left)), Some((b, right))) if a == b => {
                l = left_sorted.next();
                r = right_sorted.next();
                Pair::Both(left, right)
            }
            (Some((a, left)), Some((b, _))) if a < b => {
                l = left_sorted.next();
                Pair::Left(left)
            }
            (Some((_, left)), None) => {
                l = left_sorted.next();
                Pair::Left(left)
            }
            (Some(_) | None, Some((_, right))) => {
                r = right_sorted.next();
                Pair::Right(right)
            }
            (None, None) => break,
        };
        compare(pair);
    }
}

// Sweep in enclosing_symbol_for_vaddr priority order. A later start shadows
// earlier symbols until it ends, even when their ranges overlap.
fn symbol_spans<'a>(
    symbols: &'a [SymbolInfo], spans: &mut Vec<(u64, u64, &'a SymbolInfo)>,
) using alloc: Alloc<'_> {
    let mut starts = Vec::new();
    for (index, symbol) in symbols.iter().enumerate() {
        if symbol.kind != SymbolKind::Imported && !symbol.name.is_empty() {
            starts.push(((symbol.addr, symbol.kind == SymbolKind::Exported, index), symbol));
        }
    }
    starts.as_mut_slice().sort_unstable_by_key(|entry| entry.0);
    let mut stack = Vec::<(u64, &SymbolInfo)>::new();
    let mut cursor = 0;
    for &((start, _, _), symbol) in starts.iter() {
        while let Some(&(last, owner)) = stack.last() {
            if cursor < start && cursor <= last {
                let end = last.min(start - 1);
                spans.push((cursor, end, owner));
                cursor = end + 1;
            }
            if last >= start {
                break;
            }
            stack.pop();
        }
        cursor = start;
        stack.push((start.saturating_add(symbol.size.saturating_sub(1)), symbol));
    }
    while let Some((last, owner)) = stack.pop() {
        if cursor <= last {
            spans.push((cursor, last, owner));
            let Some(next) = last.checked_add(1) else { break };
            cursor = next;
        }
    }
    starts.free();
    stack.free();
}

fn diff_sections(
    left: &BinaryImage, left_bytes: &[u8], right: &BinaryImage, right_bytes: &[u8],
    items: &mut Vec<DiffItem>,
) using alloc: Alloc<'_> {
    // Defer both sweeps until the first mismatch. Only borrowed inputs are optional.
    let mut pending = Some((left.symbols.as_slice(), right.symbols.as_slice()));
    let mut left_spans = Vec::new();
    let mut right_spans = Vec::new();
    fn lookup<'a>(spans: &[(u64, u64, &'a SymbolInfo)], addr: u64) -> Option<&'a str> {
        let at = spans.partition_point(|&(_, end, _)| end < addr);
        let &(start, _, owner) = spans.get(at)?;
        (start <= addr).then(|| owner.name.as_str())
    }
    compare_by_key(&left.sections, &right.sections, |section| section.name.as_str(), |_| (), |pair| {
        let (a, b) = match pair {
            Pair::Both(a, b) => (a, b),
            Pair::Left(a) => {
                items.push(DiffItem::SectionRemoved(String::from_str(a.name.as_str())));
                return;
            }
            Pair::Right(b) => {
                items.push(DiffItem::SectionAdded(String::from_str(b.name.as_str())));
                return;
            }
        };
        let name = a.name.as_str();
        if (a.flags, a.align, a.vaddr, a.file_offset, a.size) != (b.flags, b.align, b.vaddr, b.file_offset, b.size) {
            items.push(DiffItem::SectionMetadataMismatch { section: String::from_str(name) });
        }
        let a_bytes = section_bytes(a, left_bytes);
        let b_bytes = section_bytes(b, right_bytes);
        let (Ok(a_bytes), Ok(b_bytes)) = (a_bytes, b_bytes) else {
            items.push(DiffItem::SectionRangeInvalid {
                section: String::from_str(name),
                left_invalid: a_bytes.is_err(),
                right_invalid: b_bytes.is_err(),
            });
            return;
        };
        if a.content_blake3 != b.content_blake3 && a_bytes != b_bytes {
            let offset = first_diff(a_bytes, b_bytes);
            let first_diff_offset = usize_to_u64(offset);
            if let Some((left, right)) = pending.take() {
                symbol_spans(left, &mut left_spans);
                symbol_spans(right, &mut right_spans);
            }
            let left_symbol = || a.vaddr.checked_add(first_diff_offset).and_then(|addr| lookup(&left_spans, addr));
            let right_symbol = || b.vaddr.checked_add(first_diff_offset).and_then(|addr| lookup(&right_spans, addr));
            let symbol = if offset >= a_bytes.len() {
                right_symbol().or_else(left_symbol)
            } else {
                left_symbol().or_else(right_symbol)
            };
            items.push(DiffItem::SectionContentMismatch {
                section: String::from_str(name),
                first_diff_offset,
                left_byte: a_bytes.get(offset).copied(),
                right_byte: b_bytes.get(offset).copied(),
                symbol: symbol.map(|name| String::from_str(name)),
            });
        }
    });
    left_spans.free();
    right_spans.free();
}

fn diff_symbols(left: &[SymbolInfo], right: &[SymbolInfo], items: &mut Vec<DiffItem>) using alloc: Alloc<'_> {
    fn value(symbol: &SymbolInfo) -> (u64, u64, SymbolKind, u32) {
        (symbol.addr, symbol.size, symbol.kind, symbol.section_index)
    }
    compare_by_key(left, right, |symbol| symbol.name.as_str(), value, |pair| match pair {
        Pair::Both(a, b) if value(a) != value(b) => {
            items.push(DiffItem::SymbolChanged { symbol: String::from_str(a.name.as_str()) });
        }
        Pair::Left(a) => items.push(DiffItem::SymbolRemoved(String::from_str(a.name.as_str()))),
        Pair::Right(b) => {
            items.push(DiffItem::SymbolAdded(String::from_str(b.name.as_str())));
        }
        Pair::Both(_, _) => {}
    });
}

fn diff_relocs(left: &[RelocInfo], right: &[RelocInfo], items: &mut Vec<DiffItem>) using alloc: Alloc<'_> {
    compare_by_key(left, right, |reloc| reloc.offset, RelocInfo::value, |pair| match pair {
        Pair::Both(a, b) if a.value() != b.value() => {
            items.push(DiffItem::RelocChanged {
                offset: a.offset,
                left_kind: a.kind,
                right_kind: b.kind,
                left_is_bind: a.is_bind,
                right_is_bind: b.is_bind,
                left_addend: a.addend,
                right_addend: b.addend,
                left_symbol: String::from_str(a.symbol.as_str()),
                right_symbol: String::from_str(b.symbol.as_str()),
            });
        }
        Pair::Left(a) => items.push(DiffItem::RelocRemoved { offset: a.offset }),
        Pair::Right(b) => items.push(DiffItem::RelocAdded { offset: b.offset }),
        Pair::Both(_, _) => {}
    });
}

// One long string-table suffix can be referenced by every symbol or relocation.
// Allow sharing, but bound the total expanded bytes before copying them.
struct NameBudget(usize);

impl NameBudget {
    fn new(file: &[u8]) -> Self {
        Self(file.len().saturating_mul(16))
    }

    fn charge(&mut self, len: usize) -> Result<(), DiffError> {
        self.0 = self.0.checked_sub(len).ok_or(DiffError::Unsupported("expanded name bytes"))?;
        Ok(())
    }

    // Dense pointer tables can bind the same mangled import every eight bytes.
    // Keep this allowance local so short names cannot subsidize a long suffix.
    fn charge_relocation(&mut self, len: usize) -> Result<(), DiffError> {
        self.charge(len.saturating_sub(256))
    }
}

/// In-place heapsort keeps every linear value initialized, even during swaps.
pub(crate) fn sort_linear_by<T, F: FnMut(&T, &T) -> core::cmp::Ordering>(
    #[blaze::consumes] items: &mut Vec<T>,
    mut cmp: F,
) {
    let mut sift_down = |heap: &mut [T], mut root: usize| {
        // Only internal nodes have children, so the left index is in bounds.
        while root < heap.len() / 2 {
            let left = 2 * root + 1;
            let Some((parents, children)) = crate::bytes::split_mut(heap, left) else { break };
            let Some(parent) = parents.get_mut(root) else { break };
            let [first, rest @ ..] = children else { break };
            let (next, child) = match rest.first_mut() {
                Some(second) if cmp(first, second).is_lt() => (left + 1, second),
                Some(_) | None => (left, first),
            };
            if !cmp(parent, child).is_lt() {
                break;
            }
            blaze_own::swap_linear(parent, child);
            root = next;
        }
    };

    let mut heap = items.as_mut_slice();
    for root in (0..heap.len() / 2).rev() {
        sift_down(heap, root);
    }
    while let Some((last, prefix)) = heap.split_last_mut() {
        let Some(first) = prefix.first_mut() else { break };
        blaze_own::swap_linear(first, last);
        heap = prefix;
        sift_down(heap, 0);
    }
}

// Nonempty half-open intervals, sorted separately for file and VM space.
fn disjoint(spans: &mut [(bool, u64, u64)], field: &'static str) -> Result<(), DiffError> {
    spans.sort_unstable();
    if spans.iter().zip(spans.iter().skip(1)).any(|(prev, next)| {
        prev.0 == next.0 && prev.2 > next.1
    }) {
        return Err(DiffError::Malformed(field));
    }
    Ok(())
}

fn range<'a>(bytes: &'a [u8], offset: u64, len: u64, field: &'static str) -> Result<&'a [u8], DiffError> {
    let start = usize::try_from(offset).map_err(|cause| DiffError::Integer { field, cause })?;
    let end = offset.checked_add(len).ok_or(DiffError::Malformed(field))?;
    let end = usize::try_from(end).map_err(|cause| DiffError::Integer { field, cause })?;
    bytes.get(start..end).ok_or(DiffError::Malformed(field))
}

fn tail<'a>(bytes: &'a [u8], offset: u64, field: &'static str) -> Result<&'a [u8], DiffError> {
    let start = usize::try_from(offset).map_err(|cause| DiffError::Integer { field, cause })?;
    bytes.get(start..).ok_or(DiffError::Malformed(field))
}

fn zstr(bytes: &[u8]) -> Result<&str, DiffError> {
    let end = bytes.iter().position(|&b| b == 0).ok_or(DiffError::Malformed("string terminator"))?;
    let name = bytes.get(..end).ok_or(DiffError::Malformed("string bounds"))?;
    core::str::from_utf8(name)
        .map_err(|cause| DiffError::Encoding { field: "string encoding", cause })
}

#[cfg(test)]
mod tests {
    use super::{BinaryFormat, DiffItem, diff_binaries, diff_images, parse_binary, usize_to_u64};
    use crate::plant::{NoPlant, Plant, Planted};
    use crate::tests::{functions, program, tiny};
    use crate::{Data, DataPlace, DataWord, Platform, TestResult};
    use blaze_code::record::{Space, Symbol, Target};
    use blaze_own::{DropWith, FixedString, LinearGuard, cap::Vec};

    const PLATFORMS: [(Platform, BinaryFormat, &str); 2] = [
        (Platform::MacosArm64, BinaryFormat::MachO64, "__text"),
        (Platform::LinuxArm64, BinaryFormat::Elf64, ".comment"),
    ];

    fn fixture(platform: Platform) -> TestResult<LinearGuard<Vec<u8>, fn(Vec<u8>)>> {
        fixture_with_plant(platform, NoPlant)
    }

    fn fixture_with_plant(platform: Platform, plant: impl Planted<Plant>) -> TestResult<LinearGuard<Vec<u8>, fn(Vec<u8>)>> {
        fn release(#[blaze::consumes] bytes: Vec<u8>) {
            bytes.drop_with(blaze_own::testing::heap().alloc());
        }
        let (main, second) = tiny();
        let functions = functions(main.as_slice(), second.as_slice());
        let words = [DataWord {
            at: 0,
            target: Some(Target { space: Space::Func, symbol: Symbol::of_name("main") }),
            addend: 0,
        }];
        let data = [Data {
            target: Target { space: Space::Static, symbol: Symbol::of_name("DIFF_POINTER") },
            bytes: &[0; 8],
            align: 8,
            words: &words,
            outside: &[],
            place: DataPlace::ReadOnly,
        }];
        let names = [(Symbol::of_name("main"), "main"), (Symbol::of_name("second"), "second")];
        let mut input = program(&functions, &data, None);
        input.symbol_names = &names;
        let release_bytes: fn(Vec<u8>) = release;
        let mut bytes = LinearGuard::new(Vec::new(), release_bytes);
        with alloc = blaze_own::testing::heap().alloc() {
            crate::export::export_with_plant(&input, platform, &mut bytes, plant)?;
        }
        Ok(bytes)
    }

    #[test]
    fn stripped_elf_recovers_load_segments_and_dynamic_records() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = fixture(Platform::LinuxArm64)?;
        bytes[40..48].fill(0); // e_shoff
        bytes[60..64].fill(0); // e_shnum and e_shstrndx
        let image = LinearGuard::new(parse_binary(&bytes, alloc)?, move |image| image.drop_with(alloc));
        assert!(image.has_section("PT_LOAD#0"));
        assert!(image.has_dylib_matching("libc"));
        assert!(image.find_symbol_containing("__libc_start_main").is_some());
        assert!(image.relocs.iter().any(|reloc| reloc.symbol.as_str() == "__libc_start_main"));
        let diff = LinearGuard::new(diff_binaries(&bytes, &bytes, alloc)?, move |diff| diff.drop_with(alloc));
        assert!(diff.identical && diff.items.is_empty());
        Ok(())
    }

    #[test]
    fn exported_images_parse_and_self_diff() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        for (platform, format, text) in PLATFORMS {
            let bytes = fixture(platform)?;
            let image = LinearGuard::new(parse_binary(&bytes, alloc)?, move |image| image.drop_with(alloc));
            assert_eq!(image.format, format);
            assert!(image.has_section(text));
            assert_ne!(image.entry, 0);
            assert_eq!(image.integrity.uuid_or_build_id.len(), 16);
            assert!(image.relocs.iter().any(|reloc| !reloc.is_bind));
            match format {
                BinaryFormat::MachO64 => {
                    assert!(image.integrity.code_signature_valid);
                    assert!(image.has_dylib_matching("libSystem"));
                }
                BinaryFormat::Elf64 => {
                    assert!(image.integrity.build_id_present);
                    assert!(image.has_dylib_matching("libc"));
                }
            }
            let diff = LinearGuard::new(diff_binaries(&bytes, &bytes, alloc)?, move |diff| diff.drop_with(alloc));
            assert!(diff.identical && diff.items.is_empty());
            let diff = LinearGuard::new(diff_images(&image, &bytes, &image, &bytes, alloc), move |diff| diff.drop_with(alloc));
            assert!(diff.identical && diff.items.is_empty());
        }
        Ok(())
    }

    #[test]
    fn section_content_diff_pinpoints_the_byte_and_symbol() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let clean = fixture(Platform::MacosArm64)?;
        let mut changed = fixture(Platform::MacosArm64)?;
        let image = LinearGuard::new(parse_binary(&clean, alloc)?, move |image| image.drop_with(alloc));
        let section = image.sections.iter().find(|section| section.name.as_str() == "__TEXT,__text").ok_or("missing text section")?;
        let symbol = image.symbols.iter().find(|symbol| {
            symbol.name.as_str().contains("main")
                && symbol.addr >= section.vaddr
                && symbol.addr - section.vaddr < section.size
        }).ok_or("missing main symbol")?;
        let offset = symbol.addr - section.vaddr;
        let at = usize::try_from(section.file_offset + offset)?;
        let before = changed[at];
        changed[at] ^= 1;
        let diff = LinearGuard::new(diff_binaries(&clean, &changed, alloc)?, move |diff| diff.drop_with(alloc));
        assert!(!diff.identical);
        assert!(diff.items.iter().any(|item| matches!(item,
            DiffItem::SectionContentMismatch { section: name, first_diff_offset, left_byte, right_byte, symbol: Some(found) }
            if name.as_str() == section.name.as_str()
                && *first_diff_offset == offset
                && *left_byte == Some(before)
                && *right_byte == Some(before ^ 1)
                && found.as_str() == symbol.name.as_str()
        )));
        Ok(())
    }

    #[test]
    fn elf_diff_images_pinpoints_text_in_load_segment() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let clean = fixture(Platform::LinuxArm64)?;
        let copy = with alloc = alloc { clean.clone_in() };
        let mut changed = LinearGuard::new(copy, move |v| v.drop_with(alloc));
        let left = LinearGuard::new(parse_binary(&clean, alloc)?, move |image| image.drop_with(alloc));
        let right = LinearGuard::new(parse_binary(&changed, alloc)?, move |image| image.drop_with(alloc));
        let equal = LinearGuard::new(diff_images(&left, &clean, &right, &changed, alloc), move |diff| diff.drop_with(alloc));
        assert!(equal.identical && equal.items.is_empty());

        let section = left.sections.iter().find(|section| section.name.as_str() == "PT_LOAD#0").ok_or("missing text section")?;
        let offset = left.entry.checked_sub(section.vaddr).ok_or("entry precedes text")?;
        assert!(offset < section.size);
        let at = usize::try_from(section.file_offset + offset)?;
        let before = changed[at];
        changed[at] ^= 1;
        let right = LinearGuard::new(parse_binary(&changed, alloc)?, move |image| image.drop_with(alloc));
        let diff = LinearGuard::new(diff_images(&left, &clean, &right, &changed, alloc), move |diff| diff.drop_with(alloc));
        assert!(!diff.identical);
        assert!(matches!(diff.items.as_slice(),
            [DiffItem::SectionContentMismatch { section, first_diff_offset, left_byte, right_byte, .. }]
            if section.as_str() == "PT_LOAD#0"
                && *first_diff_offset == offset
                && *left_byte == Some(before)
                && *right_byte == Some(before ^ 1)
        ));
        Ok(())
    }

    #[test]
    fn macho_inline_bind_addend_is_unsigned() {
        let word = (1u64 << 63) | (0x80 << 24);
        assert_eq!(super::macho::bind_addend(word, 0), Ok(128));
        assert_eq!(super::macho::bind_addend(word, -8), Ok(120));
    }

    /// The invariant: a changed loader rebase addend is attributed to its original relocation slot.
    #[test]
    fn the_oracle_catches_corrupt_reloc_addend() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        for (platform, _, _) in PLATFORMS {
            let clean = fixture(platform)?;
            let corrupt = fixture_with_plant(platform, Plant::CorruptRelocAddend)?;
            let image = LinearGuard::new(parse_binary(&clean, alloc)?, move |image| image.drop_with(alloc));
            let diff = LinearGuard::new(diff_binaries(&clean, &corrupt, alloc)?, move |diff| diff.drop_with(alloc));
            assert!(!diff.identical);
            let mut changes = diff.items.iter().filter_map(|item| {
                if let DiffItem::RelocChanged { offset, left_kind, right_kind, left_addend, right_addend, .. } = item {
                    Some((*offset, *left_kind, *right_kind, *left_addend, *right_addend))
                } else {
                    None
                }
            });
            let (offset, left_kind, right_kind, left_addend, right_addend) = changes.next().ok_or("missing changed relocation")?;
            assert!(changes.next().is_none());
            assert_eq!(left_kind, right_kind);
            assert_eq!(right_addend, left_addend + 8);
            assert!(image.relocs.iter().any(|reloc| {
                reloc.offset == offset && reloc.addend == left_addend && !reloc.is_bind
            }));
            let mut summary = FixedString::<4096>::new();
            diff.format_summary(&mut summary)?;
            assert!(summary.as_str().contains("rebase kind"));
        }
        Ok(())
    }

    #[test]
    fn the_oracle_catches_signing_before_the_last_fixup() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let clean = fixture(Platform::MacosArm64)?;
        let corrupt = fixture_with_plant(Platform::MacosArm64, Plant::SignBeforeLastFixup)?;
        let image = LinearGuard::new(parse_binary(&corrupt, alloc)?, move |image| image.drop_with(alloc));
        assert!(image.integrity.code_signature_present);
        assert!(!image.integrity.code_signature_valid);
        assert!(image.integrity.bad_signature_page.is_some());
        let diff = LinearGuard::new(diff_binaries(&clean, &corrupt, alloc)?, move |diff| diff.drop_with(alloc));
        assert!(!diff.identical);
        assert!(diff.items.iter().any(|item| matches!(item, DiffItem::CodeSignatureMismatch)));
        Ok(())
    }

    #[test]
    fn elf_load_extents_and_alignment_are_checked_before_hashing() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = [0u8; 176];
        bytes[..6].copy_from_slice(b"\x7fELF\x02\x01");
        bytes[32] = 64;
        bytes[54] = 56;
        bytes[56] = 2;
        for row in [64, 120] {
            bytes[row] = 1;
            bytes[row + 40] = 8;
        }
        let parse = |file: &[u8]| parse_binary(file, alloc).map(|image| image.drop_with(alloc));
        assert_eq!(parse(&bytes), Err(super::DiffError::Malformed("overlapping ELF loads")));
        bytes[120 + 16] = 8;
        assert_eq!(parse(&bytes), Ok(())); // touching ranges, p_align == 0
        bytes[120 + 48] = 3;
        assert_eq!(parse(&bytes), Err(super::DiffError::Malformed("ELF load alignment or size")));
    }

    // Four section headers, two symbols, strings, then 128 RELA entries.
    const ELF_SYMBOLS: usize = 64 + 4 * 64;
    const ELF_STRINGS: usize = ELF_SYMBOLS + 48;
    const ELF_RELA: usize = ELF_STRINGS + 1024;
    const MACHO_STRINGS: usize = 56 + 64 * 16;

    #[test]
    fn dense_elf_relocations_can_share_a_long_import_within_budget() {
        use crate::bytes::set64;
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = [0u8; ELF_RELA + 128 * 24];
        bytes[..6].copy_from_slice(b"\x7fELF\x02\x01");
        bytes[16] = 1;
        bytes[40] = 64;
        bytes[58] = 64;
        bytes[60] = 4;
        for (row, kind, offset, size, link) in [
            (128, 2, ELF_SYMBOLS, 48, 2),
            (192, 3, ELF_STRINGS, 1024, 0),
            (256, 4, ELF_RELA, 128 * 24, 1),
        ] {
            bytes[row + 4] = kind;
            set64(&mut bytes, row + 24, usize_to_u64(offset));
            set64(&mut bytes, row + 32, size);
            bytes[row + 40] = link;
            if link != 0 {
                bytes[row + 56] = 24;
            }
        }
        bytes[ELF_SYMBOLS + 24] = 1;
        for (i, row) in bytes[ELF_RELA..].chunks_exact_mut(24).enumerate() {
            set64(row, 0, usize_to_u64(i) * 8);
            row[12] = 1;
        }
        let parse = |file: &[u8]| parse_binary(file, alloc).map(|image| {
            let count = image.relocs.len();
            image.drop_with(alloc);
            count
        });
        bytes[ELF_STRINGS + 1..ELF_STRINGS + 601].fill(b'a');
        assert_eq!(parse(&bytes), Ok(128));
        bytes[ELF_STRINGS + 601..ELF_RELA - 1].fill(b'a');
        assert_eq!(parse(&bytes), Err(super::DiffError::Unsupported("expanded name bytes")));
    }

    #[test]
    fn repeated_macho_symbol_names_have_a_bounded_expansion() -> Result<(), core::num::TryFromIntError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = [0u8; MACHO_STRINGS + 1024];
        bytes[..4].copy_from_slice(b"\xcf\xfa\xed\xfe");
        bytes[16] = 1;
        bytes[20] = 24;
        bytes[32] = 2;
        bytes[36] = 24;
        bytes[40] = 56;
        bytes[44] = 64;
        bytes[48..52].copy_from_slice(&u32::try_from(MACHO_STRINGS)?.to_le_bytes());
        bytes[52..56].copy_from_slice(&1024u32.to_le_bytes());
        for row in bytes[56..MACHO_STRINGS].chunks_exact_mut(16) {
            row[0] = 1;
        }
        bytes[MACHO_STRINGS + 1..MACHO_STRINGS + 1023].fill(b'a');
        let result = parse_binary(&bytes, alloc).map(|image| image.drop_with(alloc));
        assert_eq!(result, Err(super::DiffError::Unsupported("expanded name bytes")));
        Ok(())
    }

    #[test]
    fn defined_macho_symbol_requires_an_existing_section() {
        let alloc = blaze_own::testing::heap().alloc();
        // One LC_SYMTAB, one N_SECT symbol named "a", and no segment commands.
        let mut bytes = [0u8; 75];
        bytes[..4].copy_from_slice(b"\xcf\xfa\xed\xfe");
        bytes[16] = 1;
        bytes[20] = 24;
        bytes[32] = 2;
        bytes[36] = 24;
        bytes[40] = 56;
        bytes[44] = 1;
        bytes[48] = 72;
        bytes[52] = 3;
        bytes[56] = 1;
        bytes[60] = 0x0e;
        bytes[61] = 1;
        bytes[73] = b'a';
        let result = parse_binary(&bytes, alloc).map(|image| image.drop_with(alloc));
        assert_eq!(result, Err(super::DiffError::Malformed("Mach-O symbol section")));
    }

    #[test]
    fn malformed_signature_blob_is_reported_as_invalid() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = fixture(Platform::MacosArm64)?;
        let count = crate::bytes::get32(&bytes, 16);
        let mut command = 32;
        for _ in 0..count {
            if crate::bytes::get32(&bytes, command) == 0x1d {
                let signature = usize::try_from(crate::bytes::get32(&bytes, command + 8))?;
                for field in [4, crate::sign::BLOB_HEADER + 56] {
                    bytes[signature + field] ^= 1;
                    let image = LinearGuard::new(parse_binary(&bytes, alloc)?, move |image| image.drop_with(alloc));
                    assert!(image.integrity.code_signature_present);
                    assert!(!image.integrity.code_signature_valid);
                    bytes[signature + field] ^= 1;
                }
                return Ok(());
            }
            command += usize::try_from(crate::bytes::get32(&bytes, command + 4))?;
        }
        panic!("export has no code signature command");
    }
}
