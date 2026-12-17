//! Mach-O load commands, symbol sources, chained relocations, and signature inspection.

use super::{
    BinaryImage, DiffError, NameBudget, RelocInfo, SectionInfo, SymbolInfo, SymbolKind,
    disjoint, range, sort_linear_by, tail, zstr,
};
use crate::bytes::{rd_u16, rd_u32, rd_u64};
use crate::par::usize_to_u64;
use crate::macho::{LC_CODE_SIGNATURE, LC_DYLD_CHAINED_FIXUPS, LC_LOAD_DYLIB, LC_MAIN, LC_SEGMENT_64, LC_SYMTAB, LC_UUID};
use crate::macho_format::LC_DYLD_EXPORTS_TRIE;
use crate::sign;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

const LC_LOAD_WEAK_DYLIB: u32 = 0x8000_0018;
const LC_REEXPORT_DYLIB: u32 = 0x8000_001F;
const LC_LAZY_LOAD_DYLIB: u32 = 0x20;
const LC_LOAD_UPWARD_DYLIB: u32 = 0x8000_0023;
const PTR_64: u16 = 2;
const PTR_64_OFFSET: u16 = 6;

#[derive(Clone, Copy)]
struct Segment {
    vaddr: u64,
    file_offset: u64,
    file_size: u64,
    linkedit: bool,
}

pub(super) fn parse(file: &[u8], image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let header = range(file, 0, 32, "Mach-O header")?;
    image.machine = rd_u32(header, 4).ok_or(DiffError::Malformed("Mach-O machine"))?;
    let command_len = u64::from(rd_u32(header, 20).ok_or(DiffError::Malformed("Mach-O load command bytes"))?);
    let mut commands = range(file, 32, command_len, "Mach-O load commands")?;
    let mut segments = LinearGuard::new(Vec::new(), move |v: Vec<Segment>| v.drop_with(alloc));
    let mut budget = NameBudget::new(file);
    let mut extents = LinearGuard::new(Vec::new(), move |v: Vec<(bool, u64, u64)>| v.drop_with(alloc));
    let mut text = None;
    let mut signature = None;
    let mut signed_end = 32 + command_len;
    let (mut symbol_command, mut exports, mut fixups) = (None, None, None);
    for _ in 0..rd_u32(header, 16).ok_or(DiffError::Malformed("Mach-O load command count"))? {
        let command = range(commands, 0, 8, "Mach-O load command header")?;
        let kind = rd_u32(command, 0).ok_or(DiffError::Malformed("Mach-O load command kind"))?;
        let size = u64::from(rd_u32(command, 4).ok_or(DiffError::Malformed("Mach-O load command size"))?);
        if size < 8 || size % 8 != 0 {
            return Err(DiffError::Malformed("Mach-O load command size"));
        }
        let command = range(commands, 0, size, "Mach-O load command")?;
        commands = tail(commands, size, "Mach-O load command end")?;
        let span = crate::commands::table_span(command).ok_or(DiffError::Malformed("Mach-O table command"))?;
        signed_end = signed_end.max(span.end);
        match kind {
            LC_SEGMENT_64 => {
                let seg = segment(file, command, image)?;
                let vm_size = rd_u64(command, 32).ok_or(DiffError::Malformed("Mach-O segment virtual size"))?;
                if vm_size != 0 {
                    extents.push((true, seg.vaddr, seg.vaddr + vm_size));
                }
                if seg.file_size != 0 {
                    extents.push((false, seg.file_offset, seg.file_offset + seg.file_size));
                }
                if range(command, 8, 16, "Mach-O segment name")?.starts_with(b"__TEXT\0") {
                    text = Some(seg);
                }
                segments.push(seg);
            }
            LC_MAIN => image.entry = rd_u64(range(command, 0, 24, "Mach-O LC_MAIN")?, 8).ok_or(DiffError::Malformed("Mach-O entry point"))?,
            LC_LOAD_DYLIB
            | LC_LOAD_WEAK_DYLIB
            | LC_REEXPORT_DYLIB
            | LC_LAZY_LOAD_DYLIB
            | LC_LOAD_UPWARD_DYLIB => {
                let offset = u64::from(rd_u32(range(command, 0, 24, "Mach-O dylib command")?, 8).ok_or(DiffError::Malformed("Mach-O dylib name offset"))?);
                if offset < 24 {
                    return Err(DiffError::Malformed("Mach-O dylib name offset"));
                }
                image.dylibs.push(String::from_str(zstr(tail(command, offset, "Mach-O dylib name")?)?));
            }
            LC_UUID => {
                let uuid = range(command, 8, 16, "Mach-O UUID")?;
                image.integrity.uuid_or_build_id.clear();
                image.integrity.uuid_or_build_id.extend_from_slice(uuid);
            }
            LC_SYMTAB => symbol_command = Some(command),
            LC_DYLD_EXPORTS_TRIE => {
                exports = Some(linkedit_blob(file, command)?);
            }
            LC_DYLD_CHAINED_FIXUPS => {
                fixups = Some(linkedit_blob(file, command)?);
            }
            LC_CODE_SIGNATURE => {
                image.integrity.code_signature_present = true;
                if signature.replace(command).is_some() {
                    return Err(DiffError::Malformed("duplicate Mach-O signature"));
                }
            }
            _ => {}
        }
    }
    if !commands.is_empty() {
        return Err(DiffError::Malformed("Mach-O load command count"));
    }
    disjoint(extents.as_mut_slice(), "overlapping Mach-O segments")?;
    extents.clear();
    for section in image.sections.iter().filter(|s| s.size != 0) {
        extents.push((true, section.vaddr, section.vaddr + section.size));
    }
    disjoint(extents.as_mut_slice(), "overlapping Mach-O sections")?;
    if let Some(command) = symbol_command {
        symtab(file, command, image, &mut budget)?;
    }
    sort_symbols_by(&mut image.symbols, |a, b| {
        (a.name.as_str(), a.kind, a.addr).cmp(&(b.name.as_str(), b.kind, b.addr))
    })?;
    let symtab_len = image.symbols.len();
    let base = text.map_or(0, |seg| seg.vaddr);
    if let Some(trie) = exports.filter(|trie| !trie.is_empty()) {
        export_trie(trie, base, symtab_len, image, &mut budget)?;
    }
    if let Some(blob) = fixups.filter(|blob| !blob.is_empty()) {
        chained_fixups(file, blob, &segments, symtab_len, image, &mut budget)?;
    }
    size_symbols(image)?;
    if let Some(command) = signature {
        let result = verify_signature(file, command, text, segments.iter().find(|seg| seg.linkedit), signed_end);
        image.integrity.code_signature_valid = result == Some(None);
        image.integrity.bad_signature_page = result.flatten();
    }
    Ok(())
}

fn fixed_name(field: &[u8]) -> Result<&str, DiffError> {
    let length = field.iter().position(|&b| b == 0).unwrap_or(field.len());
    let name = field.get(..length).ok_or(DiffError::Malformed("Mach-O name"))?;
    core::str::from_utf8(name).map_err(|cause| DiffError::Encoding { field: "Mach-O name encoding", cause })
}

fn segment(file: &[u8], command: &[u8], image: &mut BinaryImage) -> Result<Segment, DiffError> using alloc: Alloc<'_> {
    let header = range(command, 0, 72, "Mach-O segment command")?;
    let count = u64::from(rd_u32(header, 64).ok_or(DiffError::Malformed("Mach-O section count"))?);
    let rows = range(command, 72, count * 80, "Mach-O section headers")?;
    if rows.len() != command.len() - 72 {
        return Err(DiffError::Malformed("Mach-O section count"));
    }
    let seg = Segment {
        vaddr: rd_u64(header, 24).ok_or(DiffError::Malformed("Mach-O segment address"))?,
        file_offset: rd_u64(header, 40).ok_or(DiffError::Malformed("Mach-O segment offset"))?,
        file_size: rd_u64(header, 48).ok_or(DiffError::Malformed("Mach-O segment size"))?,
        linkedit: range(header, 8, 16, "Mach-O segment name")?.starts_with(b"__LINKEDIT\0"),
    };
    range(file, seg.file_offset, seg.file_size, "Mach-O segment contents")?;
    let vm_size = rd_u64(header, 32).ok_or(DiffError::Malformed("Mach-O segment virtual size"))?;
    let vm_end = seg.vaddr.checked_add(vm_size).ok_or(DiffError::Malformed("Mach-O segment extent"))?;
    if seg.file_size > vm_size {
        return Err(DiffError::Malformed("Mach-O segment file size exceeds virtual size"));
    }
    for row in rows.chunks_exact(80) {
        let sectname = fixed_name(range(row, 0, 16, "Mach-O section name")?)?;
        let segname = fixed_name(range(row, 16, 16, "Mach-O segment name")?)?;
        let flags = rd_u32(row, 64).ok_or(DiffError::Malformed("Mach-O section flags"))?;
        let file_offset = u64::from(rd_u32(row, 48).ok_or(DiffError::Malformed("Mach-O section offset"))?);
        let size = rd_u64(row, 40).ok_or(DiffError::Malformed("Mach-O section size"))?;
        let addr = rd_u64(row, 32).ok_or(DiffError::Malformed("Mach-O section address"))?;
        let end = addr.checked_add(size).ok_or(DiffError::Malformed("Mach-O section extent"))?;
        let shift = rd_u32(row, 52).ok_or(DiffError::Malformed("Mach-O section alignment"))?;
        let align = 1u64.checked_shl(shift).ok_or(DiffError::Malformed("Mach-O section alignment"))?;
        if size != 0 && (addr & (align - 1) != 0 || addr < seg.vaddr || end > vm_end) {
            return Err(DiffError::Malformed("Mach-O section address"));
        }
        let content_blake3 = if matches!(flags & 0xff, 1 | 0xc | 0x12) {
            [0; 32]
        } else {
            if size != 0 && (file_offset.checked_sub(seg.file_offset) != Some(addr - seg.vaddr)
                || end - seg.vaddr > seg.file_size)
            {
                return Err(DiffError::Malformed("Mach-O section file mapping"));
            }
            blaze_ids::b3::hash(range(file, file_offset, size, "Mach-O section contents")?)
        };
        let mut name = String::from_str(segname);
        name.push(',');
        name.push_str(sectname);
        image.sections.push(SectionInfo {
            name, flags: u64::from(flags), align, vaddr: addr, file_offset, size, content_blake3,
        });
    }
    Ok(seg)
}

fn linkedit_blob<'a>(file: &'a [u8], command: &[u8]) -> Result<&'a [u8], DiffError> {
    let row = range(command, 0, 16, "Mach-O linkedit command")?;
    let offset = rd_u32(row, 8).ok_or(DiffError::Malformed("Mach-O linkedit offset"))?;
    let size = rd_u32(row, 12).ok_or(DiffError::Malformed("Mach-O linkedit size"))?;
    range(file, u64::from(offset), u64::from(size), "Mach-O linkedit data")
}

fn symtab(file: &[u8], command: &[u8], image: &mut BinaryImage, budget: &mut NameBudget) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let row = range(command, 0, 24, "Mach-O symbol table command")?;
    let symbol_offset = rd_u32(row, 8).ok_or(DiffError::Malformed("Mach-O symbol offset"))?;
    let count = rd_u32(row, 12).ok_or(DiffError::Malformed("Mach-O symbol count"))?;
    let string_offset = rd_u32(row, 16).ok_or(DiffError::Malformed("Mach-O string offset"))?;
    let size = rd_u32(row, 20).ok_or(DiffError::Malformed("Mach-O string size"))?;
    let symbols = range(file, u64::from(symbol_offset), 16 * u64::from(count), "Mach-O symbols")?;
    let strings = range(file, u64::from(string_offset), u64::from(size), "Mach-O strings")?;
    for row in symbols.chunks_exact(16) {
        let ty = *row.get(4).ok_or(DiffError::Malformed("Mach-O symbol type"))?;
        let name_offset = rd_u32(row, 0).ok_or(DiffError::Malformed("Mach-O symbol name offset"))?;
        if ty & 0xe0 != 0 || name_offset == 0 {
            continue;
        }
        let name = zstr(tail(strings, u64::from(name_offset), "Mach-O symbol name")?)?;
        budget.charge(name.len())?;
        let n_type = ty & 0x0e;
        let kind = match n_type {
            0 | 0x0c => SymbolKind::Imported,
            _ if ty & 0x11 == 1 => SymbolKind::Exported,
            _ => SymbolKind::Local,
        };
        // N_INDR stores the target's string-table index in n_value.
        let (addr, section_index) = if n_type == 0x0a {
            (0, 0)
        } else {
            let addr = rd_u64(row, 8).ok_or(DiffError::Malformed("Mach-O symbol address"))?;
            let section = *row.get(5).ok_or(DiffError::Malformed("Mach-O symbol section"))?;
            (addr, u32::from(section))
        };
        image.symbols.push(SymbolInfo {
            name: String::from_str(name), addr, size: 0, kind, section_index,
        });
    }
    Ok(())
}

fn sort_symbols_by(
    symbols: &mut Vec<SymbolInfo>,
    cmp: fn(&SymbolInfo, &SymbolInfo) -> core::cmp::Ordering,
) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let n = symbols.len();
    if n <= 1 {
        return Ok(());
    }
    // Pop in reverse order and sort descending so the final pops recover
    // ascending order, including original positions for equal symbols.
    let mut rows = Vec::try_with_capacity(n)
        .map_err(|cause| DiffError::Allocation { field: "Mach-O symbol sort", cause })?;
    while let Some(symbol) = symbols.pop() {
        rows.push((symbols.len(), symbol));
    }
    sort_linear_by(&mut rows, |(i, a), (j, b)| cmp(b, a).then(j.cmp(i)));
    while let Some((_, symbol)) = rows.pop() {
        symbols.push(symbol);
    }
    rows.free();
    Ok(())
}

fn size_symbols(image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    sort_symbols_by(&mut image.symbols, |a, b| {
        (a.section_index, a.addr, a.name.as_str()).cmp(&(b.section_index, b.addr, b.name.as_str()))
    })?;
    let mut next = None;
    let mut this = None;
    for index in (0..image.symbols.len()).rev() {
        let symbol = image.symbols.get_mut_at(index).ok_or(DiffError::Malformed("Mach-O symbol index"))?;
        if symbol.kind == SymbolKind::Imported || symbol.section_index == 0 {
            continue;
        }
        let key = (symbol.section_index, symbol.addr);
        if this != Some(key) {
            next = this;
            this = Some(key);
        }
        let index = usize::try_from(symbol.section_index - 1)
            .map_err(|cause| DiffError::Integer { field: "Mach-O symbol section", cause })?;
        let section = image.sections.get(index).ok_or(DiffError::Malformed("Mach-O symbol section"))?;
        let end = section.vaddr + section.size;
        let limit = next.filter(|&(index, _)| index == symbol.section_index).map_or(end, |(_, addr)| addr.min(end));
        symbol.size = limit.saturating_sub(symbol.addr);
    }
    Ok(())
}

fn uleb(bytes: &mut &[u8]) -> Result<u64, DiffError> {
    let (value, len) = blaze_leb128::decode_u64(bytes).map_err(DiffError::ExportTrieLeb)?;
    *bytes = bytes.get(len..).ok_or(DiffError::Malformed("Mach-O export ULEB length"))?;
    Ok(value)
}

fn named_symbols<'a>(symbols: &'a [SymbolInfo], symtab_len: usize, name: &str) -> Result<&'a [SymbolInfo], DiffError> {
    let sorted = symbols.get(..symtab_len).ok_or(DiffError::Malformed("Mach-O symbol table"))?;
    let first = sorted.partition_point(|sym| sym.name.as_str() < name);
    let suffix = sorted.get(first..).ok_or(DiffError::Malformed("Mach-O symbol range"))?;
    let count = suffix.partition_point(|sym| sym.name.as_str() == name);
    suffix.get(..count).ok_or(DiffError::Malformed("Mach-O symbol range"))
}

struct TrieNode<'a> {
    offset: usize,
    name_len: usize,
    remaining: u8,
    children: &'a [u8],
}

fn export_node<'a>(
    trie: &'a [u8], offset: usize, base: u64, name: &[u8], symtab_len: usize, image: &mut BinaryImage,
    sections: &[(u64, u64, u32)], names: &mut NameBudget,
) -> Result<TrieNode<'a>, DiffError> using alloc: Alloc<'_> {
    let mut bytes = trie.get(offset..).ok_or(DiffError::Malformed("Mach-O export trie node"))?;
    let terminal_size = uleb(&mut bytes)?;
    if terminal_size != 0 {
        let mut terminal = range(bytes, 0, terminal_size, "Mach-O export terminal")?;
        let flags = uleb(&mut terminal)?;
        let value = uleb(&mut terminal)?;
        let addr = if flags & 8 != 0 {
            zstr(terminal)?;
            0
        } else {
            if flags & 0x10 != 0 {
                uleb(&mut terminal)?;
            }
            if flags & 3 == 2 { value } else {
                base.checked_add(value).ok_or(DiffError::Malformed("Mach-O export address"))?
            }
        };
        let end = sections.partition_point(|&(start, _, _)| start <= addr);
        let section_index = sections.get(..end).ok_or(DiffError::Malformed("Mach-O section range"))?
            .last().filter(|row| addr < row.1).map_or(0, |row| row.2);
        names.charge(name.len())?;
        let mut decoded = LinearGuard::new(String::new(), move |s: String| s.drop_with(alloc));
        let mut rest = name;
        loop {
            match core::str::from_utf8(rest) {
                Ok(text) => {
                    decoded.push_str(text);
                    break;
                }
                Err(error) => {
                    let split = error.valid_up_to();
                    let valid = rest.get(..split).ok_or(DiffError::Malformed("Mach-O export name prefix"))?;
                    let tail = rest.get(split..).ok_or(DiffError::Malformed("Mach-O export name suffix"))?;
                    decoded.push_str(core::str::from_utf8(valid)
                        .map_err(|cause| DiffError::Encoding { field: "Mach-O export name prefix", cause })?);
                    // An incomplete final sequence consumes the entire remaining suffix.
                    let invalid = error.error_len().unwrap_or(tail.len());
                    names.charge('\u{fffd}'.len_utf8().saturating_sub(invalid))?;
                    decoded.push('\u{fffd}');
                    rest = tail.get(invalid..).ok_or(DiffError::Malformed("Mach-O export name suffix"))?;
                }
            }
        }
        if named_symbols(&image.symbols, symtab_len, decoded.as_str())?
            .binary_search_by_key(&(SymbolKind::Exported, addr), |sym| (sym.kind, sym.addr)).is_err()
        {
            image.symbols.push(SymbolInfo {
                name: LinearGuard::dismiss(decoded), addr, size: 0, kind: SymbolKind::Exported, section_index,
            });
        }
    }
    let children = tail(bytes, terminal_size, "Mach-O export children")?;
    let (&remaining, children) = children.split_first().ok_or(DiffError::Malformed("Mach-O export child count"))?;
    Ok(TrieNode { offset, name_len: name.len(), remaining, children })
}

fn export_trie(trie: &[u8], base: u64, symtab_len: usize, image: &mut BinaryImage, names: &mut NameBudget) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let mut stack = LinearGuard::new(Vec::new(), move |v: Vec<TrieNode<'_>>| v.drop_with(alloc));
    let mut name = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
    let mut sections = LinearGuard::new(Vec::new(), move |v: Vec<(u64, u64, u32)>| v.drop_with(alloc));
    for (index, section) in image.sections.iter().enumerate() {
        if section.size != 0 {
            let ordinal = u32::try_from(index + 1)
                .map_err(|cause| DiffError::Integer { field: "Mach-O section ordinal", cause })?;
            sections.push((section.vaddr, section.vaddr + section.size, ordinal));
        }
    }
    sections.as_mut_slice().sort_unstable();
    let mut active = LinearGuard::new(Vec::from_elem(false, trie.len()), move |v| v.drop_with(alloc));
    stack.push(export_node(trie, 0, base, &[], symtab_len, image, &sections, names)?);
    *active.first_mut().ok_or(DiffError::Malformed("Mach-O export trie root"))? = true;
    // An export is a path. Limit node visits even if malformed data branches back into shared nodes.
    let mut budget = trie.len();
    while let Some(node) = stack.last_mut() {
        if node.remaining == 0 {
            *active.get_mut(node.offset).ok_or(DiffError::Malformed("Mach-O export trie node"))? = false;
            stack.pop();
            continue;
        }
        budget = budget.checked_sub(1).ok_or(DiffError::Malformed("Mach-O export trie expansion"))?;
        let edge_end = node.children.iter().position(|&byte| byte == 0)
            .ok_or(DiffError::Malformed("Mach-O export trie edge terminator"))?;
        let children = node.children;
        let edge = children.get(..edge_end).ok_or(DiffError::Malformed("Mach-O export trie edge"))?;
        if edge.is_empty() {
            return Err(DiffError::Malformed("Mach-O export trie edge"));
        }
        node.children = children.get(edge_end + 1..).ok_or(DiffError::Malformed("Mach-O export trie edge"))?;
        let child = uleb(&mut node.children)?;
        node.remaining -= 1;
        // A path in a tree cannot contain more label bytes than the encoded tree.
        if node.name_len > trie.len() - edge.len() {
            return Err(DiffError::Malformed("Mach-O export trie name length"));
        }
        name.truncate(node.name_len);
        name.extend_from_slice(edge);
        let index = usize::try_from(child).map_err(|cause| DiffError::Integer { field: "Mach-O trie offset", cause })?;
        let visiting = active.get_mut(index).ok_or(DiffError::Malformed("Mach-O export trie node"))?;
        if *visiting {
            return Err(DiffError::Malformed("Mach-O export trie cycle"));
        }
        *visiting = true;
        stack.push(export_node(trie, index, base, &name, symtab_len, image, &sections, names)?);
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Import<'a> {
    name: &'a str,
    addend: i64,
    lib_ordinal: u16,
    weak_import: bool,
}

fn chained_fixups(
    file: &[u8], blob: &[u8], segments: &[Segment], symtab_len: usize, image: &mut BinaryImage, budget: &mut NameBudget,
) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let header = range(blob, 0, 28, "Mach-O chained fixups header")?;
    let version = rd_u32(header, 0).ok_or(DiffError::Malformed("Mach-O fixups version"))?;
    let symbol_format = rd_u32(header, 24).ok_or(DiffError::Malformed("Mach-O symbol format"))?;
    if version != 0 || symbol_format != 0 {
        return Err(DiffError::Unsupported("Mach-O chained fixups version or compressed symbols"));
    }
    let starts = tail(blob, u64::from(rd_u32(header, 4).ok_or(DiffError::Malformed("Mach-O starts offset"))?), "Mach-O chained starts")?;
    let imports_at = u64::from(rd_u32(header, 8).ok_or(DiffError::Malformed("Mach-O imports offset"))?);
    let names = tail(blob, u64::from(rd_u32(header, 12).ok_or(DiffError::Malformed("Mach-O symbol strings offset"))?), "Mach-O chained symbol strings")?;
    let import_stride: u8 = match rd_u32(header, 20).ok_or(DiffError::Malformed("Mach-O import format"))? {
        1 => 4,
        2 => 8,
        3 => 16,
        _ => return Err(DiffError::Unsupported("Mach-O chained import format")),
    };
    let count = u64::from(rd_u32(header, 16).ok_or(DiffError::Malformed("Mach-O import count"))?);
    let rows = range(blob, imports_at, count * u64::from(import_stride), "Mach-O chained imports")?;
    let mut imports = LinearGuard::new(Vec::new(), move |v: Vec<Import<'_>>| v.drop_with(alloc));
    let mut seen = LinearGuard::new(blaze_hash::cap::Set::<&str>::new(), move |m| m.drop_with(alloc));
    for row in rows.chunks_exact(usize::from(import_stride)) {
        let (offset, addend, lib_ordinal, weak_import) = if import_stride == 16 {
            let bits = rd_u64(row, 0).ok_or(DiffError::Malformed("Mach-O import bits"))?;
            let raw = rd_u64(row, 8).ok_or(DiffError::Malformed("Mach-O import addend"))?;
            let ordinal = rd_u16(row, 0).ok_or(DiffError::Malformed("Mach-O import ordinal"))?;
            (bits >> 32, i64::from_le_bytes(raw.to_le_bytes()), ordinal, bits & (1 << 16) != 0)
        } else {
            let bits = rd_u32(row, 0).ok_or(DiffError::Malformed("Mach-O import bits"))?;
            let [low, ..] = bits.to_le_bytes();
            let ordinal = u16::from(low);
            // Dyld reserves the top fifteen ordinals for special lookups.
            let ordinal = if ordinal > 0xf0 { ordinal | 0xff00 } else { ordinal };
            let addend = if import_stride == 8 {
                let raw = rd_u32(row, 4).ok_or(DiffError::Malformed("Mach-O import addend"))?;
                i64::from(i32::from_le_bytes(raw.to_le_bytes()))
            } else {
                0
            };
            (u64::from(bits >> 9), addend, ordinal, bits & (1 << 8) != 0)
        };
        let name = zstr(tail(names, offset, "Mach-O chained import name")?)?;
        budget.charge(name.len())?;
        imports.push(Import { name, addend, lib_ordinal, weak_import });
        if seen.insert(name) && named_symbols(&image.symbols, symtab_len, name)?
            .binary_search_by_key(&SymbolKind::Imported, |sym| sym.kind).is_err()
        {
            image.symbols.push(SymbolInfo { name: String::from_str(name), addr: 0, size: 0, kind: SymbolKind::Imported, section_index: 0 });
        }
    }
    let seg_count = u64::from(rd_u32(starts, 0).ok_or(DiffError::Malformed("Mach-O chained segment count"))?);
    if seg_count > usize_to_u64(segments.len()) {
        return Err(DiffError::Malformed("Mach-O chained segment count"));
    }
    let offsets = range(starts, 4, seg_count * 4, "Mach-O chained segment offsets")?;
    let mut occupied = LinearGuard::new(blaze_hash::cap::Set::<u64>::new(), move |m| m.drop_with(alloc));
    for (row, segment) in offsets.chunks_exact(4).zip(segments) {
        let offset = u64::from(rd_u32(row, 0).ok_or(DiffError::Malformed("Mach-O segment offset"))?);
        if offset == 0 {
            continue;
        }
        let segment_starts = range(starts, offset, 22, "Mach-O chained segment starts")?;
        let size = u64::from(rd_u32(segment_starts, 0).ok_or(DiffError::Malformed("Mach-O starts size"))?);
        let page_size = u64::from(rd_u16(segment_starts, 4).ok_or(DiffError::Malformed("Mach-O page size"))?);
        if !matches!(page_size, 4096 | 16384) {
            return Err(DiffError::Malformed("Mach-O chained page size"));
        }
        let kind = rd_u16(segment_starts, 6).ok_or(DiffError::Malformed("Mach-O pointer kind"))?;
        if !matches!(kind, PTR_64 | PTR_64_OFFSET) {
            return Err(DiffError::Unsupported("Mach-O chained pointer format"));
        }
        let pages = u64::from(rd_u16(segment_starts, 20).ok_or(DiffError::Malformed("Mach-O page count"))?);
        let contents = range(starts, offset, size, "Mach-O chained segment contents")?;
        let starts_table = tail(contents, 22, "Mach-O chained page starts")?;
        for (page, start) in range(starts_table, 0, pages * 2, "Mach-O chained page starts")?.chunks_exact(2).enumerate() {
            let start = rd_u16(start, 0).ok_or(DiffError::Malformed("Mach-O page start"))?;
            if start == 0xffff {
                continue;
            }
            let page_start = usize_to_u64(page) * page_size;
            if start & 0x8000 == 0 {
                walk_chain(file, segment, &imports, page_start, page_size, start, kind, &mut occupied, image, budget)?;
            } else {
                let mut index = u64::from(start & 0x7fff);
                if index < pages {
                    return Err(DiffError::Malformed("Mach-O chained overflow index"));
                }
                loop {
                    let row = range(starts_table, index * 2, 2, "Mach-O chained overflow starts")?;
                    let entry = rd_u16(row, 0).ok_or(DiffError::Malformed("Mach-O overflow start"))?;
                    walk_chain(file, segment, &imports, page_start, page_size, entry & 0x7fff, kind, &mut occupied, image, budget)?;
                    if entry & 0x8000 != 0 {
                        break;
                    }
                    index += 1;
                }
            }
        }
    }
    Ok(())
}

fn walk_chain(
    file: &[u8], segment: &Segment, imports: &[Import<'_>], page_start: u64,
    page_size: u64, start: u16, kind: u16, occupied: &mut blaze_hash::cap::Set<u64>, image: &mut BinaryImage, budget: &mut NameBudget,
) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let mut slot = u64::from(start);
    loop {
        let delta = page_start + slot;
        if slot + 8 > page_size || delta + 8 > segment.file_size || slot % 4 != 0 {
            return Err(DiffError::Malformed("Mach-O chained slot"));
        }
        let file_offset = segment.file_offset.checked_add(delta).ok_or(DiffError::Malformed("Mach-O chained file offset"))?;
        let offset = segment.vaddr.checked_add(delta).ok_or(DiffError::Malformed("Mach-O chained address"))?;
        if file_offset % 4 != 0 || offset % 4 != 0 {
            return Err(DiffError::Malformed("unaligned Mach-O chained pointer"));
        }
        let pointer = range(file, file_offset, 8, "Mach-O chained pointer")?;
        let word = rd_u64(pointer, 0).ok_or(DiffError::Malformed("Mach-O chained pointer"))?;
        // A pointer occupies two 4-byte strides. Repeated overflow starts
        // must not re-expand a chain or alias half of an earlier pointer.
        if !occupied.insert(file_offset) || !occupied.insert(file_offset + 4) {
            return Err(DiffError::Malformed("overlapping Mach-O chained pointers"));
        }
        let is_bind = word >> 63 != 0;
        let (name, addend, reloc_kind) = if is_bind {
            let ordinal = usize::try_from(word & 0xff_ffff)
                .map_err(|cause| DiffError::Integer { field: "Mach-O bind ordinal", cause })?;
            let import = imports.get(ordinal).ok_or(DiffError::Malformed("Mach-O bind ordinal"))?;
            let addend = bind_addend(word, import.addend)?;
            // Keep the full 16-bit library ordinal used by ADDEND64 imports.
            let reloc_kind = (u32::from(kind) << 17) | (u32::from(import.weak_import) << 16)
                | u32::from(import.lib_ordinal);
            (import.name, addend, reloc_kind)
        } else {
            let target = (word & 0xf_ffff_ffff) | (((word >> 36) & 0xff) << 56);
            ("", i64::from_le_bytes(target.to_le_bytes()), u32::from(kind))
        };
        budget.charge_relocation(name.len())?;
        image.relocs.push(RelocInfo { offset, kind: reloc_kind, symbol: String::from_str(name), addend, is_bind });
        let next = (word >> 51) & 0xfff;
        if next == 0 {
            return Ok(());
        }
        slot += 4 * next;
    }
}

pub(super) fn bind_addend(word: u64, import_addend: i64) -> Result<i64, DiffError> {
    let [_, _, _, byte, ..] = word.to_le_bytes();
    let inline_addend = i64::from(byte);
    import_addend.checked_add(inline_addend).ok_or(DiffError::Malformed("Mach-O bind addend"))
}

/// Outer None denotes malformed signature metadata. Inner Some denotes the failing code page.
fn verify_signature(file: &[u8], command: &[u8], text: Option<Segment>, linkedit: Option<&Segment>, signed_end: u64) -> Option<Option<u32>> {
    let Ok(blob) = linkedit_blob(file, command) else { return None };
    let at = u64::from(rd_u32(command, 8)?);
    let len = usize_to_u64(blob.len());
    let link = linkedit?;
    if at.checked_rem(usize_to_u64(sign::ALIGNMENT))? != 0 || at.checked_add(len)? != usize_to_u64(file.len())
        || command.len() != 16 || at < signed_end
        || at.checked_sub(link.file_offset)?.checked_add(len)? > link.file_size
    {
        return None;
    }
    let Ok(limit) = usize::try_from(at) else { return None };
    let hashes_at = sign::hash_offset(blob, limit, text?.file_size, rd_u32(file, 12)? == 2)?;
    let code = file.get(..limit)?;
    let hashes = blob.get(hashes_at..)?;
    for (page, actual) in code.chunks(sign::PAGE).enumerate() {
        let start = page.checked_mul(sign::HASH)?;
        if sign::page_digest(actual) != hashes.get(start..start.checked_add(sign::HASH)?)? {
            let Ok(page) = u32::try_from(page) else { return None };
            return Some(Some(page));
        }
    }
    Some(None)
}
