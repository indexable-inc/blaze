//! Mach-O load commands, symbol sources, chained relocations, and signature inspection.

use super::{BinaryImage, DiffError, NameBudget, disjoint, RelocInfo, SectionInfo, SymbolInfo, SymbolKind, range, tail, zstr};
use crate::bytes::{get16, get32, get64};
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
    image.machine = get32(header, 4);
    let mut commands = range(file, 32, u64::from(get32(header, 20)), "Mach-O load commands")?;
    let mut segments = LinearGuard::new(Vec::new(), move |v: Vec<Segment>| v.drop_with(alloc));
    let mut budget = NameBudget::new(file);
    let mut extents = LinearGuard::new(Vec::new(), move |v: Vec<(bool, u64, u64)>| v.drop_with(alloc));
    let mut text = None;
    let mut signature = None;
    let mut signed_end = 32 + u64::from(get32(header, 20));
    let (mut symbol_command, mut exports, mut fixups) = (None, None, None);
    for _ in 0..get32(header, 16) {
        let command = range(commands, 0, 8, "Mach-O load command header")?;
        let kind = get32(command, 0);
        let size = u64::from(get32(command, 4));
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
                let vm_size = get64(command, 32);
                if vm_size != 0 {
                    extents.push((true, seg.vaddr, seg.vaddr + vm_size));
                }
                if seg.file_size != 0 {
                    extents.push((false, seg.file_offset, seg.file_offset + seg.file_size));
                }
                if command[8..24].starts_with(b"__TEXT\0") {
                    text = Some(seg);
                }
                segments.push(seg);
            }
            LC_MAIN => image.entry = get64(range(command, 0, 24, "Mach-O LC_MAIN")?, 8),
            LC_LOAD_DYLIB
            | LC_LOAD_WEAK_DYLIB
            | LC_REEXPORT_DYLIB
            | LC_LAZY_LOAD_DYLIB
            | LC_LOAD_UPWARD_DYLIB => {
                let offset = u64::from(get32(range(command, 0, 24, "Mach-O dylib command")?, 8));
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
    });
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
    core::str::from_utf8(&field[..length]).map_err(|cause| DiffError::Encoding { field: "Mach-O name encoding", cause })
}

fn segment(file: &[u8], command: &[u8], image: &mut BinaryImage) -> Result<Segment, DiffError> using alloc: Alloc<'_> {
    let header = range(command, 0, 72, "Mach-O segment command")?;
    let count = u64::from(get32(header, 64));
    let rows = range(command, 72, count * 80, "Mach-O section headers")?;
    if rows.len() != command.len() - 72 {
        return Err(DiffError::Malformed("Mach-O section count"));
    }
    let seg = Segment {
        vaddr: get64(header, 24),
        file_offset: get64(header, 40),
        file_size: get64(header, 48),
        linkedit: header[8..24].starts_with(b"__LINKEDIT\0"),
    };
    range(file, seg.file_offset, seg.file_size, "Mach-O segment contents")?;
    let vm_size = get64(header, 32);
    seg.vaddr.checked_add(vm_size).ok_or(DiffError::Malformed("Mach-O segment extent"))?;
    if seg.file_size > vm_size {
        return Err(DiffError::Malformed("Mach-O segment file size exceeds virtual size"));
    }
    for row in rows.chunks_exact(80) {
        let sectname = fixed_name(&row[..16])?;
        let segname = fixed_name(&row[16..32])?;
        let flags = get32(row, 64);
        let file_offset = u64::from(get32(row, 48));
        let size = get64(row, 40);
        let addr = get64(row, 32);
        let end = addr.checked_add(size).ok_or(DiffError::Malformed("Mach-O section extent"))?;
        let align = 1u64.checked_shl(get32(row, 52)).ok_or(DiffError::Malformed("Mach-O section alignment"))?;
        if size != 0 && (addr % align != 0 || addr < seg.vaddr || end > seg.vaddr + vm_size) {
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
            name, flags: u64::from(flags), align, vaddr: get64(row, 32), file_offset, size, content_blake3,
        });
    }
    Ok(seg)
}

fn linkedit_blob<'a>(file: &'a [u8], command: &[u8]) -> Result<&'a [u8], DiffError> {
    let row = range(command, 0, 16, "Mach-O linkedit command")?;
    range(file, u64::from(get32(row, 8)), u64::from(get32(row, 12)), "Mach-O linkedit data")
}

fn symtab(file: &[u8], command: &[u8], image: &mut BinaryImage, budget: &mut NameBudget) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let row = range(command, 0, 24, "Mach-O symbol table command")?;
    let symbols = range(file, u64::from(get32(row, 8)), 16 * u64::from(get32(row, 12)), "Mach-O symbols")?;
    let strings = range(file, u64::from(get32(row, 16)), u64::from(get32(row, 20)), "Mach-O strings")?;
    for row in symbols.chunks_exact(16) {
        let ty = row[4];
        if ty & 0xe0 != 0 || get32(row, 0) == 0 {
            continue;
        }
        let name = zstr(tail(strings, u64::from(get32(row, 0)), "Mach-O symbol name")?)?;
        budget.charge(name.len())?;
        let n_type = ty & 0x0e;
        let kind = match n_type {
            0 | 0x0c => SymbolKind::Imported,
            _ if ty & 0x11 == 1 => SymbolKind::Exported,
            _ => SymbolKind::Local,
        };
        image.symbols.push(SymbolInfo {
            name: String::from_str(name),
            // N_INDR stores the target's string-table index in n_value.
            addr: if n_type == 0x0a { 0 } else { get64(row, 8) },
            size: 0,
            kind,
            section_index: if n_type == 0x0a { 0 } else { u32::from(row[5]) },
        });
    }
    Ok(())
}

fn sort_symbols_by(
    symbols: &mut Vec<SymbolInfo>,
    cmp: fn(&SymbolInfo, &SymbolInfo) -> core::cmp::Ordering,
) using alloc: Alloc<'_> {
    let n = symbols.len();
    if n <= 1 {
        return;
    }
    let mut order = Vec::with_capacity(n);
    let mut loc = Vec::with_capacity(n);
    let mut who = Vec::with_capacity(n);
    for i in 0..n {
        order.push(i);
        loc.push(i);
        who.push(i);
    }
    {
        let view = symbols.as_slice();
        order.as_mut_slice().sort_unstable_by(|&a, &b| cmp(&view[a], &view[b]).then(a.cmp(&b)));
    }
    let mut rev_sorted: Vec<SymbolInfo> = Vec::with_capacity(n);
    for &orig in order.as_slice().iter().rev() {
        let idx = loc[orig];
        let last = symbols.len() - 1;
        let item = symbols.remove_swap(idx);
        if idx != last {
            let moved = who[last];
            who[idx] = moved;
            loc[moved] = idx;
        }
        rev_sorted.push(item);
    }
    order.free();
    loc.free();
    who.free();
    while let Some(item) = rev_sorted.pop() {
        symbols.push(item);
    }
    rev_sorted.free();
}

fn size_symbols(image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    sort_symbols_by(&mut image.symbols, |a, b| {
        (a.section_index, a.addr, a.name.as_str()).cmp(&(b.section_index, b.addr, b.name.as_str()))
    });
    let mut next = None;
    let mut this = None;
    for idx in (0..image.symbols.len()).rev() {
        let symbol = &mut image.symbols[idx];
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

fn named_symbols<'a>(sorted: &'a [SymbolInfo], name: &str) -> &'a [SymbolInfo] {
    let first = sorted.partition_point(|sym| sym.name.as_str() < name);
    let suffix = &sorted[first..];
    &suffix[..suffix.partition_point(|sym| sym.name.as_str() == name)]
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
        let section_index = sections[..end].last().filter(|row| addr < row.1).map_or(0, |row| row.2);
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
                    let (valid, tail) = rest.split_at(error.valid_up_to());
                    decoded.push_str(core::str::from_utf8(valid)
                        .map_err(|_| DiffError::Malformed("Mach-O export name prefix"))?);
                    // An incomplete final sequence consumes the entire remaining suffix.
                    let invalid = error.error_len().unwrap_or(tail.len());
                    names.charge('\u{fffd}'.len_utf8().saturating_sub(invalid))?;
                    decoded.push('\u{fffd}');
                    rest = &tail[invalid..];
                }
            }
        }
        if named_symbols(&image.symbols[..symtab_len], decoded.as_str())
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
    active[0] = true;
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
        let edge = &node.children[..edge_end];
        if edge.is_empty() {
            return Err(DiffError::Malformed("Mach-O export trie edge"));
        }
        node.children = &node.children[edge.len() + 1..];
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
    if get32(header, 0) != 0 || get32(header, 24) != 0 {
        return Err(DiffError::Unsupported("Mach-O chained fixups version or compressed symbols"));
    }
    let starts = tail(blob, u64::from(get32(header, 4)), "Mach-O chained starts")?;
    let imports_at = u64::from(get32(header, 8));
    let names = tail(blob, u64::from(get32(header, 12)), "Mach-O chained symbol strings")?;
    let import_stride: u8 = match get32(header, 20) {
        1 => 4,
        2 => 8,
        3 => 16,
        _ => return Err(DiffError::Unsupported("Mach-O chained import format")),
    };
    let count = u64::from(get32(header, 16));
    let rows = range(blob, imports_at, count * u64::from(import_stride), "Mach-O chained imports")?;
    let mut imports = LinearGuard::new(Vec::new(), move |v: Vec<Import<'_>>| v.drop_with(alloc));
    let mut seen = LinearGuard::new(blaze_hash::cap::Set::<&str>::new(), move |m| m.drop_with(alloc));
    for row in rows.chunks_exact(usize::from(import_stride)) {
        let (offset, addend, lib_ordinal, weak_import) = if import_stride == 16 {
            let bits = get64(row, 0);
            (bits >> 32, i64::from_le_bytes(get64(row, 8).to_le_bytes()), get16(row, 0), bits & (1 << 16) != 0)
        } else {
            let bits = get32(row, 0);
            let ordinal = u16::from(row[0]);
            // Dyld reserves the top fifteen ordinals for special lookups.
            let ordinal = if ordinal > 0xf0 { ordinal | 0xff00 } else { ordinal };
            let addend = if import_stride == 8 { i64::from(i32::from_le_bytes(get32(row, 4).to_le_bytes())) } else { 0 };
            (u64::from(bits >> 9), addend, ordinal, bits & (1 << 8) != 0)
        };
        let name = zstr(tail(names, offset, "Mach-O chained import name")?)?;
        budget.charge(name.len())?;
        imports.push(Import { name, addend, lib_ordinal, weak_import });
        if seen.insert(name) && named_symbols(&image.symbols[..symtab_len], name)
            .binary_search_by_key(&SymbolKind::Imported, |sym| sym.kind).is_err()
        {
            image.symbols.push(SymbolInfo { name: String::from_str(name), addr: 0, size: 0, kind: SymbolKind::Imported, section_index: 0 });
        }
    }
    let seg_count = u64::from(get32(range(starts, 0, 4, "Mach-O chained segment count")?, 0));
    if seg_count > segments.len() as u64 {
        return Err(DiffError::Malformed("Mach-O chained segment count"));
    }
    let offsets = range(starts, 4, seg_count * 4, "Mach-O chained segment offsets")?;
    let mut occupied = LinearGuard::new(blaze_hash::cap::Set::<u64>::new(), move |m| m.drop_with(alloc));
    for (row, segment) in offsets.chunks_exact(4).zip(segments) {
        let offset = u64::from(get32(row, 0));
        if offset == 0 {
            continue;
        }
        let segment_starts = range(starts, offset, 22, "Mach-O chained segment starts")?;
        let size = u64::from(get32(segment_starts, 0));
        let page_size = u64::from(get16(segment_starts, 4));
        if !matches!(page_size, 4096 | 16384) {
            return Err(DiffError::Malformed("Mach-O chained page size"));
        }
        let kind = get16(segment_starts, 6);
        if !matches!(kind, PTR_64 | PTR_64_OFFSET) {
            return Err(DiffError::Unsupported("Mach-O chained pointer format"));
        }
        let pages = u64::from(get16(segment_starts, 20));
        let contents = range(starts, offset, size, "Mach-O chained segment contents")?;
        let starts_table = tail(contents, 22, "Mach-O chained page starts")?;
        for (page, start) in range(starts_table, 0, pages * 2, "Mach-O chained page starts")?.chunks_exact(2).enumerate() {
            let start = get16(start, 0);
            if start == 0xffff {
                continue;
            }
            let page_start = page as u64 * page_size;
            if start & 0x8000 == 0 {
                walk_chain(file, segment, &imports, page_start, page_size, start, kind, &mut occupied, image, budget)?;
            } else {
                let mut index = u64::from(start & 0x7fff);
                if index < pages {
                    return Err(DiffError::Malformed("Mach-O chained overflow index"));
                }
                loop {
                    let entry = get16(range(starts_table, index * 2, 2, "Mach-O chained overflow starts")?, 0);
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
        let word = get64(range(file, file_offset, 8, "Mach-O chained pointer")?, 0);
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
    let inline_addend = i64::from(word.to_le_bytes()[3]);
    import_addend.checked_add(inline_addend).ok_or(DiffError::Malformed("Mach-O bind addend"))
}

/// Outer None denotes malformed signature metadata. Inner Some denotes the failing code page.
fn verify_signature(file: &[u8], command: &[u8], text: Option<Segment>, linkedit: Option<&Segment>, signed_end: u64) -> Option<Option<u32>> {
    let blob = linkedit_blob(file, command).ok()?;
    let at = u64::from(get32(command, 8));
    let len = blob.len() as u64;
    let link = linkedit?;
    if at % sign::ALIGNMENT as u64 != 0 || at + len != file.len() as u64
        || command.len() != 16 || at < signed_end
        || at.checked_sub(link.file_offset)?.checked_add(len)? > link.file_size
    {
        return None;
    }
    let limit = usize::try_from(at).ok()?;
    let hashes_at = sign::hash_offset(blob, limit, text?.file_size, get32(file, 12) == 2)?;
    let code = file.get(..limit)?;
    let hashes = blob.get(hashes_at..)?;
    for (page, actual) in code.chunks(sign::PAGE).enumerate() {
        let start = page * sign::HASH;
        if sign::page_digest(actual) != hashes.get(start..start + sign::HASH)? {
            return Some(Some(u32::try_from(page).ok()?));
        }
    }
    Some(None)
}
