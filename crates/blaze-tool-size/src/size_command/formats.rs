//! Bounds-checked, read-only decoding of little-endian executable formats.

use blaze_own::Alloc;
use blaze_own::cap::String;

use blaze_tool_rt::guarded::{Guarded, Scratch, format_into, guard};

use super::{Format, MAX_REPORT_ROWS, Row, SizeReport, demangle::demangle};

// Bound the work for one lookup before copying or escaping any bytes.
const MAX_NAME_BYTES: usize = 1 << 20;

fn name_budget(file_bytes: usize) -> usize {
    file_bytes.saturating_mul(8).min(bstd::json::Limits::SHIPPED.most_bytes)
}

pub(super) fn analyze<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<Guarded<'a, SizeReport>> {
    let total = u64::try_from(bytes.len()).ok()?;
    with alloc = alloc {
        if bytes.starts_with(&0xfeedfacfu32.to_le_bytes()) {
            macho(bytes, total)
        } else if bytes.starts_with(b"\x7fELF") {
            elf(bytes, total)
        } else if bytes.starts_with(b"MZ") {
            pe(bytes, total)
        } else {
            None
        }
    }
}

struct Section<'a> {
    name: Guarded<'a, String>,
    address: u64,
    size: u64,
}

struct Symbol<'b> {
    name: &'b [u8],
    section: usize,
    address: u64,
    size: Option<u64>,
}

fn span(bytes: &[u8], start: usize, len: usize) -> Option<&[u8]> {
    bytes.get(start..start.checked_add(len)?)
}

fn file_span(bytes: &[u8], start: u64, len: u64) -> Option<&[u8]> {
    span(bytes, usize::try_from(start).ok()?, usize::try_from(len).ok()?)
}

fn table(bytes: &[u8], start: usize, count: usize, stride: usize) -> Option<&[u8]> {
    span(bytes, start, count.checked_mul(stride)?)
}

fn le16(bytes: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(span(bytes, at, 2)?.try_into().ok()?))
}

fn le32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(span(bytes, at, 4)?.try_into().ok()?))
}

fn le64(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(span(bytes, at, 8)?.try_into().ok()?))
}

fn index(word: u32) -> Option<usize> {
    usize::try_from(word).ok()
}

fn fixed_name(field: &[u8]) -> &[u8] {
    field.split(|&byte| byte == 0).next().unwrap_or(field)
}

// Offsets can repeatedly refer to the same long string or its suffixes.
// Limit aggregate scans and materialized names, allowing ordinary suffix sharing.
fn string_at<'b>(table: &'b [u8], at: usize, remaining: &mut usize) -> Option<&'b [u8]> {
    let tail = table.get(at..)?;
    let len = tail.iter().take((*remaining).min(MAX_NAME_BYTES + 1)).position(|&byte| byte == 0)?;
    *remaining -= len + 1;
    tail.get(..len)
}

fn display_name<'a>(raw: &[u8]) -> Guarded<'a, String> using alloc: Alloc<'a> {
    if let Ok(name) = core::str::from_utf8(raw) {
        return guard(String::from_str(name), alloc);
    }
    let mut name = guard(String::new(), alloc);
    for &byte in raw {
        for ch in core::ascii::escape_default(byte) {
            name.0.push(char::from(ch));
        }
    }
    name
}

fn rows<'a>(
    total: u64,
    format: Format,
    mut sections: Scratch<'a, Section<'a>>,
    mut symbols: Scratch<'a, Symbol<'_>>,
    mut name_bytes: usize,
) -> Option<Guarded<'a, SizeReport>> using alloc: Alloc<'a> {
    // Keep aliases, but give each the extent to the next distinct address. For an ELF
    // symbol appearing in two tables, prefer the row with the larger declared size.
    symbols.sort_unstable_by(|a, b| {
        (a.section, a.address, a.name).cmp(&(b.section, b.address, b.name))
            .then_with(|| b.size.cmp(&a.size))
    });
    blaze_tool_rt::guarded::dedup_sorted_by_key(&mut symbols, |s| (s.section, s.address, s.name));
    let mut report = SizeReport::new(total, format, alloc);
    report.0.symbols.reserve(symbols.len());
    for section_symbols in symbols.chunk_by(|a, b| a.section == b.section) {
        let section = sections.get(section_symbols.first()?.section)?;
        // Row owns its section name, so bound replication as well as input scans.
        let copies = section_symbols.len().checked_mul(section.name.as_str().len())?;
        name_bytes = name_bytes.checked_sub(copies)?;
        let mut aliases = section_symbols.chunk_by(|a, b| a.address == b.address).peekable();
        while let Some(group) = aliases.next() {
            let end = match aliases.peek() {
                Some(next) => next.first()?.address,
                None => section.address.checked_add(section.size)?,
            };
            for symbol in group {
                let name = match core::str::from_utf8(symbol.name) {
                    Ok(name) => demangle(name, alloc),
                    Err(_) => display_name(symbol.name),
                };
                name_bytes = name_bytes.checked_sub(name.as_str().len())?;
                report.0.symbols.push(Row {
                    section: String::from_str(section.name.0.as_str()),
                    name: name.dismiss().0,
                    bytes: symbol.size.unwrap_or_else(|| end.saturating_sub(symbol.address)),
                });
            }
        }
    }
    report.0.sections.reserve(sections.len());
    sections.reverse();
    while let Some(section) = sections.pop() {
        report.0.sections.push(Row {
            name: section.name.dismiss().0,
            section: String::new(),
            bytes: section.size,
        });
    }
    Some(report)
}

fn macho<'a>(bytes: &[u8], total: u64) -> Option<Guarded<'a, SizeReport>> using alloc: Alloc<'a> {
    const LC_SEGMENT_64: u32 = 0x19;
    const LC_SYMTAB: u32 = 0x02;
    let count = index(le32(bytes, 16)?)?;
    let mut commands = span(bytes, 32, index(le32(bytes, 20)?)?)?;
    if count > commands.len() / 8 {
        return None;
    }
    let mut name_bytes = name_budget(bytes.len());
    let mut materialized = name_bytes;
    let mut sections = Scratch::new();
    let mut symtab = None;
    let mut image_header = None;
    for _ in 0..count {
        let len = index(le32(commands, 4)?)?;
        if len < 8 || len % 8 != 0 {
            return None;
        }
        let cmd = commands.get(..len)?;
        commands = commands.get(len..)?;
        match le32(cmd, 0)? {
            LC_SEGMENT_64 => {
                let base = le64(cmd, 24)?;
                base.checked_add(le64(cmd, 32)?)?;
                let file_size = le64(cmd, 48)?;
                if file_size != 0 {
                    let offset = le64(cmd, 40)?;
                    file_span(bytes, offset, file_size)?;
                    if offset == 0 {
                        image_header = Some(base);
                    }
                }
                let entries = table(cmd, 72, index(le32(cmd, 64)?)?, 80)?;
                if entries.len() / 80 > MAX_REPORT_ROWS - sections.len() {
                    return None;
                }
                for entry in entries.chunks_exact(80) {
                    let mut name = display_name(fixed_name(span(entry, 16, 16)?));
                    name.0.push(',');
                    name.0.push_str(display_name(fixed_name(span(entry, 0, 16)?)).0.as_str());
                    let address = le64(entry, 32)?;
                    let size = le64(entry, 40)?;
                    address.checked_add(size)?;
                    let section_kind = le32(entry, 64)? & 0xff;
                    // S_ZEROFILL, S_GB_ZEROFILL, S_THREAD_LOCAL_ZEROFILL have no file data.
                    if !matches!(section_kind, 0x01 | 0x0c | 0x12) && size != 0 {
                        file_span(bytes, u64::from(le32(entry, 48)?), size)?;
                    }
                    materialized = materialized.checked_sub(name.as_str().len())?;
                    sections.push(Section { name, address, size });
                }
            }
            LC_SYMTAB => {
                let entries = table(bytes, index(le32(cmd, 8)?)?, index(le32(cmd, 12)?)?, 16)?;
                let strings = span(bytes, index(le32(cmd, 16)?)?, index(le32(cmd, 20)?)?)?;
                if symtab.replace((entries, strings)).is_some() {
                    return None;
                }
            }
            _ => {}
        }
    }
    if !commands.is_empty() {
        return None;
    }
    let mut symbols = Scratch::new();
    if let Some((entries, strings)) = symtab {
        for entry in entries.chunks_exact(16) {
            // N_STAB records are debug records; N_TYPE must be N_SECT.
            let kind = *entry.get(4)?;
            if kind & 0xe0 != 0 || kind & 0x0e != 0x0e {
                continue;
            }
            let section = usize::from(*entry.get(5)?).checked_sub(1)?;
            let owner = sections.get(section)?;
            let address = le64(entry, 8)?;
            let name = string_at(strings, index(le32(entry, 0)?)?, &mut name_bytes)?;
            // Linkers attach synthetic image-header symbols to the first section
            // even though the header precedes its contents.
            if section == 0 && address < owner.address && Some(address) == image_header {
                continue;
            }
            if address.checked_sub(owner.address)? > owner.size {
                return None;
            }
            if !name.is_empty() {
                if symbols.len() >= MAX_REPORT_ROWS - sections.len() {
                    return None;
                }
                symbols.push(Symbol { name, section, address, size: None });
            }
        }
    }
    rows(total, Format::MachO, sections, symbols, materialized)
}

fn elf<'a>(bytes: &[u8], total: u64) -> Option<Guarded<'a, SizeReport>> using alloc: Alloc<'a> {
    const SHT_SYMTAB: u32 = 2;
    const SHT_STRTAB: u32 = 3;
    const SHT_NOBITS: u32 = 8;
    const SHT_DYNSYM: u32 = 11;
    const SHT_SYMTAB_SHNDX: u32 = 18;
    const SHN_LORESERVE: u16 = 0xff00;
    const SHN_XINDEX: u16 = 0xffff;
    const ET_REL: u16 = 1;
    if bytes.get(4..7)? != [2, 1, 1] {
        return None;
    }
    let header = span(bytes, 0, 64)?;
    let header_len = usize::from(le16(header, 52)?);
    if le32(header, 20)? != 1 || !(64..=bytes.len()).contains(&header_len) {
        return None;
    }
    let program_count = le16(header, 56)?;
    let program_headers = |count: usize| {
        if count == 0 {
            return Some(());
        }
        let Ok(offset) = usize::try_from(le64(header, 32)?) else { return None };
        let stride = usize::from(le16(header, 54)?);
        if offset < header_len || stride < 56 {
            return None;
        }
        for entry in table(bytes, offset, count, stride)?.chunks_exact(stride) {
            if le32(entry, 0)? != 0 {
                let size = le64(entry, 32)?;
                if size != 0 {
                    file_span(bytes, le64(entry, 8)?, size)?;
                }
            }
        }
        Some(())
    };
    let section_at = usize::try_from(le64(header, 40)?).ok()?;
    let stride = usize::from(le16(header, 58)?);
    let count = usize::from(le16(header, 60)?);
    let names_at = le16(header, 62)?;
    if program_count != u16::MAX {
        program_headers(usize::from(program_count))?;
    }
    if section_at == 0 {
        if program_count == u16::MAX {
            return None;
        }
        return (count == 0 && names_at == 0).then(|| SizeReport::new(total, Format::Elf, alloc));
    }
    if section_at < header_len || stride < 64 {
        return None;
    }
    let first = span(bytes, section_at, stride)?;
    let count = if count == 0 { usize::try_from(le64(first, 32)?).ok()? } else { count };
    let names_at = if names_at == SHN_XINDEX { index(le32(first, 40)?)? } else { usize::from(names_at) };
    if count == 0 || count - 1 > MAX_REPORT_ROWS || le32(first, 4)? != 0 {
        return None;
    }
    if program_count == u16::MAX {
        let extended_count = index(le32(first, 44)?)?;
        if extended_count < usize::from(u16::MAX) {
            return None;
        }
        program_headers(extended_count)?;
    }
    let headers = table(bytes, section_at, count, stride)?;
    let section_header = |section: usize| span(headers, section.checked_mul(stride)?, stride);
    let section_data = |header: &[u8]| file_span(bytes, le64(header, 24)?, le64(header, 32)?);
    let strings = |section: usize| {
        let header = section_header(section)?;
        if le32(header, 4)? != SHT_STRTAB {
            return None;
        }
        section_data(header)
    };
    let names = if names_at == 0 { None } else { Some(strings(names_at)?) };
    let mut name_bytes = name_budget(bytes.len());
    let mut materialized = name_bytes;
    let mut sections = Scratch::new();
    let mut extended = Scratch::new();
    extended.resize(count, None);
    for (number, header) in headers.chunks_exact(stride).enumerate().skip(1) {
        let kind = le32(header, 4)?;
        let size = le64(header, 32)?;
        let address = le64(header, 16)?;
        address.checked_add(size)?;
        let name = match names {
            Some(names) => string_at(names, index(le32(header, 0)?)?, &mut name_bytes)?,
            None => b"",
        };
        let mut name = display_name(name);
        if name.0.is_empty() {
            format_into(&mut name.0, format_args!("section #{number}"));
        }
        if kind != SHT_NOBITS && size != 0 {
            section_data(header)?;
        }
        if kind == SHT_SYMTAB_SHNDX {
            let linked = index(le32(header, 40)?)?;
            if le64(header, 56)? != 4
                || !matches!(le32(section_header(linked)?, 4)?, SHT_SYMTAB | SHT_DYNSYM)
            {
                return None;
            }
            let entry = extended.get_mut(linked)?;
            if entry.replace(section_data(header)?).is_some() {
                return None;
            }
        }
        materialized = materialized.checked_sub(name.as_str().len())?;
        sections.push(Section { name, address, size });
    }
    // Overlapping ELF symbol tables must not multiply work per file byte.
    let mut symbol_bytes = bytes.len();
    let relocatable = le16(header, 16)? == ET_REL;
    let mut symbols = Scratch::new();
    for (number, header) in headers.chunks_exact(stride).enumerate().skip(1) {
        if !matches!(le32(header, 4)?, SHT_SYMTAB | SHT_DYNSYM) {
            continue;
        }
        let entries = section_data(header)?;
        symbol_bytes = symbol_bytes.checked_sub(entries.len())?;
        let stride = usize::try_from(le64(header, 56)?).ok()?;
        if stride < 24 || entries.len() % stride != 0 {
            return None;
        }
        let extended = *extended.get(number)?;
        if extended.is_some_and(|table| entries.len() / stride * 4 != table.len()) {
            return None;
        }
        let strings = strings(index(le32(header, 40)?)?)?;
        for (symbol, entry) in entries.chunks_exact(stride).enumerate() {
            let string_offset = index(le32(entry, 0)?)?;
            let raw_section = le16(entry, 6)?;
            let name: &[u8] = if string_offset == 0 {
                &[]
            } else {
                string_at(strings, string_offset, &mut name_bytes)?
            };
            if raw_section == 0 {
                continue;
            }
            let section = match raw_section {
                SHN_XINDEX => index(le32(extended?, symbol.checked_mul(4)?)?)?,
                SHN_LORESERVE.. => continue,
                section => usize::from(section),
            }.checked_sub(1)?;
            let owner = sections.get(section)?;
            let value = le64(entry, 8)?;
            let address = if relocatable { owner.address.checked_add(value)? } else { value };
            let size = le64(entry, 16)?;
            address.checked_add(size)?;
            // Linked TLS addresses are block offsets, not virtual addresses.
            // In a relocatable object all values are section relative.
            if size > owner.size || (relocatable && size != 0 && value > owner.size - size) {
                return None;
            }
            if !name.is_empty() {
                if symbols.len() >= MAX_REPORT_ROWS - sections.len() {
                    return None;
                }
                symbols.push(Symbol { name, section, address, size: Some(size) });
            }
        }
    }
    rows(total, Format::Elf, sections, symbols, materialized)
}

fn pe<'a>(bytes: &[u8], total: u64) -> Option<Guarded<'a, SizeReport>> using alloc: Alloc<'a> {
    let signature = index(le32(bytes, 0x3c)?)?;
    if signature < 64 || span(bytes, signature, 4)? != b"PE\0\0" {
        return None;
    }
    let coff = span(bytes, signature.checked_add(4)?, 20)?;
    let optional_at = signature.checked_add(24)?;
    let optional = span(bytes, optional_at, usize::from(le16(coff, 16)?))?;
    let (format, directories_at) = match le16(optional, 0)? {
        0x20b => (Format::Pe32Plus, 112),
        0x10b => (Format::Pe32, 96),
        _ => return None,
    };
    table(optional, directories_at, index(le32(optional, directories_at - 4)?)?, 8)?;
    let num_symbols = index(le32(coff, 12)?)?;
    let symbols_at = index(le32(coff, 8)?)?;
    let (entries, strings): (&[u8], &[u8]) = if symbols_at == 0 {
        if num_symbols != 0 {
            return None;
        }
        (&[], &[])
    } else {
        let entries = table(bytes, symbols_at, num_symbols, 18)?;
        let strings_at = symbols_at.checked_add(entries.len())?;
        let len = index(le32(bytes, strings_at)?)?;
        // The size covers its own four-byte field, even when there are no long names.
        if len < 4 {
            return None;
        }
        (entries, span(bytes, strings_at, len)?)
    };
    let section_headers = table(bytes, optional_at.checked_add(optional.len())?, usize::from(le16(coff, 2)?), 40)?;
    let mut name_bytes = name_budget(bytes.len());
    let mut materialized = name_bytes;
    let mut sections = Scratch::new();
    for (number, entry) in section_headers.chunks_exact(40).enumerate() {
        let short = fixed_name(span(entry, 0, 8)?);
        let name = if let Some(offset) = short.strip_prefix(b"/") {
            if offset.is_empty() || !offset.iter().all(u8::is_ascii_digit) {
                return None;
            }
            let offset = core::str::from_utf8(offset).ok()?.parse::<usize>().ok()?;
            coff_string(strings, offset, &mut name_bytes)?
        } else {
            short
        };
        let virtual_size = le32(entry, 8)?;
        let raw_size = le32(entry, 16)?;
        if raw_size != 0 {
            span(bytes, index(le32(entry, 20)?)?, index(raw_size)?)?;
        }
        let address = u64::from(le32(entry, 12)?);
        let size = u64::from(if virtual_size == 0 { raw_size } else { virtual_size });
        let mut name = display_name(name);
        if name.0.is_empty() {
            format_into(&mut name.0, format_args!("section #{}", number + 1));
        }
        materialized = materialized.checked_sub(name.as_str().len())?;
        sections.push(Section { name, address, size });
    }
    let mut symbols = Scratch::new();
    let mut entries = entries.chunks_exact(18);
    while let Some(entry) = entries.next() {
        let num_aux = usize::from(*entry.get(17)?);
        if num_aux > entries.len() {
            return None;
        }
        let last_aux = if num_aux == 0 { None } else { entries.nth(num_aux - 1) };
        let raw_section = le16(entry, 12)?;
        let class = *entry.get(16)?;
        // Negative section numbers are absolute or debug symbols. Undefined symbols use 0.
        // External, static, label and undefined-label classes may name section addresses.
        if !(1..=0x7fff).contains(&raw_section) || !matches!(class, 2 | 3 | 6 | 7) {
            continue;
        }
        let section = usize::from(raw_section) - 1;
        let owner = sections.get(section)?;
        let value = u64::from(le32(entry, 8)?);
        if value > owner.size {
            return None;
        }
        let name = if le32(entry, 0)? == 0 {
            coff_string(strings, index(le32(entry, 4)?)?, &mut name_bytes)?
        } else {
            fixed_name(span(entry, 0, 8)?)
        };
        let kind = le16(entry, 14)?;
        // A static symbol with an auxiliary section-definition record describes a section.
        if name.is_empty() || (class == 3 && num_aux != 0 && kind == 0 && value == 0) {
            continue;
        }
        let explicit = if class == 2 && kind & 0x30 == 0x20 && num_aux == 1 {
            let size = u64::from(le32(last_aux?, 4)?);
            if size > owner.size - value {
                return None;
            }
            (size != 0).then_some(size)
        } else {
            None
        };
        let address = owner.address.checked_add(value)?;
        if symbols.len() >= MAX_REPORT_ROWS - sections.len() {
            return None;
        }
        symbols.push(Symbol { name, section, address, size: explicit });
    }
    rows(total, format, sections, symbols, materialized)
}

fn coff_string<'b>(strings: &'b [u8], offset: usize, remaining: &mut usize) -> Option<&'b [u8]> {
    if offset < 4 {
        return None;
    }
    string_at(strings, offset, remaining)
}

#[cfg(test)]
mod tests {
    use blaze_own::Erased;
    use bstd::mem::{Frame, Tag};

    use super::{Format, MAX_NAME_BYTES, Scratch, analyze, string_at};

    fn put(bytes: &mut [u8], at: usize, value: &[u8]) {
        bytes[at..at + value.len()].copy_from_slice(value);
    }

    fn put16(bytes: &mut [u8], at: usize, value: u16) {
        put(bytes, at, &value.to_le_bytes());
    }

    fn put32(bytes: &mut [u8], at: usize, value: u32) {
        put(bytes, at, &value.to_le_bytes());
    }

    fn put64(bytes: &mut [u8], at: usize, value: u64) {
        put(bytes, at, &value.to_le_bytes());
    }

    #[test]
    fn repeated_suffix_lookups_charge_each_scan_and_terminator() {
        let mut remaining = 7;
        let table = b"abc\0";
        assert_eq!(string_at(table, 0, &mut remaining), Some(&table[..3]));
        assert!(string_at(table, 0, &mut remaining).is_none());
        assert_eq!(string_at(table, 1, &mut remaining), Some(&table[1..3]));
        assert_eq!(remaining, 0);
    }

    #[test]
    fn one_long_name_cannot_consume_the_whole_table_budget() {
        let Ok(frame) = Frame::with_reserve(4 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        with alloc = erased.handle() {
            let mut table = Scratch::new();
            table.resize(MAX_NAME_BYTES + 1, b'a');
            table.push(0);
            let mut remaining = table.len();
            assert!(string_at(table.as_slice(), 0, &mut remaining).is_none());
            assert_eq!(remaining, table.len());
            assert_eq!(string_at(table.as_slice(), 1, &mut remaining).map(|name| name.len()), Some(MAX_NAME_BYTES));
        }
    }

    #[test]
    fn macho_infers_extents_from_unsorted_defined_symbols_within_the_section() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let mut bytes = [0; 294];
        put32(&mut bytes, 0, 0xfeedfacf);
        put32(&mut bytes, 4, 0x01000007); // CPU_TYPE_X86_64
        put32(&mut bytes, 8, 3); // CPU_SUBTYPE_X86_64_ALL
        put32(&mut bytes, 12, 1); // MH_OBJECT
        put32(&mut bytes, 16, 2);
        put32(&mut bytes, 20, 176);

        put32(&mut bytes, 32, 0x19);
        put32(&mut bytes, 36, 152);
        put64(&mut bytes, 56, 0x1000); // Segment vmaddr
        put64(&mut bytes, 64, 24); // Segment vmsize
        put64(&mut bytes, 72, 208); // Segment fileoff
        put64(&mut bytes, 80, 24); // Segment filesize
        put32(&mut bytes, 96, 1);
        put(&mut bytes, 104, b"__text");
        put(&mut bytes, 120, b"__TEXT");
        put64(&mut bytes, 136, 0x1000);
        put64(&mut bytes, 144, 24);
        put32(&mut bytes, 152, 208);

        put32(&mut bytes, 184, 2);
        put32(&mut bytes, 188, 24);
        put32(&mut bytes, 192, 232);
        put32(&mut bytes, 196, 3);
        put32(&mut bytes, 200, 280);
        put32(&mut bytes, 204, 14);
        put(&mut bytes, 280, b"\0_a\0_b\0_debug\0");

        for (at, name, kind, value) in [
            (232, 4, 0x0f, 0x1009),
            (248, 7, 0x2e, 0x1004), // N_STAB, cannot shorten _a.
            (264, 1, 0x0f, 0x1000),
        ] {
            put32(&mut bytes, at, name);
            bytes[at + 4] = kind;
            bytes[at + 5] = 1;
            put64(&mut bytes, at + 8, value);
        }

        let Some(report) = analyze(&bytes, erased.handle()) else { panic!("Mach-O") };
        assert!(matches!(report.0.format, Format::MachO));
        assert_eq!(report.0.sections.len(), 1);
        assert_eq!(report.0.sections[0].name.as_str(), "__TEXT,__text");
        assert_eq!(report.0.sections[0].bytes, 24);
        assert_eq!(report.0.symbols.len(), 2);
        assert_eq!((report.0.symbols[0].name.as_str(), report.0.symbols[0].bytes), ("_a", 9));
        assert_eq!((report.0.symbols[1].name.as_str(), report.0.symbols[1].bytes), ("_b", 15));
        assert!(analyze(&bytes[..bytes.len() - 1], erased.handle()).is_none());
        put64(&mut bytes, 240, 0x1019);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put64(&mut bytes, 240, 0x1009);
        put64(&mut bytes, 72, u64::MAX);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put64(&mut bytes, 72, 208);
        put32(&mut bytes, 36, 184);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put32(&mut bytes, 36, 0);
        assert!(analyze(&bytes, erased.handle()).is_none());
    }

    #[test]
    fn elf_reads_symbol_sizes_and_names_from_linked_sections() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let mut bytes = [0; 532];
        put(&mut bytes, 0, b"\x7fELF\x02\x01\x01");
        put16(&mut bytes, 16, 1); // ET_REL
        put16(&mut bytes, 18, 62); // EM_X86_64
        put32(&mut bytes, 20, 1);
        put64(&mut bytes, 40, 64);
        put16(&mut bytes, 52, 64);
        put16(&mut bytes, 58, 64);
        put16(&mut bytes, 60, 5);
        put16(&mut bytes, 62, 2);

        let section_names = b"\0.text\0.shstrtab\0.symtab\0.strtab\0";
        let Ok(section_names_len) = u64::try_from(section_names.len()) else { panic!("section name table size") };
        for (at, name, kind, data, size) in [
            (128, 1, 1, 384, 24),
            (192, 7, 3, 408, section_names_len),
            (256, 17, 2, 448, 72),
            (320, 25, 3, 520, 12),
        ] {
            put32(&mut bytes, at, name);
            put32(&mut bytes, at + 4, kind);
            put64(&mut bytes, at + 24, data);
            put64(&mut bytes, at + 32, size);
            put64(&mut bytes, at + 48, 1);
        }
        put64(&mut bytes, 136, 6); // SHF_ALLOC | SHF_EXECINSTR
        put32(&mut bytes, 296, 4); // sh_link -> .strtab
        put32(&mut bytes, 300, 1); // sh_info -> first non-local symbol
        put64(&mut bytes, 312, 24);
        put(&mut bytes, 408, section_names);
        put(&mut bytes, 520, b"\0alpha\0beta\0");
        for (at, name, value, size) in [(472, 1, 0, 6), (496, 7, 10, 9)] {
            put32(&mut bytes, at, name);
            bytes[at + 4] = 0x12; // STB_GLOBAL | STT_FUNC
            put16(&mut bytes, at + 6, 1);
            put64(&mut bytes, at + 8, value);
            put64(&mut bytes, at + 16, size);
        }

        let Some(report) = analyze(&bytes, erased.handle()) else { panic!("ELF") };
        assert!(matches!(report.0.format, Format::Elf));
        assert_eq!(report.0.sections.len(), 4);
        assert_eq!((report.0.sections[0].name.as_str(), report.0.sections[0].bytes), (".text", 24));
        assert_eq!(report.0.symbols.len(), 2);
        assert_eq!((report.0.symbols[0].name.as_str(), report.0.symbols[0].bytes), ("alpha", 6));
        assert_eq!((report.0.symbols[1].name.as_str(), report.0.symbols[1].bytes), ("beta", 9));
        assert!(analyze(&bytes[..bytes.len() - 1], erased.handle()).is_none());
        put64(&mut bytes, 488, u64::MAX);
        put64(&mut bytes, 480, 1);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put64(&mut bytes, 488, 6);
        put64(&mut bytes, 480, 0);
        put16(&mut bytes, 56, 1);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put16(&mut bytes, 56, u16::MAX);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put16(&mut bytes, 56, 0);
        put32(&mut bytes, 296, 5);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put32(&mut bytes, 296, 4);
        put32(&mut bytes, 472, 12);
        assert!(analyze(&bytes, erased.handle()).is_none());
    }

    #[test]
    fn pe_resolves_long_coff_names_and_uses_explicit_or_inferred_sizes() {
        let Ok(frame) = Frame::with_reserve(1 << 20, Tag::Other) else { panic!("frame") };
        let erased = Erased::new(&frame);
        let mut bytes = [0; 1094];
        put(&mut bytes, 0, b"MZ");
        put32(&mut bytes, 0x3c, 0x80);
        put(&mut bytes, 0x80, b"PE\0\0");
        put16(&mut bytes, 0x84, 0x8664);
        put16(&mut bytes, 0x86, 1);
        put32(&mut bytes, 0x8c, 1024);
        put32(&mut bytes, 0x90, 3);
        put16(&mut bytes, 0x94, 112);
        put16(&mut bytes, 0x96, 2); // IMAGE_FILE_EXECUTABLE_IMAGE
        put16(&mut bytes, 0x98, 0x20b);
        put32(&mut bytes, 0xa8, 0x1000); // AddressOfEntryPoint
        put32(&mut bytes, 0xac, 0x1000); // BaseOfCode
        put64(&mut bytes, 0xb0, 0x140000000); // ImageBase
        put32(&mut bytes, 0xb8, 0x1000); // SectionAlignment
        put32(&mut bytes, 0xbc, 512); // FileAlignment
        put32(&mut bytes, 0xd0, 0x2000); // SizeOfImage
        put32(&mut bytes, 0xd4, 512); // SizeOfHeaders
        put16(&mut bytes, 0xdc, 3); // IMAGE_SUBSYSTEM_WINDOWS_CUI
        put(&mut bytes, 264, b".text");
        put32(&mut bytes, 272, 24);
        put32(&mut bytes, 276, 0x1000);
        put32(&mut bytes, 280, 512); // File allocation includes alignment padding.
        put32(&mut bytes, 284, 512);
        put32(&mut bytes, 300, 0x60000020);

        put32(&mut bytes, 1028, 4); // Long name offset in the COFF string table.
        put16(&mut bytes, 1036, 1);
        put16(&mut bytes, 1038, 0x20);
        bytes[1040] = 2;
        bytes[1041] = 1;
        put32(&mut bytes, 1046, 5); // Function auxiliary TotalSize.
        put(&mut bytes, 1060, b"tail");
        put32(&mut bytes, 1068, 8);
        put16(&mut bytes, 1072, 1);
        bytes[1076] = 2;
        put32(&mut bytes, 1078, 16);
        put(&mut bytes, 1082, b"long_symbol\0");

        let Some(report) = analyze(&bytes, erased.handle()) else { panic!("PE32+") };
        assert!(matches!(report.0.format, Format::Pe32Plus));
        assert_eq!(report.0.sections.len(), 1);
        assert_eq!((report.0.sections[0].name.as_str(), report.0.sections[0].bytes), (".text", 24));
        assert_eq!(report.0.symbols.len(), 2);
        assert_eq!((report.0.symbols[0].name.as_str(), report.0.symbols[0].bytes), ("long_symbol", 5));
        assert_eq!((report.0.symbols[1].name.as_str(), report.0.symbols[1].bytes), ("tail", 16));
        assert!(analyze(&bytes[..bytes.len() - 1], erased.handle()).is_none());
        put32(&mut bytes, 1046, 25);
        assert!(analyze(&bytes, erased.handle()).is_none());
        put32(&mut bytes, 1046, 5);
        bytes[1041] = 3;
        assert!(analyze(&bytes, erased.handle()).is_none());
        bytes[1041] = 1;
        put(&mut bytes, 264, b"/16\0\0\0\0\0");
        assert!(analyze(&bytes, erased.handle()).is_none());
    }
}
