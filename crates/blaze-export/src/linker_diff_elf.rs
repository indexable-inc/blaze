//! ELF64 section, program header, and dynamic table inspection.

use super::{
    BinaryImage, DiffError, NameBudget, RelocInfo, SectionInfo, SymbolInfo, SymbolKind,
    disjoint, range, sort_linear_by, tail, zstr,
};
use crate::bytes::{rd_u16, rd_u32, rd_u64};
use crate::par::usize_to_u64;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{String, Vec};

const ROW_FIELD: DiffError = DiffError::Malformed("ELF table row");
const HEADER_FIELD: DiffError = DiffError::Malformed("ELF header");
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_NOTE: u32 = 4;
const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;
const SHT_DYNSYM: u32 = 11;
const SHF_ALLOC: u64 = 2;
const SHF_TLS: u64 = 0x400;
const DT_NULL: u64 = 0;
const DT_NEEDED: u64 = 1;
const DT_PLTRELSZ: u64 = 2;
const DT_HASH: u64 = 4;
const DT_STRTAB: u64 = 5;
const DT_SYMTAB: u64 = 6;
const DT_RELA: u64 = 7;
const DT_RELASZ: u64 = 8;
const DT_RELAENT: u64 = 9;
const DT_STRSZ: u64 = 10;
const DT_SYMENT: u64 = 11;
const DT_PLTREL: u64 = 20;
const DT_JMPREL: u64 = 23;
const DT_GNU_HASH: u64 = 0x6fff_fef5;
const SYMBOL_SIZE: u64 = 24;
const RELA_SIZE: u64 = 24;
const NO_SYMBOLS: Table<'static> = Table { bytes: &[], entry_size: 24 };

#[derive(Clone, Copy)]
struct Table<'a> {
    bytes: &'a [u8],
    entry_size: usize,
}

impl<'a> Table<'a> {
    fn new(file: &'a [u8], at: u64, size: u64, count: u64, minimum: u64, field: &'static str) -> Result<Self, DiffError> {
        if count == 0 {
            return Ok(Self { bytes: &[], entry_size: usize::try_from(minimum).map_err(|cause| DiffError::Integer { field, cause })? });
        }
        if size < minimum {
            return Err(DiffError::Malformed(field));
        }
        let len = count.checked_mul(size).ok_or(DiffError::Malformed(field))?;
        Ok(Self {
            bytes: range(file, at, len, field)?,
            entry_size: usize::try_from(size).map_err(|cause| DiffError::Integer { field, cause })?,
        })
    }

    fn rows(self) -> core::slice::ChunksExact<'a, u8> {
        self.bytes.chunks_exact(self.entry_size)
    }

    fn row(self, index: u32) -> Result<&'a [u8], DiffError> {
        let size = usize_to_u64(self.entry_size);
        let offset = u64::from(index).checked_mul(size).ok_or(DiffError::Malformed("ELF table index"))?;
        range(self.bytes, offset, size, "ELF table index")
    }
}

pub(super) fn parse(file: &[u8], image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let header = range(file, 0, 64, "ELF header")?;
    if header.get(4) != Some(&2) || header.get(5) != Some(&1) {
        return Err(DiffError::Unsupported("ELF class or byte order"));
    }
    image.machine = u32::from(rd_u16(header, 18).ok_or(HEADER_FIELD)?);
    image.entry = rd_u64(header, 24).ok_or(HEADER_FIELD)?;
    let phoff = rd_u64(header, 32).ok_or(HEADER_FIELD)?;
    let shoff = rd_u64(header, 40).ok_or(HEADER_FIELD)?;
    let section_zero = if shoff == 0 { None } else { Some(range(file, shoff, 64, "ELF section zero")?) };
    let phnum = match rd_u16(header, 56).ok_or(HEADER_FIELD)? {
        0xffff => u64::from(rd_u32(section_zero.ok_or(DiffError::Malformed("ELF extended program count"))?, 44).ok_or(DiffError::Malformed("ELF section zero"))?),
        n => u64::from(n),
    };
    let shnum = match rd_u16(header, 60).ok_or(HEADER_FIELD)? {
        0 => if let Some(row) = section_zero { rd_u64(row, 32).ok_or(ROW_FIELD)? } else { 0 },
        n => u64::from(n),
    };
    let shstrndx = match rd_u16(header, 62).ok_or(HEADER_FIELD)? {
        0xffff => rd_u32(section_zero.ok_or(DiffError::Malformed("ELF extended string index"))?, 40).ok_or(DiffError::Malformed("ELF section zero"))?,
        n => u32::from(n),
    };
    let programs = Table::new(file, phoff, u64::from(rd_u16(header, 54).ok_or(HEADER_FIELD)?), phnum, 56, "ELF program headers")?;
    let sections = Table::new(file, shoff, u64::from(rd_u16(header, 58).ok_or(HEADER_FIELD)?), shnum, 64, "ELF section headers")?;
    let mut budget = NameBudget::new(file);
    let mut extents = LinearGuard::new(Vec::new(), move |v: Vec<(bool, u64, u64)>| v.drop_with(alloc));
    let mut rela_ranges = LinearGuard::new(Vec::new(), move |v: Vec<(u64, u64)>| v.drop_with(alloc));
    // Within one file-to-VM translation, suffix minima answer whether any
    // section starting at or after the load start also ends inside the load.
    let mut spans = LinearGuard::new(Vec::new(), move |v: Vec<(i128, u64, u64)>| v.drop_with(alloc));
    for section in sections.rows().skip(1) {
        let align = rd_u64(section, 48).ok_or(DiffError::Malformed("ELF section field"))?.max(1); // ELF permits zero for no constraint.
        let addr = rd_u64(section, 16).ok_or(DiffError::Malformed("ELF section field"))?;
        let size = rd_u64(section, 32).ok_or(DiffError::Malformed("ELF section field"))?;
        let flags = rd_u64(section, 8).ok_or(DiffError::Malformed("ELF section field"))?;
        let stored = rd_u32(section, 4).ok_or(DiffError::Malformed("ELF section field"))? != SHT_NOBITS;
        if !align.is_power_of_two() || addr % align != 0 {
            return Err(DiffError::Malformed("ELF section alignment"));
        }
        if size == 0 {
            continue;
        }
        // Relocatable files have section-relative addresses. TLS BSS belongs
        // to the TLS template and may share addresses with ordinary data.
        if rd_u16(header, 16).ok_or(HEADER_FIELD)? != 1 && flags & SHF_ALLOC != 0 && (stored || flags & SHF_TLS == 0) {
            extents.push((true, addr, addr.checked_add(size).ok_or(DiffError::Malformed("ELF section address"))?));
        }
        if stored {
            let offset = rd_u64(section, 24).ok_or(DiffError::Malformed("ELF section field"))?;
            let end = offset.checked_add(size).ok_or(DiffError::Malformed("ELF section extent"))?;
            extents.push((false, offset, end));
            if flags & SHF_ALLOC != 0 {
                spans.push((i128::from(addr) - i128::from(offset), offset, end));
            }
        }
    }
    disjoint(extents.as_mut_slice(), "overlapping ELF sections")?;
    extents.clear();
    for row in programs.rows() {
        if rd_u32(row, 0).ok_or(ROW_FIELD)? != PT_LOAD { continue; }
        let offset = rd_u64(row, 8).ok_or(ROW_FIELD)?;
        let addr = rd_u64(row, 16).ok_or(ROW_FIELD)?;
        let size = rd_u64(row, 32).ok_or(ROW_FIELD)?;
        let mem = rd_u64(row, 40).ok_or(ROW_FIELD)?;
        let align = rd_u64(row, 48).ok_or(ROW_FIELD)?.max(1);
        if !align.is_power_of_two() || addr % align != offset % align || size > mem {
            return Err(DiffError::Malformed("ELF load alignment or size"));
        }
        if mem != 0 {
            extents.push((true, addr, addr.checked_add(mem).ok_or(DiffError::Malformed("ELF load address"))?));
        }
        if size != 0 {
            extents.push((false, offset, offset.checked_add(size).ok_or(DiffError::Malformed("ELF load extent"))?));
        }
    }
    disjoint(extents.as_mut_slice(), "overlapping ELF loads")?;
    spans.as_mut_slice().sort_unstable();
    let mut next = None;
    for (translation, _, end) in spans.as_mut_slice().iter_mut().rev() {
        if let Some((key, limit)) = next {
            if *translation == key {
                *end = (*end).min(limit);
            }
        }
        next = Some((*translation, *end));
    }
    let mut load_index = 0u32;
    for row in programs.rows() {
        let offset = rd_u64(row, 8).ok_or(ROW_FIELD)?;
        let size = rd_u64(row, 32).ok_or(ROW_FIELD)?;
        match rd_u32(row, 0).ok_or(ROW_FIELD)? {
            PT_LOAD => {
                let bytes = range(file, offset, size, "ELF load bytes")?;
                let vaddr = rd_u64(row, 16).ok_or(ROW_FIELD)?;
                let translation = i128::from(vaddr) - i128::from(offset);
                let first = spans.partition_point(|&(t, start, _)| (t, start) < (translation, offset));
                let covered = spans.get(first).map_or(false, |&(t, _, end)| t == translation && end <= offset + size);
                if !covered {
                    image.sections.push(SectionInfo {
                        flags: u64::from(rd_u32(row, 4).ok_or(ROW_FIELD)?),
                        align: rd_u64(row, 48).ok_or(ROW_FIELD)?,
                        name: load_name(load_index),
                        vaddr,
                        file_offset: offset,
                        size,
                        content_blake3: blaze_ids::b3::hash(bytes),
                    });
                }
                load_index = load_index.checked_add(1).ok_or(DiffError::Unsupported("ELF load count"))?;
            }
            PT_NOTE => notes(range(file, offset, size, "ELF PT_NOTE")?, image)?,
            _ => {}
        }
    }
    let names = if shstrndx == 0 { &[] } else { section_bytes(file, sections.row(shstrndx)?)? };
    for row in sections.rows().skip(1) {
        let kind = rd_u32(row, 4).ok_or(ROW_FIELD)?;
        let offset = rd_u64(row, 24).ok_or(ROW_FIELD)?;
        let size = rd_u64(row, 32).ok_or(ROW_FIELD)?;
        let bytes = if kind == SHT_NOBITS { &[] } else { section_bytes(file, row)? };
        let name = if names.is_empty() { "" } else { zstr(tail(names, u64::from(rd_u32(row, 0).ok_or(ROW_FIELD)?), "ELF section name")?)? };
        budget.charge(name.len())?;
        image.sections.push(SectionInfo {
            flags: rd_u64(row, 8).ok_or(ROW_FIELD)?,
            align: rd_u64(row, 48).ok_or(ROW_FIELD)?,
            vaddr: rd_u64(row, 16).ok_or(ROW_FIELD)?,
            name: String::from_str(name),
            file_offset: offset,
            size,
            content_blake3: if kind == SHT_NOBITS { [0; 32] } else { blaze_ids::b3::hash(bytes) },
        });
        match kind {
            SHT_NOTE => notes(bytes, image)?,
            SHT_DYNSYM | SHT_SYMTAB => {
                let (symbols, strings) = symbol_table(file, sections, row)?;
                read_symbols(symbols, strings, image, &mut budget)?;
            }
            SHT_RELA => {
                let link = rd_u32(row, 40).ok_or(ROW_FIELD)?;
                let (symbols, strings): (Table<'_>, &[u8]) = if link == 0 {
                    (NO_SYMBOLS, &[])
                } else {
                    symbol_table(file, sections, sections.row(link)?)?
                };
                relocs(bytes, offset, rd_u64(row, 56).ok_or(ROW_FIELD)?, symbols, strings, &[], image, &mut budget)?;
                rela_ranges.push((offset, offset + size));
            }
            _ => {}
        }
    }
    let mut dynamic_header = None;
    for row in programs.rows() {
        if rd_u32(row, 0).ok_or(ROW_FIELD)? == PT_DYNAMIC && dynamic_header.replace(row).is_some() {
            return Err(DiffError::Malformed("multiple ELF dynamic segments"));
        }
    }
    if let Some(row) = dynamic_header {
        let dyn_bytes = range(file, rd_u64(row, 8).ok_or(ROW_FIELD)?, rd_u64(row, 32).ok_or(ROW_FIELD)?, "ELF dynamic table")?;
        dynamic(file, programs, sections, dyn_bytes, &mut rela_ranges, image, &mut budget)?;
    }
    dedup_relocs(&mut image.relocs)?;
    Ok(())
}

fn load_name(mut index: u32) -> String using alloc: Alloc<'_> {
    let mut digits = [0u8; 10];
    let mut count = 0;
    for digit in &mut digits {
        let [low, ..] = (index % 10).to_le_bytes();
        *digit = b'0' + low;
        count += 1;
        index /= 10;
        if index == 0 {
            break;
        }
    }
    let mut name = String::from_str("PT_LOAD#");
    for &digit in digits.iter().take(count).rev() {
        name.push(char::from(digit));
    }
    name
}

fn section_bytes<'a>(file: &'a [u8], row: &[u8]) -> Result<&'a [u8], DiffError> {
    range(file, rd_u64(row, 24).ok_or(ROW_FIELD)?, rd_u64(row, 32).ok_or(ROW_FIELD)?, "ELF section contents")
}

fn notes(mut bytes: &[u8], image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    while !bytes.is_empty() {
        range(bytes, 0, 12, "ELF note header")?;
        let name_len = u64::from(rd_u32(bytes, 0).ok_or(DiffError::Malformed("ELF note header"))?);
        let desc_len = u64::from(rd_u32(bytes, 4).ok_or(DiffError::Malformed("ELF note header"))?);
        let desc_at = 12 + ((name_len + 3) & !3);
        let name = range(bytes, 12, name_len, "ELF note name")?;
        let desc = range(bytes, desc_at, desc_len, "ELF note descriptor")?;
        if rd_u32(bytes, 8).ok_or(DiffError::Malformed("ELF note header"))? == 3 && name == b"GNU\0" && !image.integrity.build_id_present {
            image.integrity.uuid_or_build_id.extend_from_slice(desc);
            image.integrity.build_id_present = true;
        }
        bytes = tail(bytes, desc_at + ((desc_len + 3) & !3), "ELF note padding")?;
    }
    Ok(())
}

fn symbol_table<'a>(file: &'a [u8], sections: Table<'a>, header: &[u8]) -> Result<(Table<'a>, &'a [u8]), DiffError> {
    if !matches!(rd_u32(header, 4).ok_or(HEADER_FIELD)?, SHT_SYMTAB | SHT_DYNSYM) {
        return Err(DiffError::Malformed("ELF relocation symbol table link"));
    }
    let entry_size = rd_u64(header, 56).ok_or(HEADER_FIELD)?;
    let len = rd_u64(header, 32).ok_or(HEADER_FIELD)?;
    if entry_size < SYMBOL_SIZE || len % entry_size != 0 {
        return Err(DiffError::Malformed("ELF symbol entry size"));
    }
    let strings = section_bytes(file, sections.row(rd_u32(header, 40).ok_or(HEADER_FIELD)?)?)?;
    let table = Table::new(file, rd_u64(header, 24).ok_or(HEADER_FIELD)?, entry_size, len / entry_size, SYMBOL_SIZE, "ELF symbols")?;
    Ok((table, strings))
}

fn read_symbols(table: Table<'_>, strings: &[u8], image: &mut BinaryImage, budget: &mut NameBudget) -> Result<(), DiffError> using alloc: Alloc<'_> {
    for row in table.rows().skip(1) {
        let name = sym_name(row, strings)?;
        if name.is_empty() {
            continue;
        }
        budget.charge(name.len())?;
        let section = rd_u16(row, 6).ok_or(ROW_FIELD)?;
        let kind = if section == 0 {
            SymbolKind::Imported
        } else if *row.get(4).ok_or(ROW_FIELD)? >> 4 == 0 || matches!(*row.get(5).ok_or(ROW_FIELD)? & 3, 1 | 2) {
            SymbolKind::Local
        } else {
            SymbolKind::Exported
        };
        let addr = rd_u64(row, 8).ok_or(ROW_FIELD)?;
        let size = rd_u64(row, 16).ok_or(ROW_FIELD)?;
        let section_index = u32::from(section);
        image.symbols.push(SymbolInfo { name: String::from_str(name), addr, size, kind, section_index });
    }
    Ok(())
}

fn sym_name<'a>(symbol: &[u8], strings: &'a [u8]) -> Result<&'a str, DiffError> {
    let at = rd_u32(symbol, 0).ok_or(DiffError::Malformed("ELF symbol field"))?;
    if at == 0 { Ok("") } else { zstr(tail(strings, u64::from(at), "ELF symbol name")?) }
}

fn relocs(
    bytes: &[u8], file_offset: u64, entry_size: u64, symbols: Table<'_>, strings: &[u8],
    covered: &[(u64, u64)], image: &mut BinaryImage, budget: &mut NameBudget,
) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let stride = usize::try_from(RELA_SIZE).map_err(|cause| DiffError::Integer { field: "ELF RELA size", cause })?;
    if entry_size != RELA_SIZE || bytes.len() % stride != 0 {
        return Err(DiffError::Malformed("ELF RELA entry size"));
    }
    for (index, row) in bytes.chunks_exact(stride).enumerate() {
        let start = file_offset + usize_to_u64(index) * RELA_SIZE;
        let residue = start % RELA_SIZE;
        let prefix = covered.partition_point(|&(first, _)| (first % RELA_SIZE, first) <= (residue, start));
        let prior = covered.get(..prefix).ok_or(DiffError::Malformed("ELF relocation prefix"))?.last();
        if prior.map_or(false, |&(first, end)| first % RELA_SIZE == residue && start + RELA_SIZE <= end) {
            continue;
        }
        let offset = rd_u64(row, 0).ok_or(ROW_FIELD)?;
        // ELF64 little-endian r_info stores the kind followed by the symbol index.
        let kind = rd_u32(row, 8).ok_or(ROW_FIELD)?;
        let addend = i64::from_le_bytes(rd_u64(row, 16).ok_or(ROW_FIELD)?.to_le_bytes());
        let index = rd_u32(row, 12).ok_or(ROW_FIELD)?;
        let name = if index == 0 { "" } else { sym_name(symbols.row(index)?, strings)? };
        budget.charge_relocation(name.len())?;
        image.relocs.push(RelocInfo { offset, kind, symbol: String::from_str(name), addend, is_bind: index != 0 });
    }
    Ok(())
}

fn dedup_relocs(relocs: &mut Vec<RelocInfo>) -> Result<(), DiffError> using alloc: Alloc<'_> {
    if relocs.len() <= 1 {
        return Ok(());
    }
    sort_linear_by(relocs, |a, b| (a.offset, a.value()).cmp(&(b.offset, b.value())));
    // Compact in place. Swapping leaves every owned symbol initialized until
    // its duplicate reaches the tail, where we can release it exactly once.
    let invalid = DiffError::Malformed("ELF relocation order");
    let mut kept = 1usize;
    for read in 1..relocs.len() {
        let (prefix, rest) = crate::bytes::split_mut(relocs.as_mut_slice(), read).ok_or(invalid)?;
        let (unique, duplicates) = crate::bytes::split_mut(prefix, kept).ok_or(invalid)?;
        let prev = unique.last().ok_or(invalid)?;
        let [item, ..] = rest else { return Err(invalid) };
        if prev.offset != item.offset || prev.value() != item.value() {
            if let [first, ..] = duplicates {
                blaze_own::swap_linear(first, item);
            }
            kept += 1;
        }
    }
    while relocs.len() > kept {
        relocs.pop().ok_or(invalid)?.drop_with(alloc);
    }
    Ok(())
}

fn load_bytes<'a>(file: &'a [u8], programs: Table<'_>, addr: u64) -> Result<(&'a [u8], u64), DiffError> {
    for row in programs.rows() {
        if rd_u32(row, 0).ok_or(ROW_FIELD)? != PT_LOAD { continue; }
        let Some(delta) = addr.checked_sub(rd_u64(row, 16).ok_or(ROW_FIELD)?) else { continue };
        let len = rd_u64(row, 32).ok_or(ROW_FIELD)?;
        if delta < len {
            let offset = rd_u64(row, 8).ok_or(ROW_FIELD)?.checked_add(delta).ok_or(DiffError::Malformed("ELF load file offset"))?;
            return Ok((range(file, offset, len - delta, "ELF dynamic data")?, offset));
        }
    }
    Err(DiffError::Malformed("ELF dynamic address"))
}

fn dynamic(
    file: &[u8], programs: Table<'_>, sections: Table<'_>, bytes: &[u8],
    rela_ranges: &mut Vec<(u64, u64)>, image: &mut BinaryImage, budget: &mut NameBudget,
) -> Result<(), DiffError> using alloc: Alloc<'_> {
    if bytes.len() % 16 != 0 {
        return Err(DiffError::Malformed("ELF dynamic entries"));
    }
    let terminator = bytes.chunks_exact(16).position(|row| rd_u64(row, 0) == Some(DT_NULL))
        .ok_or(DiffError::Malformed("ELF DT_NULL terminator"))?;
    let entries = || bytes.chunks_exact(16).take(terminator);
    let tag = |key| -> Result<Option<u64>, DiffError> {
        for row in entries() {
            if rd_u64(row, 0).ok_or(ROW_FIELD)? == key {
                return Ok(Some(rd_u64(row, 8).ok_or(ROW_FIELD)?));
            }
        }
        Ok(None)
    };
    let strings = if let Some(addr) = tag(DT_STRTAB)? {
        let (load, _) = load_bytes(file, programs, addr)?;
        range(load, 0, tag(DT_STRSZ)?.ok_or(DiffError::Malformed("ELF DT_STRSZ"))?, "ELF dynamic strings")?
    } else {
        &[]
    };
    for row in entries() {
        if rd_u64(row, 0).ok_or(ROW_FIELD)? != DT_NEEDED { continue; }
        let offset = rd_u64(row, 8).ok_or(ROW_FIELD)?;
        let name = zstr(tail(strings, offset, "ELF DT_NEEDED name")?)?;
        budget.charge(name.len())?;
        image.dylibs.push(String::from_str(name));
    }
    let sysv_count = if let Some(addr) = tag(DT_HASH)? {
        let (hash, _) = load_bytes(file, programs, addr)?;
        let header = range(hash, 0, 8, "ELF DT_HASH header")?;
        let buckets = u64::from(rd_u32(header, 0).ok_or(HEADER_FIELD)?);
        let chains = u64::from(rd_u32(header, 4).ok_or(HEADER_FIELD)?);
        range(hash, 0, 8 + 4 * (buckets + chains), "ELF DT_HASH table")?;
        Some(chains)
    } else {
        None
    };
    let symbols = if let Some(addr) = tag(DT_SYMTAB)? {
        let (load, offset) = load_bytes(file, programs, addr)?;
        let mut dynsym = None;
        for row in sections.rows() {
            if rd_u32(row, 4).ok_or(ROW_FIELD)? == SHT_DYNSYM && rd_u64(row, 24).ok_or(ROW_FIELD)? == offset {
                dynsym = Some(row);
                break;
            }
        }
        if let Some(section) = dynsym {
            symbol_table(file, sections, section)?.0
        } else {
            let syment = tag(DT_SYMENT)?.unwrap_or(SYMBOL_SIZE);
            let count = if let Some(count) = sysv_count {
                count
            } else if let Some(hash) = tag(DT_GNU_HASH)? {
                let (hash, _) = load_bytes(file, programs, hash)?;
                gnu_symbol_count(hash)?
            } else {
                return Err(DiffError::Unsupported("ELF dynamic symbol count without a hash table"));
            };
            let table = Table::new(load, 0, syment, count, SYMBOL_SIZE, "ELF dynamic symbols")?;
            read_symbols(table, strings, image, budget)?;
            table
        }
    } else {
        NO_SYMBOLS
    };
    let rela_entry = tag(DT_RELAENT)?.unwrap_or(RELA_SIZE);
    for (addr_tag, size_tag) in [(DT_RELA, DT_RELASZ), (DT_JMPREL, DT_PLTRELSZ)] {
        let Some(addr) = tag(addr_tag)? else { continue };
        let size = tag(size_tag)?.ok_or(DiffError::Malformed("ELF dynamic relocation size"))?;
        if size == 0 { continue; }
        if addr_tag == DT_JMPREL && tag(DT_PLTREL)? != Some(DT_RELA) {
            return Err(DiffError::Unsupported("ELF non-RELA PLT relocations"));
        }
        let (load, offset) = load_bytes(file, programs, addr)?;
        let bytes = range(load, 0, size, "ELF dynamic relocations")?;
        // At most two dynamic tables. Prefix maxima handle overlapping
        // section ranges without a full scan for each relocation.
        rela_ranges.as_mut_slice().sort_unstable_by_key(|&(first, end)| (first % RELA_SIZE, first, end));
        let mut previous = None;
        for (first, end) in rela_ranges.as_mut_slice().iter_mut() {
            let residue = *first % RELA_SIZE;
            if let Some((key, limit)) = previous {
                if residue == key {
                    *end = (*end).max(limit);
                }
            }
            previous = Some((residue, *end));
        }
        relocs(bytes, offset, rela_entry, symbols, strings, rela_ranges, image, budget)?;
        rela_ranges.push((offset, offset + size));
    }
    Ok(())
}

fn gnu_symbol_count(hash: &[u8]) -> Result<u64, DiffError> {
    let header = range(hash, 0, 16, "ELF GNU hash header")?;
    let bucket_count = u64::from(rd_u32(header, 0).ok_or(HEADER_FIELD)?);
    let first_symbol = u64::from(rd_u32(header, 4).ok_or(HEADER_FIELD)?);
    let buckets_at = 16 + 8 * u64::from(rd_u32(header, 8).ok_or(HEADER_FIELD)?);
    let buckets = range(hash, buckets_at, 4 * bucket_count, "ELF GNU hash buckets")?;
    let mut last = 0u64;
    for bucket in buckets.chunks_exact(4) {
        last = last.max(u64::from(rd_u32(bucket, 0).ok_or(DiffError::Malformed("ELF bucket field"))?));
    }
    if last == 0 {
        return Ok(first_symbol);
    }
    let preceding = last.checked_sub(first_symbol).ok_or(DiffError::Malformed("ELF GNU hash bucket"))?;
    let chains_at = buckets_at + 4 * (bucket_count + preceding);
    for (index, chain) in tail(hash, chains_at, "ELF GNU hash chains")?.chunks_exact(4).enumerate() {
        if rd_u32(chain, 0).ok_or(DiffError::Malformed("ELF chain field"))? & 1 != 0 {
            return Ok(last + usize_to_u64(index) + 1);
        }
    }
    Err(DiffError::Malformed("ELF GNU hash chain terminator"))
}
