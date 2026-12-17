//! ELF64 section, program header, and dynamic table inspection.

use super::{BinaryImage, DiffError, NameBudget, RelocInfo, SectionInfo, SymbolInfo, SymbolKind, disjoint, range, tail, zstr};
use crate::bytes::{get16, get32, get64};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{String, Vec};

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
const NO_SYMBOLS: Table<'static> = Table { bytes: &[], entry_size: SYMBOL_SIZE as usize };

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
        let size = self.entry_size as u64;
        let offset = u64::from(index).checked_mul(size).ok_or(DiffError::Malformed("ELF table index"))?;
        range(self.bytes, offset, size, "ELF table index")
    }
}

pub(super) fn parse(file: &[u8], image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    let header = range(file, 0, 64, "ELF header")?;
    if header[4] != 2 || header[5] != 1 {
        return Err(DiffError::Unsupported("ELF class or byte order"));
    }
    image.machine = u32::from(get16(header, 18));
    image.entry = get64(header, 24);
    let phoff = get64(header, 32);
    let shoff = get64(header, 40);
    let section_zero = if shoff == 0 { None } else { Some(range(file, shoff, 64, "ELF section zero")?) };
    let phnum = match get16(header, 56) {
        0xffff => u64::from(get32(section_zero.ok_or(DiffError::Malformed("ELF extended program count"))?, 44)),
        n => u64::from(n),
    };
    let shnum = match get16(header, 60) {
        0 => section_zero.map_or(0, |row| get64(row, 32)),
        n => u64::from(n),
    };
    let shstrndx = match get16(header, 62) {
        0xffff => get32(section_zero.ok_or(DiffError::Malformed("ELF extended string index"))?, 40),
        n => u32::from(n),
    };
    let programs = Table::new(file, phoff, u64::from(get16(header, 54)), phnum, 56, "ELF program headers")?;
    let sections = Table::new(file, shoff, u64::from(get16(header, 58)), shnum, 64, "ELF section headers")?;
    let mut budget = NameBudget::new(file);
    let mut extents = LinearGuard::new(Vec::new(), move |v: Vec<(bool, u64, u64)>| v.drop_with(alloc));
    let mut rela_ranges = LinearGuard::new(Vec::new(), move |v: Vec<(u64, u64)>| v.drop_with(alloc));
    // Within one file-to-VM translation, suffix minima answer whether any
    // section starting at or after the load start also ends inside the load.
    let mut spans = LinearGuard::new(Vec::new(), move |v: Vec<(i128, u64, u64)>| v.drop_with(alloc));
    for section in sections.rows().skip(1) {
        let align = get64(section, 48).max(1); // ELF permits zero for no constraint.
        let addr = get64(section, 16);
        let size = get64(section, 32);
        let flags = get64(section, 8);
        let stored = get32(section, 4) != SHT_NOBITS;
        if !align.is_power_of_two() || addr % align != 0 {
            return Err(DiffError::Malformed("ELF section alignment"));
        }
        if size == 0 {
            continue;
        }
        // Relocatable files have section-relative addresses. TLS BSS belongs
        // to the TLS template and may share addresses with ordinary data.
        if get16(header, 16) != 1 && flags & SHF_ALLOC != 0 && (stored || flags & SHF_TLS == 0) {
            extents.push((true, addr, addr.checked_add(size).ok_or(DiffError::Malformed("ELF section address"))?));
        }
        if stored {
            let offset = get64(section, 24);
            let end = offset.checked_add(get64(section, 32)).ok_or(DiffError::Malformed("ELF section extent"))?;
            extents.push((false, offset, end));
            if flags & SHF_ALLOC != 0 {
                spans.push((i128::from(addr) - i128::from(offset), offset, end));
            }
        }
    }
    disjoint(extents.as_mut_slice(), "overlapping ELF sections")?;
    extents.clear();
    for row in programs.rows().filter(|row| get32(row, 0) == PT_LOAD) {
        let (offset, addr, size, mem, align) = (get64(row, 8), get64(row, 16), get64(row, 32), get64(row, 40), get64(row, 48).max(1));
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
    for i in (1..spans.len()).rev() {
        if spans[i - 1].0 == spans[i].0 {
            let end = spans[i - 1].2.min(spans[i].2);
            spans[i - 1].2 = end;
        }
    }
    let mut load_index = 0u32;
    for row in programs.rows() {
        let offset = get64(row, 8);
        let size = get64(row, 32);
        match get32(row, 0) {
            PT_LOAD => {
                let bytes = range(file, offset, size, "ELF load bytes")?;
                let vaddr = get64(row, 16);
                let translation = i128::from(vaddr) - i128::from(offset);
                let first = spans.partition_point(|&(t, start, _)| (t, start) < (translation, offset));
                let covered = spans.get(first).is_some_and(|&(t, _, end)| t == translation && end <= offset + size);
                if !covered {
                    image.sections.push(SectionInfo {
                        name: load_name(load_index),
                        flags: u64::from(get32(row, 4)),
                        align: get64(row, 48),
                        vaddr,
                        file_offset: offset,
                        size,
                        content_blake3: blaze_ids::b3::hash(bytes),
                    });
                }
                load_index += 1;
            }
            PT_NOTE => notes(range(file, offset, size, "ELF PT_NOTE")?, image)?,
            _ => {}
        }
    }
    let names = if shstrndx == 0 { &[] } else { section_bytes(file, sections.row(shstrndx)?)? };
    for row in sections.rows().skip(1) {
        let kind = get32(row, 4);
        let offset = get64(row, 24);
        let size = get64(row, 32);
        let bytes = if kind == SHT_NOBITS { &[] } else { section_bytes(file, row)? };
        let name = if names.is_empty() { "" } else { zstr(tail(names, u64::from(get32(row, 0)), "ELF section name")?)? };
        budget.charge(name.len())?;
        image.sections.push(SectionInfo {
            name: String::from_str(name),
            flags: get64(row, 8),
            align: get64(row, 48),
            vaddr: get64(row, 16),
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
                let link = get32(row, 40);
                let (symbols, strings) = if link == 0 {
                    (NO_SYMBOLS, &[][..])
                } else {
                    symbol_table(file, sections, sections.row(link)?)?
                };
                relocs(bytes, offset, get64(row, 56), symbols, strings, &[], image, &mut budget)?;
                rela_ranges.push((offset, offset + size));
            }
            _ => {}
        }
    }
    let mut dynamic_headers = programs.rows().filter(|row| get32(row, 0) == PT_DYNAMIC);
    if let Some(row) = dynamic_headers.next() {
        if dynamic_headers.next().is_some() {
            return Err(DiffError::Malformed("multiple ELF dynamic segments"));
        }
        let dyn_bytes = range(file, get64(row, 8), get64(row, 32), "ELF dynamic table")?;
        dynamic(file, programs, sections, dyn_bytes, &mut rela_ranges, image, &mut budget)?;
    }
    dedup_relocs(&mut image.relocs);
    Ok(())
}

fn load_name(mut index: u32) -> String using alloc: Alloc<'_> {
    let mut digits = [0; 10];
    let mut first = digits.len();
    loop {
        first -= 1;
        digits[first] = b'0' + (index % 10) as u8;
        index /= 10;
        if index == 0 {
            break;
        }
    }
    let mut name = String::from_str("PT_LOAD#");
    for &digit in &digits[first..] {
        name.push(char::from(digit));
    }
    name
}

fn section_bytes<'a>(file: &'a [u8], row: &[u8]) -> Result<&'a [u8], DiffError> {
    range(file, get64(row, 24), get64(row, 32), "ELF section contents")
}

fn notes(mut bytes: &[u8], image: &mut BinaryImage) -> Result<(), DiffError> using alloc: Alloc<'_> {
    while !bytes.is_empty() {
        range(bytes, 0, 12, "ELF note header")?;
        let name_len = u64::from(get32(bytes, 0));
        let desc_len = u64::from(get32(bytes, 4));
        let desc_at = 12 + name_len.next_multiple_of(4);
        let name = range(bytes, 12, name_len, "ELF note name")?;
        let desc = range(bytes, desc_at, desc_len, "ELF note descriptor")?;
        if get32(bytes, 8) == 3 && name == b"GNU\0" && !image.integrity.build_id_present {
            image.integrity.uuid_or_build_id.extend_from_slice(desc);
            image.integrity.build_id_present = true;
        }
        bytes = tail(bytes, desc_at + desc_len.next_multiple_of(4), "ELF note padding")?;
    }
    Ok(())
}

fn symbol_table<'a>(file: &'a [u8], sections: Table<'a>, header: &[u8]) -> Result<(Table<'a>, &'a [u8]), DiffError> {
    if !matches!(get32(header, 4), SHT_SYMTAB | SHT_DYNSYM) {
        return Err(DiffError::Malformed("ELF relocation symbol table link"));
    }
    let entry_size = get64(header, 56);
    let len = get64(header, 32);
    if entry_size < SYMBOL_SIZE || len % entry_size != 0 {
        return Err(DiffError::Malformed("ELF symbol entry size"));
    }
    let strings = section_bytes(file, sections.row(get32(header, 40))?)?;
    let table = Table::new(file, get64(header, 24), entry_size, len / entry_size, SYMBOL_SIZE, "ELF symbols")?;
    Ok((table, strings))
}

fn read_symbols(table: Table<'_>, strings: &[u8], image: &mut BinaryImage, budget: &mut NameBudget) -> Result<(), DiffError> using alloc: Alloc<'_> {
    for row in table.rows().skip(1) {
        let name = sym_name(row, strings)?;
        if name.is_empty() {
            continue;
        }
        budget.charge(name.len())?;
        let section = get16(row, 6);
        let kind = if section == 0 {
            SymbolKind::Imported
        } else if row[4] >> 4 == 0 || matches!(row[5] & 3, 1 | 2) {
            SymbolKind::Local
        } else {
            SymbolKind::Exported
        };
        let addr = get64(row, 8);
        let size = get64(row, 16);
        let section_index = u32::from(section);
        image.symbols.push(SymbolInfo { name: String::from_str(name), addr, size, kind, section_index });
    }
    Ok(())
}

fn sym_name<'a>(symbol: &[u8], strings: &'a [u8]) -> Result<&'a str, DiffError> {
    let at = get32(symbol, 0);
    if at == 0 { Ok("") } else { zstr(tail(strings, u64::from(at), "ELF symbol name")?) }
}

fn relocs(
    bytes: &[u8], file_offset: u64, entry_size: u64, symbols: Table<'_>, strings: &[u8],
    covered: &[(u64, u64)], image: &mut BinaryImage, budget: &mut NameBudget,
) -> Result<(), DiffError> using alloc: Alloc<'_> {
    if entry_size != RELA_SIZE || bytes.len() % RELA_SIZE as usize != 0 {
        return Err(DiffError::Malformed("ELF RELA entry size"));
    }
    for (index, row) in bytes.chunks_exact(RELA_SIZE as usize).enumerate() {
        let start = file_offset + index as u64 * RELA_SIZE;
        let residue = start % RELA_SIZE;
        let prefix = covered.partition_point(|&(first, _)| (first % RELA_SIZE, first) <= (residue, start));
        if covered[..prefix].last().is_some_and(|&(first, end)| first % RELA_SIZE == residue && start + RELA_SIZE <= end) {
            continue;
        }
        let offset = get64(row, 0);
        // ELF64 little-endian r_info stores the kind followed by the symbol index.
        let kind = get32(row, 8);
        let addend = i64::from_le_bytes(get64(row, 16).to_le_bytes());
        let index = get32(row, 12);
        let name = if index == 0 { "" } else { sym_name(symbols.row(index)?, strings)? };
        budget.charge_relocation(name.len())?;
        image.relocs.push(RelocInfo { offset, kind, symbol: String::from_str(name), addend, is_bind: index != 0 });
    }
    Ok(())
}

fn dedup_relocs(relocs: &mut Vec<RelocInfo>) using alloc: Alloc<'_> {
    let n = relocs.len();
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
        let view = relocs.as_slice();
        order.as_mut_slice().sort_unstable_by(|&a, &b| {
            let ra = &view[a];
            let rb = &view[b];
            (ra.offset, ra.value()).cmp(&(rb.offset, rb.value()))
        });
    }
    let mut rev_sorted: Vec<RelocInfo> = Vec::with_capacity(n);
    for &orig in order.as_slice().iter().rev() {
        let idx = loc[orig];
        let last = relocs.len() - 1;
        let item = relocs.remove_swap(idx);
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
        if !relocs.is_empty() {
            let a = &relocs[relocs.len() - 1];
            if (a.offset, a.kind, a.addend, a.is_bind, a.symbol.as_str())
                == (item.offset, item.kind, item.addend, item.is_bind, item.symbol.as_str())
            {
                item.drop_with(alloc);
                continue;
            }
        }
        relocs.push(item);
    }
    rev_sorted.free();
}

fn load_bytes<'a>(file: &'a [u8], programs: Table<'_>, addr: u64) -> Result<(&'a [u8], u64), DiffError> {
    for row in programs.rows().filter(|row| get32(row, 0) == PT_LOAD) {
        let Some(delta) = addr.checked_sub(get64(row, 16)) else { continue };
        let len = get64(row, 32);
        if delta < len {
            let offset = get64(row, 8).checked_add(delta).ok_or(DiffError::Malformed("ELF load file offset"))?;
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
    let terminator = bytes.chunks_exact(16).position(|row| get64(row, 0) == DT_NULL)
        .ok_or(DiffError::Malformed("ELF DT_NULL terminator"))?;
    let entries = || bytes.chunks_exact(16).take(terminator).map(|row| (get64(row, 0), get64(row, 8)));
    let tag = |key| entries().find_map(|(kind, value)| (kind == key).then_some(value));
    let strings = if let Some(addr) = tag(DT_STRTAB) {
        let (load, _) = load_bytes(file, programs, addr)?;
        range(load, 0, tag(DT_STRSZ).ok_or(DiffError::Malformed("ELF DT_STRSZ"))?, "ELF dynamic strings")?
    } else {
        &[]
    };
    for (_, offset) in entries().filter(|&(kind, _)| kind == DT_NEEDED) {
        let name = zstr(tail(strings, offset, "ELF DT_NEEDED name")?)?;
        budget.charge(name.len())?;
        image.dylibs.push(String::from_str(name));
    }
    let sysv_count = if let Some(addr) = tag(DT_HASH) {
        let (hash, _) = load_bytes(file, programs, addr)?;
        let header = range(hash, 0, 8, "ELF DT_HASH header")?;
        let buckets = u64::from(get32(header, 0));
        let chains = u64::from(get32(header, 4));
        range(hash, 0, 8 + 4 * (buckets + chains), "ELF DT_HASH table")?;
        Some(chains)
    } else {
        None
    };
    let symbols = if let Some(addr) = tag(DT_SYMTAB) {
        let (load, offset) = load_bytes(file, programs, addr)?;
        let dynsym = sections.rows().find(|row| get32(row, 4) == SHT_DYNSYM && get64(row, 24) == offset);
        if let Some(section) = dynsym {
            symbol_table(file, sections, section)?.0
        } else {
            let syment = tag(DT_SYMENT).unwrap_or(SYMBOL_SIZE);
            let count = if let Some(count) = sysv_count {
                count
            } else if let Some(hash) = tag(DT_GNU_HASH) {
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
    let rela_entry = tag(DT_RELAENT).unwrap_or(RELA_SIZE);
    for (addr_tag, size_tag) in [(DT_RELA, DT_RELASZ), (DT_JMPREL, DT_PLTRELSZ)] {
        let Some(addr) = tag(addr_tag) else { continue };
        let size = tag(size_tag).ok_or(DiffError::Malformed("ELF dynamic relocation size"))?;
        if size == 0 { continue; }
        if addr_tag == DT_JMPREL && tag(DT_PLTREL) != Some(DT_RELA) {
            return Err(DiffError::Unsupported("ELF non-RELA PLT relocations"));
        }
        let (load, offset) = load_bytes(file, programs, addr)?;
        let bytes = range(load, 0, size, "ELF dynamic relocations")?;
        // At most two dynamic tables. Prefix maxima handle overlapping
        // section ranges without a full scan for each relocation.
        rela_ranges.as_mut_slice().sort_unstable_by_key(|&(first, end)| (first % RELA_SIZE, first, end));
        for i in 1..rela_ranges.len() {
            if rela_ranges[i - 1].0 % RELA_SIZE == rela_ranges[i].0 % RELA_SIZE {
                let end = rela_ranges[i - 1].1.max(rela_ranges[i].1);
                rela_ranges[i].1 = end;
            }
        }
        relocs(bytes, offset, rela_entry, symbols, strings, rela_ranges, image, budget)?;
        rela_ranges.push((offset, offset + size));
    }
    Ok(())
}

fn gnu_symbol_count(hash: &[u8]) -> Result<u64, DiffError> {
    let header = range(hash, 0, 16, "ELF GNU hash header")?;
    let bucket_count = u64::from(get32(header, 0));
    let first_symbol = u64::from(get32(header, 4));
    let buckets_at = 16 + 8 * u64::from(get32(header, 8));
    let buckets = range(hash, buckets_at, 4 * bucket_count, "ELF GNU hash buckets")?;
    let last = buckets.chunks_exact(4).map(|bucket| u64::from(get32(bucket, 0))).max().unwrap_or(0);
    if last == 0 {
        return Ok(first_symbol);
    }
    let preceding = last.checked_sub(first_symbol).ok_or(DiffError::Malformed("ELF GNU hash bucket"))?;
    let chains_at = buckets_at + 4 * (bucket_count + preceding);
    for (index, chain) in tail(hash, chains_at, "ELF GNU hash chains")?.chunks_exact(4).enumerate() {
        if get32(chain, 0) & 1 != 0 {
            return Ok(last + index as u64 + 1);
        }
    }
    Err(DiffError::Malformed("ELF GNU hash chain terminator"))
}
