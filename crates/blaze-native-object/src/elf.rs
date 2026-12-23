//! ELF relocatable objects for AArch64 (ELFCLASS64, ELFDATA2LSB, `ET_REL`, `EM_AARCH64`).
//!
//! Structures from the System V ABI's "Object Files" chapter (the gABI: `Elf64_Ehdr`,
//! `Elf64_Shdr`, `Elf64_Sym`, `Elf64_Rela`, section groups, extended section numbering) and the
//! relocation codes from Arm's "ELF for the Arm 64-bit Architecture" (AAELF64), section
//! "Relocation codes":
//!
//! - `e_shnum` 0 with section headers present means the count is section 0's `sh_size`;
//!   `e_shstrndx` `SHN_XINDEX` means the index is section 0's `sh_link` ("Extended Section
//!   Numbering"); a symbol whose `st_shndx` is `SHN_XINDEX` takes its index from the
//!   `SHT_SYMTAB_SHNDX` section linked to the symbol table;
//! - in a relocatable file "st_value holds a section offset for a defined symbol", and for
//!   `SHN_COMMON` "st_value holds alignment constraints";
//! - `SHT_GROUP`'s contents are a flag word (`GRP_COMDAT` = 1) then section header indexes; its
//!   `sh_link` is the symbol table and `sh_info` the symbol whose name is the signature;
//! - RELA only: AArch64 objects use RELA ("A RELA format relocation must be used"); `SHT_REL`
//!   is refused by name.
//!
//! Section kinds go by name (`.text`, `.rodata`, `.data`, `.bss`, `.tdata`, `.tbss`,
//! `.init_array`, `.fini_array`, `.eh_frame`, `.gcc_except_table`, each also with a `.suffix`),
//! after two rules of the format itself: a section without `SHF_ALLOC` never occupies memory in
//! the process ("The section occupies memory during process execution" is the flag's meaning),
//! so it is [`SectionKind::Skip`]; an `SHT_NOBITS` section occupies no file space, so it is
//! zero-fill (thread-local with `SHF_TLS`). An allocated section of any other name is
//! [`SectionKind::Other`].

#![forbid(unsafe_code)]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use super::object::{
    Bind, Def, Group, Names, Object, Platform, ReadError, Reloc, RelocKind, RelocTo, Section, SectionKind, Symbol, at32, finish_relocs, fits, index, offset,
    check_place, place_fits, push, slice, u8_at, u16_at, u32_at, u64_at,
};

/// `ELFMAG`.
pub(crate) const MAGIC_BYTES: [u8; 4] = [0x7f, b'E', b'L', b'F'];

const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_REL: u16 = 1;
const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;

const SHDR_LEN: usize = 64;
const SYM_LEN: usize = 24;
const RELA_LEN: usize = 24;

const SHT_NULL: u32 = 0;
const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_HASH: u32 = 5;
const SHT_DYNAMIC: u32 = 6;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;
const SHT_SHLIB: u32 = 10;
const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_GROUP: u32 = 17;
const SHT_SYMTAB_SHNDX: u32 = 18;

const SHF_WRITE: u64 = 0x1;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_TLS: u64 = 0x400;
const SHF_COMPRESSED: u64 = 0x800;

const GRP_COMDAT: u32 = 0x1;

const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;
const SHN_ABS: u16 = 0xfff1;
const SHN_COMMON: u16 = 0xfff2;
const SHN_XINDEX: u16 = 0xffff;

const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_SECTION: u8 = 3;
const STT_GNU_IFUNC: u8 = 10;
const STV_INTERNAL: u8 = 1;
const STV_HIDDEN: u8 = 2;

const R_AARCH64_ABS64: u32 = 257;
const R_AARCH64_ABS32: u32 = 258;
const R_AARCH64_PREL64: u32 = 260;
const R_AARCH64_PREL32: u32 = 261;
const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
const R_AARCH64_LDST8_ABS_LO12_NC: u32 = 278;
const R_AARCH64_TSTBR14: u32 = 279;
const R_AARCH64_CONDBR19: u32 = 280;
const R_AARCH64_JUMP26: u32 = 282;
const R_AARCH64_CALL26: u32 = 283;
const R_AARCH64_LDST16_ABS_LO12_NC: u32 = 284;
const R_AARCH64_LDST32_ABS_LO12_NC: u32 = 285;
const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286;
const R_AARCH64_LDST128_ABS_LO12_NC: u32 = 299;
const R_AARCH64_ADR_GOT_PAGE: u32 = 311;
const R_AARCH64_LD64_GOT_LO12_NC: u32 = 312;
const R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21: u32 = 541;
const R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC: u32 = 542;
const R_AARCH64_TLSLE_ADD_TPREL_HI12: u32 = 549;
const R_AARCH64_TLSLE_ADD_TPREL_LO12_NC: u32 = 551;
const R_AARCH64_TLSDESC_ADR_PAGE21: u32 = 562;
const R_AARCH64_TLSDESC_LD64_LO12: u32 = 563;
const R_AARCH64_TLSDESC_ADD_LO12: u32 = 564;
const R_AARCH64_TLSDESC_CALL: u32 = 569;

const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_PLT32: u32 = 4;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_GOTTPOFF: u32 = 22;
const R_X86_64_TPOFF32: u32 = 23;
const R_X86_64_PC64: u32 = 24;
const R_X86_64_GOTPC32_TLSDESC: u32 = 34;
const R_X86_64_TLSDESC_CALL: u32 = 35;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

/// One `Elf64_Shdr`, the fields the reader uses, with where it stands.
#[derive(Clone, Copy)]
struct Shdr {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    at: usize,
}

/// Reads one ELF64 AArch64 relocatable object in place.
pub fn read<'a>(bytes: &'a [u8]) -> Result<Object<'a>, ReadError> using alloc: Alloc<'a> {
    read_for(Platform::LinuxArm64, bytes)
}

/// Reads one ELF64 relocatable object in place for `platform` (`EM_AARCH64` for
/// [`Platform::LinuxArm64`], `EM_X86_64` for [`Platform::LinuxX86_64`]).
pub fn read_for<'a>(platform: Platform, bytes: &'a [u8]) -> Result<Object<'a>, ReadError> using alloc: Alloc<'a> {
    fits(bytes)?;
    if slice(bytes, 0, 4)? != MAGIC_BYTES {
        return Err(ReadError::WrongFormat { want: platform });
    }
    let class = u8_at(bytes, 4)?;
    if class != ELFCLASS64 {
        return Err(ReadError::Unsupported { what: "elf class (ELFCLASS64 only)", value: u32::from(class), at: 4 });
    }
    let data = u8_at(bytes, 5)?;
    if data != ELFDATA2LSB {
        return Err(ReadError::Unsupported { what: "elf data encoding (ELFDATA2LSB only)", value: u32::from(data), at: 5 });
    }
    let version = u8_at(bytes, 6)?;
    if version != EV_CURRENT {
        return Err(ReadError::Unsupported { what: "elf ident version (EV_CURRENT only)", value: u32::from(version), at: 6 });
    }
    let e_type = u16_at(bytes, 16)?;
    if e_type != ET_REL {
        return Err(ReadError::Unsupported { what: "elf type (ET_REL only)", value: u32::from(e_type), at: 16 });
    }
    let machine = u16_at(bytes, 18)?;
    let (want_machine, want_msg) = match platform {
        Platform::LinuxArm64 => (EM_AARCH64, "elf machine (EM_AARCH64 only)"),
        Platform::LinuxX86_64 => (EM_X86_64, "elf machine (EM_X86_64 only)"),
        Platform::MacosArm64 => return Err(ReadError::WrongFormat { want: platform }),
    };
    if machine != want_machine {
        return Err(ReadError::Unsupported { what: want_msg, value: u32::from(machine), at: 18 });
    }
    let version = u32_at(bytes, 20)?;
    if version != u32::from(EV_CURRENT) {
        return Err(ReadError::Unsupported { what: "elf e_version (EV_CURRENT only)", value: version, at: 20 });
    }
    if u16_at(bytes, 52)? != 64 {
        return Err(ReadError::Malformed { what: "e_ehsize is not sizeof(Elf64_Ehdr)", at: 52 });
    }
    if u64_at(bytes, 32)? != 0 || u16_at(bytes, 56)? != 0 {
        return Err(ReadError::Malformed { what: "program headers in an elf relocatable object", at: 32 });
    }
    let table_start = u64_at(bytes, 40)?;
    let shoff = index(table_start, 40)?;
    let shentsize = u16_at(bytes, 58)?;
    let e_shnum = u16_at(bytes, 60)?;
    let e_shstrndx = u16_at(bytes, 62)?;
    if shoff < 64 || shoff % 8 != 0 {
        return Err(ReadError::Malformed { what: "missing, overlapping or misaligned elf section headers", at: 40 });
    }
    if usize::from(shentsize) != SHDR_LEN {
        return Err(ReadError::Malformed { what: "e_shentsize is not sizeof(Elf64_Shdr)", at: 58 });
    }
    slice(bytes, shoff, SHDR_LEN)?;
    let first = shdr_at(bytes, shoff)?;
    if first.kind != SHT_NULL {
        return Err(ReadError::Malformed { what: "section zero is not SHT_NULL", at: at32(shoff) });
    }
    let shnum = if e_shnum == 0 { index(first.size, shoff.strict_add(32))? } else { usize::from(e_shnum) };
    let shstrndx = if e_shstrndx == SHN_XINDEX { index(u64::from(first.link), shoff.strict_add(40))? } else { usize::from(e_shstrndx) };
    if shnum == 0 || e_shnum >= SHN_LORESERVE || (e_shnum != 0 && first.size != 0) {
        return Err(ReadError::Malformed { what: "invalid elf section count", at: 60 });
    }
    if shstrndx >= shnum || (e_shstrndx != SHN_XINDEX && (e_shstrndx >= SHN_LORESERVE || first.link != 0)) {
        return Err(ReadError::Malformed { what: "invalid elf section name table index", at: 62 });
    }
    let table_len = offset(0, shnum, SHDR_LEN, 60)?;
    let table_end = shoff.checked_add(table_len).filter(|&end| end <= bytes.len())
        .ok_or(ReadError::Truncated { at: at32(shoff) })?;

    let mut headers = LinearGuard::new(Vec::<Shdr>::try_with_capacity(shnum).map_err(ReadError::Alloc)?, move |v| v.drop_with(alloc));
    push(&mut headers, first)?;
    for n in 1..shnum {
        let at = offset(shoff, n, SHDR_LEN, shoff)?;
        let h = shdr_at(bytes, at)?;
        // Only section zero carries extended counts. Other SHT_NULL slots
        // retain their index, but every field except sh_type is unspecified.
        let header = if h.kind == SHT_NULL {
            Shdr { name: 0, kind: SHT_NULL, flags: 0, offset: 0, size: 0, link: 0, info: 0, align: 0, at }
        } else {
            h
        };
        push(&mut headers, header)?;
    }
    let names_header = *headers.get(shstrndx).ok_or(ReadError::Malformed { what: "e_shstrndx names no section", at: 62 })?;
    if names_header.kind != SHT_STRTAB {
        return Err(ReadError::Malformed { what: "e_shstrndx's section is not SHT_STRTAB", at: at32(names_header.at) });
    }
    let names = LinearGuard::new(Names::new(contents(bytes, &names_header)?, 0).map_err(ReadError::Alloc)?, |v| v.drop_with(alloc));

    let mut object = LinearGuard::new(Object {
        sections: Vec::try_with_capacity(shnum).map_err(ReadError::Alloc)?,
        symbols: Vec::new(),
        relocs: Vec::new(),
        unwind: Vec::new(),
        groups: Vec::new(),
    }, |object| object.drop_with(alloc));
    let Object { sections, symbols, relocs, groups, .. } = &mut *object;
    let mut symtab: Option<usize> = None;
    let mut ranges = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    push(&mut ranges, (0, 64, 0))?;
    let table_end = u64::try_from(table_end)
        .map_err(|cause| ReadError::Integer { what: "section table end", at: 40, cause })?;
    push(&mut ranges, (table_start, table_end, 40))?;
    for (n, h) in headers.iter().enumerate() {
        let name = names.at(index(u64::from(h.name), h.at)?, h.at)?;
        let kind = kind_of(name, h)?;
        let link = index(u64::from(h.link), h.at.strict_add(40))?;
        if link >= shnum {
            return Err(ReadError::Malformed { what: "sh_link names no section", at: at32(h.at.strict_add(40)) });
        }
        if h.kind == SHT_SYMTAB_SHNDX && !matches!(headers.get(link), Some(s) if s.kind == SHT_SYMTAB) {
            return Err(ReadError::Malformed { what: "SHT_SYMTAB_SHNDX's sh_link is not SHT_SYMTAB", at: at32(h.at.strict_add(40)) });
        }
        let stride = match h.kind {
            SHT_SYMTAB => SYM_LEN,
            SHT_RELA => RELA_LEN,
            SHT_GROUP | SHT_SYMTAB_SHNDX => 4,
            _ => 0,
        };
        let stride = u64::try_from(stride)
            .map_err(|cause| ReadError::Integer { what: "sh_entsize", at: at32(h.at.strict_add(56)), cause })?;
        if stride != 0 && u64_at(bytes, h.at.strict_add(56))? != stride {
            return Err(ReadError::Malformed { what: "incorrect sh_entsize for elf table", at: at32(h.at.strict_add(56)) });
        }
        let align_log2 = match h.align {
            0 | 1 => 0,
            a if a.is_power_of_two() => u8::try_from(a.trailing_zeros())
                .map_err(|cause| ReadError::Integer { what: "sh_addralign exponent", at: at32(h.at.strict_add(48)), cause })?,
            _ => return Err(ReadError::Malformed { what: "an elf section's sh_addralign is not a power of two", at: at32(h.at.strict_add(48)) }),
        };
        let section_bytes: &[u8] = if h.kind == SHT_NOBITS || h.kind == SHT_NULL { &[] } else { contents(bytes, h)? };
        if h.align > 1 && !u64_at(bytes, h.at.strict_add(16))?.is_multiple_of(h.align) {
            return Err(ReadError::Malformed { what: "misaligned elf section address", at: at32(h.at.strict_add(16)) });
        }
        if !section_bytes.is_empty() {
            // contents checked this sum. Overlapping tables can otherwise expand
            // one set of RELA or GROUP bytes once per section header.
            push(&mut ranges, (h.offset, h.offset.strict_add(h.size), h.at))?;
        }
        if h.kind == SHT_SYMTAB {
            if symtab.is_some() {
                return Err(ReadError::Malformed { what: "a second SHT_SYMTAB in a relocatable object", at: at32(h.at) });
            }
            symtab = Some(n);
        }
        push(sections, Section { segment: &[], name, kind, align_log2, bytes: section_bytes, size: h.size, relocs: 0..0 })?;
    }

    ranges.sort_unstable();
    for (prev, curr) in ranges.iter().zip(ranges.iter().skip(1)) {
        if curr.0 < prev.1 {
            return Err(ReadError::Malformed { what: "overlapping elf sections", at: at32(curr.2) });
        }
    }

    // The symbols, and for each the section an `STT_SECTION` symbol stands for.
    let mut section_of = LinearGuard::new(Vec::<Option<u32>>::new(), move |v| v.drop_with(alloc));
    if let Some(table) = symtab {
        let h = *headers.get(table).ok_or(ReadError::Malformed { what: "missing SHT_SYMTAB", at: 60 })?;
        let strings_header = *headers.get(index(u64::from(h.link), h.at.strict_add(40))?).ok_or(ReadError::Malformed { what: "SHT_SYMTAB's sh_link names no section", at: at32(h.at.strict_add(40)) })?;
        if strings_header.kind != SHT_STRTAB {
            return Err(ReadError::Malformed { what: "SHT_SYMTAB's sh_link is not SHT_STRTAB", at: at32(h.at.strict_add(40)) });
        }
        let strings = LinearGuard::new(Names::new(contents(bytes, &strings_header)?, 0).map_err(ReadError::Alloc)?, |v| v.drop_with(alloc));
        let entries = contents(bytes, &h)?;
        if entries.is_empty() || entries.len() % SYM_LEN != 0 {
            return Err(ReadError::Malformed { what: "SHT_SYMTAB must contain a null symbol and whole entries", at: at32(h.at.strict_add(32)) });
        }
        if slice(entries, 0, SYM_LEN)?.iter().any(|&byte| byte != 0) {
            return Err(ReadError::Malformed { what: "nonzero elf null symbol", at: at32(index(h.offset, h.at.strict_add(24))?) });
        }
        if index(u64::from(h.info), h.at.strict_add(44))? > entries.len() / SYM_LEN {
            return Err(ReadError::Malformed { what: "SHT_SYMTAB's sh_info exceeds its symbol count", at: at32(h.at.strict_add(44)) });
        }
        let mut extended = None;
        let table_number = u32::try_from(table)
            .map_err(|cause| ReadError::Integer { what: "symbol table index", at: at32(h.at), cause })?;
        for x in headers.iter().filter(|x| x.kind == SHT_SYMTAB_SHNDX && x.link == table_number) {
            let indices = contents(bytes, x)?;
            if extended.is_some() || indices.len() != (entries.len() / SYM_LEN).strict_mul(4) {
                return Err(ReadError::Malformed { what: "duplicate or incorrectly sized SHT_SYMTAB_SHNDX", at: at32(x.at) });
            }
            extended = Some(indices);
        }
        let base = index(h.offset, h.at.strict_add(24))?;
        for n in 0..entries.len() / SYM_LEN {
            let (symbol, section) = read_symbol(bytes, offset(base, n, SYM_LEN, base)?, n, &strings, extended, sections)?;
            push(symbols, symbol)?;
            push(&mut section_of, section)?;
        }
    }

    for h in headers.iter() {
        match h.kind {
            SHT_GROUP => {
                let group = read_group(bytes, h, symtab, symbols, &section_of, sections)?;
                groups.try_push(group).map_err(|refused| {
                    refused.value.drop_with(alloc);
                    ReadError::Alloc(refused.why)
                })?;
            }
            SHT_RELA => read_relas(platform, bytes, h, symtab, symbols, &section_of, sections, &headers, relocs)?,
            _ => {}
        }
    }
    finish_relocs(relocs, sections, platform)?;
    Ok(LinearGuard::dismiss(object))
}

fn shdr_at(bytes: &[u8], at: usize) -> Result<Shdr, ReadError> {
    Ok(Shdr {
        name: u32_at(bytes, at)?,
        kind: u32_at(bytes, at.strict_add(4))?,
        flags: u64_at(bytes, at.strict_add(8))?,
        offset: u64_at(bytes, at.strict_add(24))?,
        size: u64_at(bytes, at.strict_add(32))?,
        link: u32_at(bytes, at.strict_add(40))?,
        info: u32_at(bytes, at.strict_add(44))?,
        align: u64_at(bytes, at.strict_add(48))?,
        at,
    })
}

/// A section's bytes in the file, bounds-checked.
fn contents<'a>(bytes: &'a [u8], h: &Shdr) -> Result<&'a [u8], ReadError> {
    let data = slice(bytes, index(h.offset, h.at.strict_add(24))?, index(h.size, h.at.strict_add(32))?)?;
    if h.kind == SHT_STRTAB && !data.is_empty() && (data.first() != Some(&0) || data.last() != Some(&0)) {
        return Err(ReadError::Malformed { what: "elf string table must start and end with NUL", at: at32(h.at.strict_add(24)) });
    }
    Ok(data)
}

/// `name` is `prefix` or `prefix` followed by a `.suffix`.
fn named(name: &[u8], prefix: &[u8]) -> bool {
    name == prefix || (name.starts_with(prefix) && name.get(prefix.len()) == Some(&b'.'))
}

const BY_NAME: [(&[u8], SectionKind); 10] = [
    (b".text", SectionKind::Code),
    (b".rodata", SectionKind::ReadOnly),
    (b".data", SectionKind::Data),
    (b".bss", SectionKind::ZeroFill),
    (b".tdata", SectionKind::ThreadData),
    (b".tbss", SectionKind::ThreadZero),
    (b".init_array", SectionKind::InitPointers),
    (b".fini_array", SectionKind::TermPointers),
    (b".eh_frame", SectionKind::EhFrame),
    (b".gcc_except_table", SectionKind::ExceptTable),
];

fn kind_of(name: &[u8], h: &Shdr) -> Result<SectionKind, ReadError> {
    match h.kind {
        SHT_NULL | SHT_SYMTAB | SHT_STRTAB | SHT_RELA | SHT_GROUP | SHT_SYMTAB_SHNDX => return Ok(SectionKind::Skip),
        SHT_REL => return Err(ReadError::Unsupported { what: "elf SHT_REL relocations (RELA only)", value: SHT_REL, at: at32(h.at.strict_add(4)) }),
        SHT_HASH | SHT_DYNAMIC | SHT_SHLIB | SHT_DYNSYM => {
            return Err(ReadError::Unsupported { what: "elf section type of a linked file, in a relocatable object", value: h.kind, at: at32(h.at.strict_add(4)) });
        }
        _ => {}
    }
    if name == b".note.GNU-stack" || name == b".comment" || name.starts_with(b".debug_") || name == b".llvm_addrsig" {
        return Ok(SectionKind::Skip);
    }
    if h.flags & SHF_ALLOC == 0 {
        return Ok(SectionKind::Skip);
    }
    if h.flags & SHF_COMPRESSED != 0 {
        return Err(ReadError::Unsupported { what: "elf SHF_COMPRESSED on an allocated section", value: h.kind, at: at32(h.at.strict_add(8)) });
    }
    if h.kind == SHT_NOBITS {
        return Ok(if h.flags & SHF_TLS != 0 { SectionKind::ThreadZero } else { SectionKind::ZeroFill });
    }
    for (prefix, kind) in BY_NAME {
        if named(name, prefix) {
            if matches!(kind, SectionKind::ZeroFill | SectionKind::ThreadZero) {
                return Err(ReadError::Malformed { what: "a .bss or .tbss section that is not SHT_NOBITS", at: at32(h.at.strict_add(4)) });
            }
            // SHF_TLS applies even to custom sections named .data.* or .rodata.*.
            if h.kind == SHT_PROGBITS && h.flags & SHF_TLS != 0 {
                break;
            }
            return Ok(kind);
        }
    }
    Ok(match h.kind {
        SHT_INIT_ARRAY => SectionKind::InitPointers,
        SHT_FINI_ARRAY => SectionKind::TermPointers,
        // Custom allocated `SHT_PROGBITS` sections (such as `#[link_section = "linkme_ITEMS"]`):
        // classify by ELF section flags just as Mach-O classifies `S_REGULAR` sections.
        SHT_PROGBITS if h.flags & SHF_TLS != 0 => SectionKind::ThreadData,
        SHT_PROGBITS => {
            if h.flags & SHF_EXECINSTR != 0 {
                SectionKind::Code
            } else if h.flags & SHF_WRITE != 0 {
                SectionKind::Data
            } else {
                SectionKind::ReadOnly
            }
        }
        _ => SectionKind::Other,
    })
}

/// Symbol `n`, at `at`; and the section it stands for when it is an `STT_SECTION` symbol.
fn read_symbol<'a>(bytes: &'a [u8], at: usize, n: usize, strings: &Names<'a>, extended: Option<&[u8]>, sections: &[Section<'_>]) -> Result<(Symbol<'a>, Option<u32>), ReadError> {
    let st_name = u32_at(bytes, at)?;
    let info = u8_at(bytes, at.strict_add(4))?;
    let other = u8_at(bytes, at.strict_add(5))?;
    let shndx = u16_at(bytes, at.strict_add(6))?;
    if let Some(table) = extended {
        if shndx != SHN_XINDEX && u32_at(table, n.strict_mul(4))? != 0 {
            return Err(ReadError::Malformed { what: "unexpected extended symbol section index", at: at32(at.strict_add(6)) });
        }
    }
    let value = u64_at(bytes, at.strict_add(8))?;
    let size = u64_at(bytes, at.strict_add(16))?;
    let name = strings.at(index(u64::from(st_name), at)?, at)?;
    let binding = info >> 4;
    let typ = info & 0xf;
    if typ == STT_GNU_IFUNC {
        return Err(ReadError::Unsupported { what: "elf STT_GNU_IFUNC symbol", value: u32::from(typ), at: at32(at.strict_add(4)) });
    }
    let section_index = |number: u32| -> Result<u32, ReadError> {
        let section = sections.get(index(u64::from(number), at.strict_add(6))?).filter(|_| number != 0)
            .ok_or(ReadError::Malformed { what: "an elf symbol's section index names no section", at: at32(at.strict_add(6)) })?;
        if value.checked_add(size).is_none_or(|end| end > section.size) {
            return Err(ReadError::Malformed { what: "an elf symbol extends past its section", at: at32(at.strict_add(8)) });
        }
        Ok(number)
    };
    let def = match shndx {
        SHN_UNDEF => Def::Undefined,
        SHN_ABS => Def::Absolute(value),
        SHN_COMMON => {
            let align_log2 = match value {
                0 | 1 => 0,
                a if a.is_power_of_two() => u8::try_from(a.trailing_zeros())
                    .map_err(|cause| ReadError::Integer { what: "SHN_COMMON alignment exponent", at: at32(at.strict_add(8)), cause })?,
                _ => return Err(ReadError::Malformed { what: "an SHN_COMMON symbol's alignment (st_value) is not a power of two", at: at32(at.strict_add(8)) }),
            };
            Def::Common { size, align_log2 }
        }
        SHN_XINDEX => {
            let table = extended.ok_or(ReadError::Malformed { what: "an SHN_XINDEX symbol with no SHT_SYMTAB_SHNDX section", at: at32(at.strict_add(6)) })?;
            let number = u32_at(table, n.strict_mul(4))?;
            Def::In { section: section_index(number)?, offset: value }
        }
        reserved if reserved >= SHN_LORESERVE => {
            return Err(ReadError::Unsupported { what: "elf reserved section index", value: u32::from(reserved), at: at32(at.strict_add(6)) });
        }
        number => Def::In { section: section_index(u32::from(number))?, offset: value },
    };
    let bind = match binding {
        STB_LOCAL => Bind::Local,
        STB_GLOBAL => Bind::Global,
        STB_WEAK => match def {
            Def::Undefined => Bind::WeakUndefined,
            Def::Common { .. } | Def::Absolute(_) | Def::In { .. } => Bind::Weak,
        },
        other => return Err(ReadError::Unsupported { what: "elf symbol binding (STB_LOCAL, STB_GLOBAL, STB_WEAK only)", value: u32::from(other), at: at32(at.strict_add(4)) }),
    };
    let hidden = matches!(other & 0x3, STV_HIDDEN | STV_INTERNAL);
    let section = if typ == STT_SECTION {
        match def {
            Def::In { section, .. } => Some(section),
            Def::Undefined | Def::Common { .. } | Def::Absolute(_) => return Err(ReadError::Malformed { what: "an STT_SECTION symbol not defined in a section", at: at32(at.strict_add(6)) }),
        }
    } else {
        None
    };
    Ok((Symbol { name, def, bind, hidden }, section))
}

fn read_group<'a>(
    bytes: &'a [u8],
    h: &Shdr,
    symtab: Option<usize>,
    symbols: &[Symbol<'a>],
    section_of: &[Option<u32>],
    sections: &[Section<'a>],
) -> Result<Group<'a>, ReadError> using alloc: Alloc<'a> {
    if Some(index(u64::from(h.link), h.at.strict_add(40))?) != symtab {
        return Err(ReadError::Malformed { what: "SHT_GROUP's sh_link is not the symbol table", at: at32(h.at.strict_add(40)) });
    }
    let words = contents(bytes, h)?;
    if words.len() < 4 || words.len() % 4 != 0 {
        return Err(ReadError::Malformed { what: "SHT_GROUP's size is not a flag word and whole section indexes", at: at32(h.at.strict_add(32)) });
    }
    let flags = u32_at(words, 0)?;
    if flags != GRP_COMDAT {
        return Err(ReadError::Unsupported { what: "elf SHT_GROUP flags (GRP_COMDAT only)", value: flags, at: at32(h.at.strict_add(24)) });
    }
    let symbol = index(u64::from(h.info), h.at.strict_add(44))?;
    let signature = match (section_of.get(symbol), symbols.get(symbol)) {
        (Some(Some(section)), Some(_) | None) => sections.get(index(u64::from(*section), h.at.strict_add(44))?)
            .ok_or(ReadError::Malformed { what: "invalid SHT_GROUP signature section", at: at32(h.at.strict_add(44)) })?.name,
        (Some(None) | None, Some(s)) => s.name,
        (Some(None) | None, None) => return Err(ReadError::Malformed { what: "SHT_GROUP's sh_info names no symbol", at: at32(h.at.strict_add(44)) }),
    };
    let mut members = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    for n in 1..words.len() / 4 {
        let number = u32_at(words, n.strict_mul(4))?;
        if number == 0 || index(u64::from(number), h.at.strict_add(24))? >= sections.len() {
            return Err(ReadError::Malformed { what: "an SHT_GROUP member names no section", at: at32(h.at.strict_add(24)) });
        }
        push(&mut members, number)?;
    }
    Ok(Group { signature, sections: LinearGuard::dismiss(members) })
}

fn reloc_kind_for(platform: Platform, code: u32) -> Option<RelocKind> {
    if platform == Platform::LinuxX86_64 {
        return Some(match code {
            R_X86_64_64 => RelocKind::Abs64,
            R_X86_64_PC32 => RelocKind::Rel32,
            R_X86_64_PLT32 => RelocKind::Plt32,
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => RelocKind::GotPcRel32,
            R_X86_64_32 | R_X86_64_32S => RelocKind::Abs32,
            R_X86_64_GOTTPOFF => RelocKind::TlsIePcRel32,
            R_X86_64_TPOFF32 => RelocKind::TlsLe32,
            R_X86_64_PC64 => RelocKind::Rel64,
            R_X86_64_GOTPC32_TLSDESC => RelocKind::TlsDescPcRel32,
            R_X86_64_TLSDESC_CALL => RelocKind::TlsDescCall,
            _ => return None,
        });
    }
    Some(match code {
        R_AARCH64_ABS64 => RelocKind::Abs64,
        R_AARCH64_ABS32 => RelocKind::Abs32,
        R_AARCH64_PREL32 => RelocKind::Rel32,
        R_AARCH64_PREL64 => RelocKind::Rel64,
        R_AARCH64_CALL26 | R_AARCH64_JUMP26 => RelocKind::Branch26,
        R_AARCH64_CONDBR19 => RelocKind::CondBranch19,
        R_AARCH64_TSTBR14 => RelocKind::TestBranch14,
        R_AARCH64_ADR_PREL_PG_HI21 => RelocKind::Page21,
        R_AARCH64_ADD_ABS_LO12_NC | R_AARCH64_LDST8_ABS_LO12_NC => RelocKind::PageOff12 { scale_log2: 0 },
        R_AARCH64_LDST16_ABS_LO12_NC => RelocKind::PageOff12 { scale_log2: 1 },
        R_AARCH64_LDST32_ABS_LO12_NC => RelocKind::PageOff12 { scale_log2: 2 },
        R_AARCH64_LDST64_ABS_LO12_NC => RelocKind::PageOff12 { scale_log2: 3 },
        R_AARCH64_LDST128_ABS_LO12_NC => RelocKind::PageOff12 { scale_log2: 4 },
        R_AARCH64_ADR_GOT_PAGE => RelocKind::GotPage21,
        R_AARCH64_LD64_GOT_LO12_NC => RelocKind::GotPageOff12,
        R_AARCH64_TLSDESC_ADR_PAGE21 => RelocKind::TlsDescPage21,
        R_AARCH64_TLSDESC_LD64_LO12 => RelocKind::TlsDescLo12,
        R_AARCH64_TLSDESC_ADD_LO12 => RelocKind::TlsDescAdd,
        R_AARCH64_TLSDESC_CALL => RelocKind::TlsDescCall,
        R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21 => RelocKind::TlsIePage21,
        R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC => RelocKind::TlsIeLo12,
        R_AARCH64_TLSLE_ADD_TPREL_HI12 => RelocKind::TlsLeHi12,
        R_AARCH64_TLSLE_ADD_TPREL_LO12_NC => RelocKind::TlsLeLo12,
        _ => return None,
    })
}

/// Validate every `SHT_RELA` entry, lowering only those whose target is kept.
fn read_relas(platform: Platform, bytes: &[u8], h: &Shdr, symtab: Option<usize>, symbols: &[Symbol<'_>], section_of: &[Option<u32>], sections: &[Section<'_>], headers: &[Shdr], relocs: &mut Vec<Reloc>) -> Result<(), ReadError> using alloc: Alloc<'_> {
    let target = index(u64::from(h.info), h.at.strict_add(44))?;
    if target == 0 {
        return Err(ReadError::Malformed { what: "SHT_RELA targets the null section", at: at32(h.at.strict_add(44)) });
    }
    let section = sections.get(target).ok_or(ReadError::Malformed { what: "SHT_RELA's sh_info names no section", at: at32(h.at.strict_add(44)) })?;
    // Compressed debug relocations address the uncompressed bytes (Elf64_Chdr.ch_size).
    let target_size = if matches!(headers.get(target), Some(t) if t.flags & SHF_COMPRESSED != 0) {
        let header = section.bytes.get(..24).ok_or(ReadError::Malformed {
            what: "short Elf64_Chdr on relocation target", at: at32(h.at.strict_add(44)),
        })?;
        u64_at(header, 8)?
    } else if section.kind == SectionKind::Skip && section.name.starts_with(b".zdebug_") && section.bytes.starts_with(b"ZLIB") {
        // Legacy GNU compression uses a big-endian size even in little-endian files.
        u64_at(section.bytes, 4)?.swap_bytes()
    } else {
        section.size
    };
    if Some(index(u64::from(h.link), h.at.strict_add(40))?) != symtab {
        return Err(ReadError::Malformed { what: "SHT_RELA's sh_link is not the symbol table", at: at32(h.at.strict_add(40)) });
    }
    let entries = contents(bytes, h)?;
    if entries.len() % RELA_LEN != 0 {
        return Err(ReadError::Malformed { what: "SHT_RELA's size is not a multiple of sizeof(Elf64_Rela)", at: at32(h.at.strict_add(32)) });
    }
    let base = index(h.offset, h.at.strict_add(24))?;
    for n in 0..entries.len() / RELA_LEN {
        let at = offset(base, n, RELA_LEN, base)?;
        // ELF64 little-endian r_info stores the relocation type below the symbol index.
        let symbol = u32_at(bytes, at.strict_add(12))?;
        let symbol_index = index(u64::from(symbol), at.strict_add(12))?;
        let r_offset = u64_at(bytes, at)?;
        let code = u32_at(bytes, at.strict_add(8))?;
        let kind = reloc_kind_for(platform, code);
        // Debug relocation kinds need no lowering, but their references still have to fit.
        if section.kind == SectionKind::Skip {
            if symbol_index >= symbols.len() {
                return Err(ReadError::Malformed { what: "an elf relocation names no symbol", at: at32(at.strict_add(12)) });
            }
            if let Some(kind) = kind {
                check_place(r_offset, kind, target_size, at, platform)?;
            } else if r_offset > target_size {
                return Err(ReadError::Malformed { what: "an elf relocation's offset exceeds its section", at: at32(at) });
            }
            continue;
        }
        let addend = i64::from_ne_bytes(u64_at(bytes, at.strict_add(16))?.to_ne_bytes());
        let kind = kind.ok_or(ReadError::Unsupported { what: "elf reloc", value: code, at: at32(at.strict_add(8)) })?;
        let entry = symbols.get(symbol_index).filter(|_| symbol != 0)
            .ok_or(ReadError::Malformed { what: "an elf relocation's symbol index is 0 or names no symbol", at: at32(at.strict_add(8)) })?;
        let section_symbol = section_of.get(symbol_index).copied()
            .ok_or(ReadError::Malformed { what: "missing relocation symbol section mapping", at: at32(at.strict_add(8)) })?;
        let offset = place_fits(r_offset, kind, target_size, at, platform)?;
        let (to, addend) = match section_symbol {
            Some(s) => {
                let Def::In { offset: base, .. } = entry.def else {
                    return Err(ReadError::Malformed { what: "undefined STT_SECTION relocation", at: at32(at) });
                };
                let sum = addend.checked_add_unsigned(base).ok_or(ReadError::Malformed { what: "section relocation addend overflow", at: at32(at) })?;
                (RelocTo::Section(s), sum)
            }
            None => (RelocTo::Symbol(symbol), addend),
        };
        push(relocs, Reloc { section: h.info, offset, kind, to, addend })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{MAGIC_BYTES, Platform};
    use crate::object::tests::accepts;

    const NULL: usize = 160;
    const STRINGS: usize = NULL + 64;
    const DATA: usize = STRINGS + 64;
    const SYMS: usize = DATA + 64;
    const RELA: usize = SYMS + 64;
    const INDICES: usize = RELA + 64;
    const LEN: usize = INDICES + 64;
    const ARM: Platform = Platform::LinuxArm64;

    // One data word, one defined symbol with an extended index, one ABS64 relocation.
    fn fixture() -> [u8; LEN] {
        let mut file = [0; LEN];
        file[..4].copy_from_slice(&MAGIC_BYTES);
        file[4..7].copy_from_slice(&[2, 1, 1]);
        file[16..21].copy_from_slice(&[1, 0, 183, 0, 1]);
        file[40] = 160;
        file[52] = 64;
        file[58..64].copy_from_slice(&[64, 0, 6, 0, 1, 0]);
        // All populated section fields in this fixture fit the low byte.
        for (at, kind, start, size, link, info, stride) in [
            (STRINGS, 3, 64, 4, 0, 0, 0),
            (DATA, 1, 72, 8, 0, 0, 0),
            (SYMS, 2, 80, 48, 1, 1, 24),
            (RELA, 4, 128, 24, 3, 2, 24),
            (INDICES, 18, 152, 8, 3, 0, 4),
        ] {
            file[at + 4] = kind;
            file[at + 24] = start;
            file[at + 32] = size;
            file[at + 40] = link;
            file[at + 44] = info;
            file[at + 56] = stride;
        }
        file[65] = b'x';
        file[DATA + 8] = 3;
        file[104] = 1;
        file[108] = 0x10;
        file[110..112].fill(0xff);
        file[136..140].copy_from_slice(&257u32.to_le_bytes());
        file[140] = 1;
        file[156] = 2;
        file
    }

    #[test]
    fn elf_header_and_extended_counts_bound_the_table() {
        let file = fixture();
        assert!(accepts(ARM, &file));
        for end in [0, 3, 6, 20, 63, NULL + 63, LEN - 1] {
            assert!(!accepts(ARM, &file[..end]));
        }
        for (at, value) in [
            (0, 0), (4, 1), (5, 2), (6, 0), (16, 2), (18, 62), (20, 0),
            (32, 64), (40, 8), (52, 0), (56, 1), (58, 0), (60, 7), (62, 6),
            (NULL + 32, 1), (NULL + 40, 1),
        ] {
            let mut bad = file;
            bad[at] = value;
            assert!(!accepts(ARM, &bad), "field at {at}");
        }
        let mut extended = file;
        extended[60] = 0;
        extended[NULL + 32] = 6;
        extended[62..64].fill(0xff);
        extended[NULL + 40] = 1;
        assert!(accepts(ARM, &extended));
        extended[NULL + 32..NULL + 40].fill(0xff);
        assert!(!accepts(ARM, &extended));
        let mut inactive = file;
        inactive[RELA..INDICES].fill(0xff);
        inactive[RELA + 4..RELA + 8].fill(0);
        assert!(accepts(ARM, &inactive));
    }

    #[test]
    fn elf_section_ranges_alignment_and_string_boundaries() {
        let file = fixture();
        for (at, value) in [
            (64, 1), (67, 1), (DATA, 4), (DATA + 24, 64), (DATA + 24, 160),
            (DATA + 40, 6), (DATA + 48, 3), (RELA + 24, 80), (104, 4),
        ] {
            let mut bad = file;
            bad[at] = value;
            assert!(!accepts(ARM, &bad), "field at {at}");
        }
        for at in [40, DATA + 24, DATA + 32] {
            let mut bad = file;
            bad[at..at + 8].fill(0xff);
            assert!(!accepts(ARM, &bad));
        }
        let mut bss = file;
        bss[DATA + 4] = 8;
        bss[DATA + 24..DATA + 32].fill(0xff);
        assert!(accepts(ARM, &bss));
        let mut unused = file;
        unused[DATA + 4] = 3;
        unused[DATA + 8] = 0;
        assert!(accepts(ARM, &unused));
        unused[79] = 1;
        assert!(!accepts(ARM, &unused));
    }

    #[test]
    fn elf_symbol_and_relocation_table_shapes_and_references() {
        let file = fixture();
        let mut direct = file;
        direct[110..112].copy_from_slice(&2u16.to_le_bytes());
        direct[156] = 0;
        assert!(accepts(ARM, &direct));
        direct[110] = 6;
        assert!(!accepts(ARM, &direct));
        for (at, value) in [
            (SYMS + 32, 0), (SYMS + 32, 47), (SYMS + 40, 2), (SYMS + 44, 3),
            (SYMS + 56, 0), (80, 1), (152, 1), (156, 6), (INDICES + 40, 2),
            (INDICES + 32, 4), (RELA + 44, 0), (RELA + 44, 6), (RELA + 56, 8),
            (140, 0),
        ] {
            let mut bad = file;
            bad[at] = value;
            assert!(!accepts(ARM, &bad), "field at {at}");
        }
        for flags in [0, 3] {
            let mut target = file;
            target[DATA + 8] = flags;
            assert!(accepts(ARM, &target));
            for (at, value) in [(RELA + 32, 23), (RELA + 40, 1), (140, 2), (128, 1)] {
                let mut bad = target;
                bad[at] = value;
                assert!(!accepts(ARM, &bad), "field at {at}");
            }
        }
    }

    #[test]
    fn skipped_elf_relocations_bound_unknown_places_without_lowering() {
        for code in [0u32, u32::MAX] {
            let mut file = fixture();
            file[DATA + 8] = 0;
            file[136..140].copy_from_slice(&code.to_le_bytes());
            file[140] = 0;
            assert!(accepts(ARM, &file));
            file[128] = 9;
            assert!(!accepts(ARM, &file));
        }
        let mut compressed = [0; LEN + 32];
        compressed[..LEN].copy_from_slice(&fixture());
        compressed[DATA + 8..DATA + 16].copy_from_slice(&super::SHF_COMPRESSED.to_le_bytes());
        let Ok(data_at) = u64::try_from(LEN) else { panic!("fixture data offset exceeds u64") };
        compressed[DATA + 24..DATA + 32].copy_from_slice(&data_at.to_le_bytes());
        compressed[DATA + 32] = 32;
        compressed[LEN] = 1;
        compressed[LEN + 8] = 64;
        compressed[LEN + 16] = 1;
        compressed[128] = 56;
        assert!(accepts(ARM, &compressed));
        compressed[128] = 57;
        assert!(!accepts(ARM, &compressed));
        compressed[LEN + 12] = 1;
        compressed[132] = 1;
        compressed[128] = 56;
        assert!(accepts(ARM, &compressed));
        compressed[DATA + 8..DATA + 16].fill(0);
        compressed[STRINGS + 32] = 16;
        let Ok(names_at) = u64::try_from(compressed.len()) else { panic!("fixture names offset exceeds u64") };
        compressed[STRINGS + 24..STRINGS + 32].copy_from_slice(&names_at.to_le_bytes());
        compressed[DATA] = 3;
        compressed[LEN..LEN + 4].copy_from_slice(b"ZLIB");
        compressed[LEN + 4..LEN + 12].copy_from_slice(&0x1_0000_0040u64.to_be_bytes());
        let mut legacy = [0; LEN + 48];
        legacy[..LEN + 32].copy_from_slice(&compressed);
        legacy[LEN + 32..].copy_from_slice(b"\0x\0.zdebug_info\0");
        assert!(accepts(ARM, &legacy));
        legacy[128] = 57;
        assert!(!accepts(ARM, &legacy));
    }
}
