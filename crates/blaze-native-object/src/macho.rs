//! Mach-O relocatable objects for arm64 (`MH_OBJECT`, `CPU_TYPE_ARM64`), as clang writes them.
//!
//! Structures from Apple's `<mach-o/loader.h>`, `<mach-o/nlist.h>`, `<mach-o/reloc.h>` and
//! `<mach-o/arm64/reloc.h>` (the cctools / ld64 headers); the meaning of each `ARM64_RELOC_*`
//! as ld64 and lld's MachO port read it:
//!
//! - `mach_header_64` (32 bytes), then `ncmds` load commands in `sizeofcmds` bytes;
//! - `LC_SEGMENT_64` (72 bytes) and its `section_64`s (80 bytes each); a section's ordinal is its
//!   position over all segments, from 1 (`n_sect`, a non-extern relocation's `r_symbolnum`);
//! - `LC_SYMTAB`: `nlist_64` (16 bytes: `n_strx`, `n_type`, `n_sect`, `n_desc`, `n_value`) and
//!   the string table; `n_value` of an `N_SECT` symbol is an address in the object's own
//!   address space, so its offset is `n_value - section.addr`;
//! - `relocation_info` (8 bytes: `r_address`, then `r_symbolnum:24 r_pcrel:1 r_length:2
//!   r_extern:1 r_type:4`); `ARM64_RELOC_ADDEND` gives the next relocation its addend (in
//!   `r_symbolnum`, 24 bits signed); `ARM64_RELOC_SUBTRACTOR` names the subtracted symbol and the
//!   `ARM64_RELOC_UNSIGNED` right after it the added one; an `UNSIGNED`'s addend is the bytes at
//!   its place, and a non-extern one's bytes hold the target's address, so its addend is that
//!   minus the section's address. Instruction relocations carry no addend in the instruction.
//!
//! Load commands besides `LC_SEGMENT_64` and `LC_SYMTAB`: `LC_DYSYMTAB` (an index over the
//! symbol table, which is read whole), `LC_BUILD_VERSION` and `LC_VERSION_MIN_MACOSX` (the
//! deployment target, which the program's own record states), `LC_LINKER_OPTIMIZATION_HINT`
//! (hints a linker MAY use to relax ADRP sequences; skipping them leaves correct code) and
//! `LC_DATA_IN_CODE` (marks data inside code for disassemblers) are bounds checked only;
//! `LC_LINKER_OPTION` only when empty (its strings are `-l`/`-framework` options the link would
//! have to obey); any other is refused by number.

#![forbid(unsafe_code)]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use super::object::{
    Bind, Def, Object, Platform, Point, ReadError, Reloc, RelocKind, RelocTo, Section, SectionKind, Symbol, UnwindRow, at32, finish_relocs, fits, index,
    Names, offset, place_fits, push, slice, u8_at, u16_at, u32_at, u64_at, width,
};

/// `MH_MAGIC_64` as it stands in a little-endian file.
pub(crate) const MAGIC_BYTES: [u8; 4] = [0xcf, 0xfa, 0xed, 0xfe];

const MH_MAGIC_64: u32 = 0xfeed_facf;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MH_OBJECT: u32 = 0x1;
const HEADER_LEN: usize = 32;

const LC_SYMTAB: u32 = 0x2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_SEGMENT_64: u32 = 0x19;
const LC_VERSION_MIN_MACOSX: u32 = 0x24;
const LC_DATA_IN_CODE: u32 = 0x29;
const LC_LINKER_OPTION: u32 = 0x2d;
const LC_LINKER_OPTIMIZATION_HINT: u32 = 0x2e;
const LC_BUILD_VERSION: u32 = 0x32;

const SEGMENT_LEN: usize = 72;
const SECTION_LEN: usize = 80;
const NLIST_LEN: usize = 16;
const RELOC_LEN: usize = 8;
const COMPACT_UNWIND_ROW: usize = 32;

const SECTION_TYPE: u32 = 0x0000_00ff;
const S_REGULAR: u32 = 0x0;
const S_ZEROFILL: u32 = 0x1;
const S_CSTRING_LITERALS: u32 = 0x2;
const S_4BYTE_LITERALS: u32 = 0x3;
const S_8BYTE_LITERALS: u32 = 0x4;
const S_LITERAL_POINTERS: u32 = 0x5;
const S_MOD_INIT_FUNC_POINTERS: u32 = 0x9;
const S_MOD_TERM_FUNC_POINTERS: u32 = 0xa;
const S_COALESCED: u32 = 0xb;
const S_GB_ZEROFILL: u32 = 0xc;
const S_16BYTE_LITERALS: u32 = 0xe;
const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_DEBUG: u32 = 0x0200_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

const N_STAB: u8 = 0xe0;
const N_PEXT: u8 = 0x10;
const N_TYPE: u8 = 0x0e;
const N_EXT: u8 = 0x01;
const N_UNDF: u8 = 0x0;
const N_ABS: u8 = 0x2;
const N_SECT: u8 = 0xe;
const N_WEAK_REF: u16 = 0x0040;
const N_WEAK_DEF: u16 = 0x0080;

const ARM64_RELOC_UNSIGNED: u32 = 0;
const ARM64_RELOC_SUBTRACTOR: u32 = 1;
const ARM64_RELOC_BRANCH26: u32 = 2;
const ARM64_RELOC_PAGE21: u32 = 3;
const ARM64_RELOC_PAGEOFF12: u32 = 4;
const ARM64_RELOC_GOT_LOAD_PAGE21: u32 = 5;
const ARM64_RELOC_GOT_LOAD_PAGEOFF12: u32 = 6;
const ARM64_RELOC_POINTER_TO_GOT: u32 = 7;
const ARM64_RELOC_TLVP_LOAD_PAGE21: u32 = 8;
const ARM64_RELOC_TLVP_LOAD_PAGEOFF12: u32 = 9;
const ARM64_RELOC_ADDEND: u32 = 10;

/// One `relocation_info`, unpacked, with where it stands in the file.
#[derive(Clone, Copy)]
struct Raw {
    address: u32,
    symbolnum: u32,
    pcrel: bool,
    length: u32,
    external: bool,
    kind: u32,
    at: usize,
}

/// A section's relocation table, read after the symbols.
#[derive(Clone, Copy)]
struct Table {
    section: u32,
    reloff: usize,
    nreloc: usize,
}

/// Reads one Mach-O arm64 relocatable object in place.
pub fn read<'a>(bytes: &'a [u8]) -> Result<Object<'a>, ReadError> using alloc: Alloc<'a> {
    fits(bytes)?;
    if u32_at(bytes, 0)? != MH_MAGIC_64 {
        return Err(ReadError::WrongFormat { want: Platform::MacosArm64 });
    }
    let cpu = u32_at(bytes, 4)?;
    if cpu != CPU_TYPE_ARM64 {
        return Err(ReadError::Unsupported { what: "mach-o cputype (CPU_TYPE_ARM64 only)", value: cpu, at: 4 });
    }
    let filetype = u32_at(bytes, 12)?;
    if filetype != MH_OBJECT {
        return Err(ReadError::Unsupported { what: "mach-o filetype (MH_OBJECT only)", value: filetype, at: 12 });
    }
    let ncmds = u32_at(bytes, 16)?;
    let sizeofcmds = index(u64::from(u32_at(bytes, 20)?), 20)?;
    let cmds_end = offset(HEADER_LEN, sizeofcmds, 1, 20)?;
    slice(bytes, HEADER_LEN, sizeofcmds)?;
    if sizeofcmds % 8 != 0 || index(u64::from(ncmds), 16)? > sizeofcmds / 8 {
        return Err(ReadError::Malformed { what: "mach-o command count or alignment disagrees with sizeofcmds", at: 16 });
    }

    let mut object = LinearGuard::new(Object {
        sections: Vec::new(),
        symbols: Vec::new(),
        relocs: Vec::new(),
        unwind: Vec::new(),
        groups: Vec::new(),
    }, |object| object.drop_with(alloc));
    let Object { sections, symbols, relocs, unwind, .. } = &mut *object;
    let mut addresses = LinearGuard::new(Vec::<u64>::new(), move |v| v.drop_with(alloc));
    let mut tables = LinearGuard::new(Vec::<Table>::new(), move |v| v.drop_with(alloc));
    let mut ranges = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    push(&mut ranges, (0, cmds_end))?;
    let mut vm_ranges = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut symtab = None;
    let mut dysymtab = None;

    let mut at = HEADER_LEN;
    for _ in 0..ncmds {
        let Some(remaining) = cmds_end.checked_sub(at).filter(|&left| left >= 8) else {
            return Err(ReadError::Malformed { what: "missing mach-o load command header", at: at32(at) });
        };
        let cmd = u32_at(bytes, at)?;
        let size = index(u64::from(u32_at(bytes, at.strict_add(4))?), at.strict_add(4))?;
        if size < 8 || size % 8 != 0 || size > remaining {
            return Err(ReadError::Malformed { what: "a mach-o load command's cmdsize", at: at32(at) });
        }
        match cmd {
            LC_SEGMENT_64 => {
                if size < SEGMENT_LEN {
                    return Err(ReadError::Malformed { what: "LC_SEGMENT_64 shorter than segment_command_64", at: at32(at) });
                }
                let nsects = index(u64::from(u32_at(bytes, at.strict_add(64))?), at.strict_add(64))?;
                if offset(SEGMENT_LEN, nsects, SECTION_LEN, at.strict_add(64))? != size {
                    return Err(ReadError::Malformed { what: "LC_SEGMENT_64's sections disagree with cmdsize", at: at32(at) });
                }
                let vm = u64_at(bytes, at.strict_add(24))?;
                let vm_end = vm.checked_add(u64_at(bytes, at.strict_add(32))?)
                    .ok_or(ReadError::Malformed { what: "mach-o segment address overflow", at: at32(at.strict_add(24)) })?;
                let file = index(u64_at(bytes, at.strict_add(40))?, at.strict_add(40))?;
                let len = index(u64_at(bytes, at.strict_add(48))?, at.strict_add(48))?;
                slice(bytes, file, len)?;
                if len != 0 && file < cmds_end {
                    return Err(ReadError::Malformed { what: "mach-o segment overlaps commands", at: at32(at.strict_add(40)) });
                }
                for n in 0..nsects {
                    let s = offset(at.strict_add(SEGMENT_LEN), n, SECTION_LEN, at)?;
                    read_section(bytes, s, sections, &mut addresses, &mut tables, &mut ranges, &mut vm_ranges, vm..vm_end, file..file.strict_add(len))?;
                }
            }
            LC_SYMTAB => {
                if size != 24 {
                    return Err(ReadError::Malformed { what: "incorrect LC_SYMTAB size", at: at32(at) });
                }
                if symtab.is_some() {
                    return Err(ReadError::Malformed { what: "a second LC_SYMTAB", at: at32(at) });
                }
                let symoff = index(u64::from(u32_at(bytes, at.strict_add(8))?), at.strict_add(8))?;
                let nsyms = index(u64::from(u32_at(bytes, at.strict_add(12))?), at.strict_add(12))?;
                let stroff = index(u64::from(u32_at(bytes, at.strict_add(16))?), at.strict_add(16))?;
                let strsize = index(u64::from(u32_at(bytes, at.strict_add(20))?), at.strict_add(20))?;
                let sym_len = offset(0, nsyms, NLIST_LEN, at.strict_add(12))?;
                slice(bytes, symoff, sym_len)?;
                let strings = slice(bytes, stroff, strsize)?;
                if !strings.is_empty() && strings.last() != Some(&0) {
                    return Err(ReadError::Malformed { what: "unterminated mach-o string table", at: at32(stroff) });
                }
                if nsyms != 0 {
                    push(&mut ranges, (symoff, symoff.strict_add(sym_len)))?;
                }
                if strsize != 0 {
                    push(&mut ranges, (stroff, stroff.strict_add(strsize)))?;
                }
                symtab = Some((symoff, nsyms, stroff, strsize));
            }
            LC_DYSYMTAB => {
                if size != 80 || dysymtab.is_some() {
                    return Err(ReadError::Malformed { what: "duplicate or incorrectly sized LC_DYSYMTAB", at: at32(at) });
                }
                dysymtab = Some(at);
                // TOC, dylib_module_64, references, indirect symbols and two relocation arrays.
                for (field, stride) in [(32, 8), (40, 56), (48, 4), (56, 4), (64, RELOC_LEN), (72, RELOC_LEN)] {
                    auxiliary_table(bytes, at.strict_add(field), stride, &mut ranges)?;
                }
            }
            LC_BUILD_VERSION => {
                if size < 24 || index(u64::from(u32_at(bytes, at.strict_add(20))?), at.strict_add(20))? != size.strict_sub(24) / 8 {
                    return Err(ReadError::Malformed { what: "LC_BUILD_VERSION tool count disagrees with cmdsize", at: at32(at) });
                }
            }
            LC_VERSION_MIN_MACOSX | LC_LINKER_OPTIMIZATION_HINT | LC_DATA_IN_CODE => {
                if size != 16 {
                    return Err(ReadError::Malformed { what: "incorrect mach-o load command size", at: at32(at) });
                }
                if cmd != LC_VERSION_MIN_MACOSX {
                    auxiliary_table(bytes, at.strict_add(8), 1, &mut ranges)?;
                }
            }
            LC_LINKER_OPTION => {
                if size < 12 {
                    return Err(ReadError::Malformed { what: "short LC_LINKER_OPTION", at: at32(at) });
                }
                let count = u32_at(bytes, at.strict_add(8))?;
                if count != 0 {
                    return Err(ReadError::Unsupported { what: "LC_LINKER_OPTION", value: count, at: at32(at) });
                }
            }
            other => return Err(ReadError::Unsupported { what: "mach-o load command", value: other, at: at32(at) }),
        }
        at = at.strict_add(size);
    }
    if at != cmds_end {
        return Err(ReadError::Malformed { what: "ncmds does not consume sizeofcmds", at: 20 });
    }
    if let Some(command) = dysymtab {
        let (_, nsyms, _, _) = symtab.ok_or(ReadError::Malformed { what: "LC_DYSYMTAB without LC_SYMTAB", at: at32(command) })?;
        for delta in [8, 16, 24] {
            let field = command.strict_add(delta);
            let start = index(u64::from(u32_at(bytes, field)?), field)?;
            let count = index(u64::from(u32_at(bytes, field.strict_add(4))?), field.strict_add(4))?;
            if offset(start, count, 1, field)? > nsyms {
                return Err(ReadError::Malformed { what: "LC_DYSYMTAB range outside LC_SYMTAB", at: at32(field) });
            }
        }
    }
    // Reject aliases before expanding any relocation or compact unwind rows.
    ranges.sort_unstable();
    for (prev, curr) in ranges.iter().zip(ranges.iter().skip(1)) {
        if curr.0 < prev.1 {
            return Err(ReadError::Malformed { what: "overlapping mach-o headers, sections or tables", at: at32(curr.0) });
        }
    }
    vm_ranges.sort_unstable();
    for (prev, curr) in vm_ranges.iter().zip(vm_ranges.iter().skip(1)) {
        if curr.0 < prev.1 {
            return Err(ReadError::Malformed { what: "overlapping mach-o section addresses", at: at32(curr.2) });
        }
    }

    if let Some((symoff, nsyms, stroff, strsize)) = symtab {
        let strtab = LinearGuard::new(Names::new(slice(bytes, stroff, strsize)?, 0).map_err(ReadError::Alloc)?, |v| v.drop_with(alloc));
        for n in 0..nsyms {
            let symbol = read_symbol(bytes, offset(symoff, n, NLIST_LEN, symoff)?, &strtab, &addresses, sections)?;
            push(symbols, symbol)?;
        }
    }

    for table in tables.iter() {
        read_relocs(bytes, *table, sections, &addresses, symbols.len(), relocs)?;
    }
    finish_relocs(relocs, sections, Platform::MacosArm64)?;

    for section in sections.iter() {
        if section.kind == SectionKind::CompactUnwind {
            read_compact_unwind(section, sections, relocs, symbols, unwind)?;
        }
    }

    Ok(LinearGuard::dismiss(object))
}

/// An offset/count pair in a load command, bounded before recording the occupied bytes.
fn auxiliary_table(bytes: &[u8], field: usize, stride: usize, ranges: &mut Vec<(usize, usize)>) -> Result<(), ReadError> using alloc: Alloc<'_> {
    let start = index(u64::from(u32_at(bytes, field)?), field)?;
    let count = index(u64::from(u32_at(bytes, field.strict_add(4))?), field.strict_add(4))?;
    let end = offset(start, count, stride, field)?;
    if end > bytes.len() {
        return Err(ReadError::Truncated { at: at32(start) });
    }
    if count != 0 {
        push(ranges, (start, end))?;
    }
    Ok(())
}

/// One `section_64` at `at`.
fn read_section<'a>(
    bytes: &'a [u8],
    at: usize,
    sections: &mut Vec<Section<'a>>,
    addresses: &mut Vec<u64>,
    tables: &mut Vec<Table>,
    ranges: &mut Vec<(usize, usize)>,
    vm_ranges: &mut Vec<(u64, u64, usize)>,
    vm: core::ops::Range<u64>,
    file: core::ops::Range<usize>,
) -> Result<(), ReadError> using alloc: Alloc<'_> {
    let name = trim_nul(slice(bytes, at, 16)?);
    let segment = trim_nul(slice(bytes, at.strict_add(16), 16)?);
    let addr = u64_at(bytes, at.strict_add(32))?;
    let size = u64_at(bytes, at.strict_add(40))?;
    let file_offset = index(u64::from(u32_at(bytes, at.strict_add(48))?), at.strict_add(48))?;
    let align = u32_at(bytes, at.strict_add(52))?;
    let reloff = index(u64::from(u32_at(bytes, at.strict_add(56))?), at.strict_add(56))?;
    let nreloc = index(u64::from(u32_at(bytes, at.strict_add(60))?), at.strict_add(60))?;
    let flags = u32_at(bytes, at.strict_add(64))?;
    let kind = kind_of(segment, name, flags, at)?;
    let align_log2 = match u8::try_from(align) {
        Ok(log2) if log2 < 64 => log2,
        Ok(_) | Err(_) => return Err(ReadError::Malformed { what: "a mach-o section's align (log2) is 64 or more", at: at32(at.strict_add(52)) }),
    };
    if size != 0 {
        let end = addr.checked_add(size).filter(|&end| addr >= vm.start && end <= vm.end && addr.is_multiple_of(1u64.strict_shl(align)))
            .ok_or(ReadError::Malformed { what: "misaligned or out-of-segment mach-o section", at: at32(at.strict_add(32)) })?;
        push(vm_ranges, (addr, end, at.strict_add(32)))?;
    }
    let contents: &[u8] = match kind {
        SectionKind::ZeroFill | SectionKind::ThreadZero => &[],
        SectionKind::Code | SectionKind::ReadOnly | SectionKind::CStrings | SectionKind::Data
        | SectionKind::ThreadData | SectionKind::ThreadVars | SectionKind::InitPointers | SectionKind::TermPointers
        | SectionKind::EhFrame | SectionKind::CompactUnwind | SectionKind::ExceptTable | SectionKind::Skip
        | SectionKind::Other => slice(bytes, file_offset, index(size, at.strict_add(40))?)?,
    };
    // `n_sect` is one byte and counts from 1: a 256th section could not be named.
    let number = u32::try_from(sections.len())
        .map_err(|cause| ReadError::Integer { what: "mach-o section index", at: at32(at), cause })?;
    if number >= 255 {
        return Err(ReadError::Malformed { what: "more than 255 mach-o sections (n_sect is one byte)", at: at32(at) });
    }
    if !contents.is_empty() {
        let end = file_offset.strict_add(contents.len()); // slice validated this range
        if file_offset < file.start || end > file.end {
            return Err(ReadError::Malformed { what: "mach-o section outside its segment's file bytes", at: at32(at.strict_add(48)) });
        }
        push(ranges, (file_offset, end))?;
    }
    push(sections, Section { segment, name, kind, align_log2, bytes: contents, size, relocs: 0..0 })?;
    push(addresses, addr)?;
    if nreloc > 0 {
        let end = offset(reloff, nreloc, RELOC_LEN, at.strict_add(56))?;
        if end > bytes.len() {
            return Err(ReadError::Truncated { at: at32(reloff) });
        }
        push(ranges, (reloff, end))?;
        push(tables, Table { section: number, reloff, nreloc })?;
    }
    Ok(())
}

/// A section's kind: by name for the sections that mean something by name, then by
/// `S_ATTR_DEBUG`, then by type (`<mach-o/loader.h>` `SECTION_TYPE`).
///
/// Refused by number (`Unsupported`): indirect-symbol-table sections (`S_NON_LAZY_SYMBOL_POINTERS`
/// `0x6`, `S_LAZY_SYMBOL_POINTERS` `0x7`, `S_SYMBOL_STUBS` `0x8`, `S_LAZY_DYLIB_SYMBOL_POINTERS`
/// `0x10`, `S_THREAD_LOCAL_VARIABLE_POINTERS` `0x14`, which bind via `LC_DYSYMTAB` without
/// relocations and are not emitted by arm64 clang in `MH_OBJECT`), linker-output-only
/// `S_INIT_FUNC_OFFSETS` (`0x16`), and sections whose runtime semantics require preserving their
/// section type in the linked image (`S_INTERPOSING` `0xd`, `S_DTRACE_DOF` `0xf`,
/// `S_THREAD_LOCAL_INIT_FUNCTION_POINTERS` `0x15`).
fn kind_of(segment: &[u8], name: &[u8], flags: u32, at: usize) -> Result<SectionKind, ReadError> {
    match (segment, name) {
        (b"__TEXT", b"__eh_frame") => return Ok(SectionKind::EhFrame),
        (b"__LD", b"__compact_unwind") => return Ok(SectionKind::CompactUnwind),
        (b"__TEXT", b"__gcc_except_tab") => return Ok(SectionKind::ExceptTable),
        (b"__LLVM", b"__addrsig") => return Ok(SectionKind::Skip),
        _ => {}
    }
    if segment == b"__DWARF" || flags & S_ATTR_DEBUG != 0 {
        return Ok(SectionKind::Skip);
    }
    if segment == b"__LLVM" {
        return Ok(SectionKind::Other);
    }
    Ok(match flags & SECTION_TYPE {
        S_REGULAR | S_COALESCED => {
            if flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS) != 0 {
                SectionKind::Code
            } else if segment == b"__TEXT" {
                SectionKind::ReadOnly
            } else {
                SectionKind::Data
            }
        }
        S_4BYTE_LITERALS | S_8BYTE_LITERALS | S_16BYTE_LITERALS => {
            if segment == b"__TEXT" {
                SectionKind::ReadOnly
            } else {
                SectionKind::Data
            }
        }
        // Pointer-sized references to literal sections (e.g. `__DATA,__objc_selrefs`,
        // `__DATA_CONST,__objc_selrefs`): laid in writable data so their 64-bit relocations
        // receive load-time rebase fixups.
        S_LITERAL_POINTERS => SectionKind::Data,
        S_ZEROFILL | S_GB_ZEROFILL => SectionKind::ZeroFill,
        S_CSTRING_LITERALS => SectionKind::CStrings,
        S_THREAD_LOCAL_REGULAR => SectionKind::ThreadData,
        S_THREAD_LOCAL_ZEROFILL => SectionKind::ThreadZero,
        S_THREAD_LOCAL_VARIABLES => SectionKind::ThreadVars,
        S_MOD_INIT_FUNC_POINTERS => SectionKind::InitPointers,
        S_MOD_TERM_FUNC_POINTERS => SectionKind::TermPointers,
        other => return Err(ReadError::Unsupported { what: "mach-o section type", value: other, at: at32(at.strict_add(64)) }),
    })
}

/// One `nlist_64` at `at`.
fn read_symbol<'a>(bytes: &'a [u8], at: usize, strtab: &Names<'a>, addresses: &[u64], sections: &[Section<'_>]) -> Result<Symbol<'a>, ReadError> {
    let strx = index(u64::from(u32_at(bytes, at)?), at)?;
    let n_type = u8_at(bytes, at.strict_add(4))?;
    let n_sect = u8_at(bytes, at.strict_add(5))?;
    let n_desc = u16_at(bytes, at.strict_add(6))?;
    let n_value = u64_at(bytes, at.strict_add(8))?;
    if n_type & N_STAB != 0 {
        return Err(ReadError::Unsupported { what: "mach-o stab (debugging) symbol", value: u32::from(n_type), at: at32(at.strict_add(4)) });
    }
    let name = strtab.at(strx, at)?;
    if n_type & N_TYPE != N_SECT && n_sect != 0 {
        return Err(ReadError::Malformed { what: "non-section mach-o symbol has nonzero n_sect", at: at32(at.strict_add(5)) });
    }
    let external = n_type & N_EXT != 0;
    let def = match n_type & N_TYPE {
        N_UNDF if external && n_value != 0 => {
            // A tentative definition: `n_value` is the size, `GET_COMM_ALIGN(n_desc)` the
            // alignment's log2 (`<mach-o/nlist.h>`).
            let [_, high] = n_desc.to_le_bytes();
            Def::Common { size: n_value, align_log2: high & 0x0f }
        }
        N_UNDF => Def::Undefined,
        N_ABS => Def::Absolute(n_value),
        N_SECT => {
            let invalid = ReadError::Malformed {
                what: "an N_SECT symbol's n_sect names no section",
                at: at32(at.strict_add(5)),
            };
            let section = n_sect.checked_sub(1).ok_or(invalid)?;
            let base = *addresses.get(usize::from(section)).ok_or(invalid)?;
            let offset = n_value.checked_sub(base).ok_or(ReadError::Malformed { what: "an N_SECT symbol's n_value is below its section's address", at: at32(at.strict_add(8)) })?;
            if offset > sections.get(usize::from(section)).ok_or(invalid)?.size {
                return Err(ReadError::Malformed { what: "an N_SECT symbol starts past its section", at: at32(at.strict_add(8)) });
            }
            Def::In { section: u32::from(section), offset }
        }
        other => return Err(ReadError::Unsupported { what: "mach-o symbol type (N_UNDF, N_ABS, N_SECT only)", value: u32::from(other), at: at32(at.strict_add(4)) }),
    };
    if def == Def::Undefined && !external {
        return Err(ReadError::Malformed { what: "an undefined mach-o symbol that is not N_EXT", at: at32(at.strict_add(4)) });
    }
    let bind = if external {
        match def {
            Def::Undefined if n_desc & N_WEAK_REF != 0 => Bind::WeakUndefined,
            Def::Undefined => Bind::Global,
            Def::Common { .. } | Def::Absolute(_) | Def::In { .. } if n_desc & N_WEAK_DEF != 0 => Bind::Weak,
            Def::Common { .. } | Def::Absolute(_) | Def::In { .. } => Bind::Global,
        }
    } else {
        Bind::Local
    };
    Ok(Symbol { name, def, bind, hidden: n_type & N_PEXT != 0 })
}

fn raw_at(bytes: &[u8], at: usize) -> Result<Raw, ReadError> {
    let address = u32_at(bytes, at)?;
    let word = u32_at(bytes, at.strict_add(4))?;
    if address & 0x8000_0000 != 0 {
        return Err(ReadError::Unsupported { what: "mach-o scattered relocation (R_SCATTERED)", value: address, at: at32(at) });
    }
    Ok(Raw {
        address,
        symbolnum: word & 0x00ff_ffff,
        pcrel: (word >> 24) & 1 != 0,
        length: (word >> 25) & 3,
        external: (word >> 27) & 1 != 0,
        kind: word >> 28,
        at,
    })
}

/// One section's relocation table, ADDEND and SUBTRACTOR pairs folded into one [`Reloc`] each.
fn read_relocs(bytes: &[u8], table: Table, sections: &[Section<'_>], addresses: &[u64], nsyms: usize, relocs: &mut Vec<Reloc>) -> Result<(), ReadError> using alloc: Alloc<'_> {
    let section = sections.get(index(u64::from(table.section), table.reloff)?).ok_or(ReadError::Malformed {
        what: "mach-o relocation table names no section", at: at32(table.reloff),
    })?;
    let mut records = (0..table.nreloc).map(|n| {
        raw_at(bytes, offset(table.reloff, n, RELOC_LEN, table.reloff)?)
    });
    // Skipped sections contribute no writes. Check references without imposing
    // linker-specific relocation support on debug data.
    if section.kind == SectionKind::Skip {
        for record in records {
            let raw = record?;
            // r_length occupies two bits, so this width is at most eight.
            if u64::from(raw.address).strict_add(1u64.strict_shl(raw.length)) > section.size {
                return Err(ReadError::Malformed { what: "mach-o relocation outside skipped section", at: at32(raw.at) });
            }
            // R_ABS has no section reference. ADDEND encodes an immediate.
            if raw.kind != ARM64_RELOC_ADDEND && (raw.external || raw.symbolnum != 0) {
                let _ = target(raw, addresses, nsyms)?;
            }
        }
        return Ok(());
    }
    while let Some(record) = records.next() {
        let raw = record?;
        let paired = match raw.kind {
            ARM64_RELOC_ADDEND | ARM64_RELOC_SUBTRACTOR => {
                let Some(next) = records.next() else {
                    return Err(ReadError::Malformed { what: "ARM64_RELOC_ADDEND or SUBTRACTOR is the last relocation of its section", at: at32(raw.at) });
                };
                let next = next?;
                if next.address != raw.address {
                    return Err(ReadError::Malformed { what: "ARM64_RELOC_ADDEND or SUBTRACTOR's next relocation is at another address", at: at32(next.at) });
                }
                Some(next)
            }
            _ => None,
        };
        let reloc = match (raw.kind, paired) {
            (ARM64_RELOC_ADDEND, Some(next)) => {
                shape(raw, false, 2)?;
                if raw.external {
                    return Err(ReadError::Malformed { what: "external ARM64_RELOC_ADDEND", at: at32(raw.at) });
                }
                if !matches!(next.kind, ARM64_RELOC_BRANCH26 | ARM64_RELOC_PAGE21 | ARM64_RELOC_PAGEOFF12) {
                    return Err(ReadError::Unsupported { what: "ARM64_RELOC_ADDEND before a relocation other than BRANCH26, PAGE21 or PAGEOFF12", value: next.kind, at: at32(next.at) });
                }
                // `r_symbolnum` holds the addend, 24 bits, sign-extended.
                let addend = i64::from(i32::from_ne_bytes((raw.symbolnum << 8).to_ne_bytes()) >> 8);
                one(next, addend, table.section, section, addresses, nsyms)?
            }
            (ARM64_RELOC_SUBTRACTOR, Some(next)) => {
                delta(raw, next, table.section, section, addresses, nsyms)?
            }
            (_, Some(_) | None) => {
                one(raw, 0, table.section, section, addresses, nsyms)?
            }
        };
        push(relocs, reloc)?;
    }
    Ok(())
}

/// What a relocation refers to, and the address to take off a non-extern `UNSIGNED`'s bytes.
fn target(raw: Raw, addresses: &[u64], nsyms: usize) -> Result<(RelocTo, u64), ReadError> {
    if raw.external {
        if index(u64::from(raw.symbolnum), raw.at)? >= nsyms {
            return Err(ReadError::Malformed { what: "a mach-o relocation's r_symbolnum names no symbol", at: at32(raw.at) });
        }
        return Ok((RelocTo::Symbol(raw.symbolnum), 0));
    }
    let Some(number) = raw.symbolnum.checked_sub(1) else {
        return Err(ReadError::Unsupported { what: "mach-o R_ABS relocation (non-extern, section 0)", value: raw.kind, at: at32(raw.at) });
    };
    let section = index(u64::from(number), raw.at)?;
    let base = *addresses.get(section).ok_or(ReadError::Malformed { what: "a non-extern mach-o relocation's r_symbolnum names no section", at: at32(raw.at) })?;
    Ok((RelocTo::Section(number), base))
}

/// Keep both the relocation's file offset and the failing section-relative read.
fn at_relocation(error: ReadError, at: usize) -> ReadError {
    if let ReadError::Truncated { at: place } = error {
        return ReadError::TruncatedPlace { at: at32(at), place };
    }
    error
}

/// The signed value of `width` bytes at a relocation's place (an `UNSIGNED`'s addend).
fn embedded(section: &Section<'_>, place: u32, width: usize, at: usize) -> Result<i64, ReadError> {
    let place = index(u64::from(place), at)?;
    match width {
        4 => Ok(i64::from(i32::from_ne_bytes(u32_at(section.bytes, place).map_err(|e| at_relocation(e, at))?.to_ne_bytes()))),
        8 => Ok(i64::from_ne_bytes(u64_at(section.bytes, place).map_err(|e| at_relocation(e, at))?.to_ne_bytes())),
        _ => Err(ReadError::Malformed { what: "invalid mach-o embedded addend width", at: at32(at) }),
    }
}

/// `pcrel` and `length` as the type requires them; otherwise the relocation is malformed.
fn shape(raw: Raw, pcrel: bool, length: u32) -> Result<(), ReadError> {
    if raw.pcrel != pcrel || raw.length != length {
        return Err(ReadError::Malformed { what: "a mach-o relocation's r_pcrel or r_length does not fit its r_type", at: at32(raw.at) });
    }
    Ok(())
}

/// One relocation that is not part of a SUBTRACTOR pair; `addend` is an ADDEND's, or 0.
fn one(raw: Raw, addend: i64, number: u32, section: &Section<'_>, addresses: &[u64], nsyms: usize) -> Result<Reloc, ReadError> {
    let kind = match raw.kind {
        ARM64_RELOC_UNSIGNED => {
            if raw.pcrel {
                return Err(ReadError::Unsupported { what: "mach-o UNSIGNED with r_pcrel", value: raw.kind, at: at32(raw.at) });
            }
            match raw.length {
                2 => RelocKind::Abs32,
                3 => RelocKind::Abs64,
                other => return Err(ReadError::Unsupported { what: "mach-o UNSIGNED r_length (2 or 3 only)", value: other, at: at32(raw.at) }),
            }
        }
        ARM64_RELOC_BRANCH26 => {
            shape(raw, true, 2)?;
            RelocKind::Branch26
        }
        ARM64_RELOC_PAGE21 => {
            shape(raw, true, 2)?;
            RelocKind::Page21
        }
        ARM64_RELOC_PAGEOFF12 => {
            shape(raw, false, 2)?;
            RelocKind::PageOff12 { scale_log2: 0 }
        }
        ARM64_RELOC_GOT_LOAD_PAGE21 => {
            shape(raw, true, 2)?;
            RelocKind::GotPage21
        }
        ARM64_RELOC_GOT_LOAD_PAGEOFF12 => {
            shape(raw, false, 2)?;
            RelocKind::GotPageOff12
        }
        ARM64_RELOC_POINTER_TO_GOT => {
            if !raw.pcrel {
                return Err(ReadError::Unsupported { what: "mach-o POINTER_TO_GOT without r_pcrel", value: raw.kind, at: at32(raw.at) });
            }
            shape(raw, true, 2)?;
            RelocKind::GotRel32
        }
        ARM64_RELOC_TLVP_LOAD_PAGE21 => {
            shape(raw, true, 2)?;
            RelocKind::TlvPage21
        }
        ARM64_RELOC_TLVP_LOAD_PAGEOFF12 => {
            shape(raw, false, 2)?;
            RelocKind::TlvPageOff12
        }
        other => return Err(ReadError::Unsupported { what: "mach-o reloc", value: other, at: at32(raw.at) }),
    };
    let place = place_fits(u64::from(raw.address), kind, section.size, raw.at, Platform::MacosArm64)?;
    if !raw.external && raw.kind != ARM64_RELOC_UNSIGNED {
        // clang writes section-relative (non-extern) arm64 relocations only for pointer-sized
        // data; an instruction's target is always a symbol (its `ltmp` symbols exist for this).
        return Err(ReadError::Unsupported { what: "mach-o non-extern relocation other than UNSIGNED", value: raw.kind, at: at32(raw.at) });
    }
    let (to, base) = target(raw, addresses, nsyms)?;
    let (kind, addend) = match kind {
        RelocKind::Abs32 | RelocKind::Abs64 => {
            let value = embedded(section, place, width(kind, Platform::MacosArm64), raw.at)?;
            (kind, value.checked_sub_unsigned(base).ok_or(ReadError::Malformed { what: "a non-extern UNSIGNED's bytes are below its section's address", at: at32(raw.at) })?)
        }
        RelocKind::PageOff12 { .. } => (RelocKind::PageOff12 { scale_log2: pageoff_scale(section, place, raw.at)? }, addend),
        RelocKind::Rel32 | RelocKind::Rel64 | RelocKind::Delta32 { .. } | RelocKind::Delta64 { .. }
        | RelocKind::Branch26 | RelocKind::CondBranch19 | RelocKind::TestBranch14 | RelocKind::Page21
        | RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotRel32
        | RelocKind::TlvPage21 | RelocKind::TlvPageOff12
        | RelocKind::TlsDescPage21 | RelocKind::TlsDescLo12 | RelocKind::TlsDescAdd | RelocKind::TlsDescCall
        | RelocKind::TlsIePage21 | RelocKind::TlsIeLo12 | RelocKind::TlsLeHi12 | RelocKind::TlsLeLo12
        | RelocKind::Plt32 | RelocKind::GotPcRel32 | RelocKind::TlsIePcRel32 | RelocKind::TlsDescPcRel32 | RelocKind::TlsLe32 => (kind, addend),
    };
    Ok(Reloc { section: number, offset: place, kind, to, addend })
}

/// A SUBTRACTOR (`minus`) and the UNSIGNED after it (`plus`): `plus - minus + addend`, the
/// addend being the bytes at the place.
fn delta(minus: Raw, plus: Raw, number: u32, section: &Section<'_>, addresses: &[u64], nsyms: usize) -> Result<Reloc, ReadError> {
    if plus.kind != ARM64_RELOC_UNSIGNED {
        return Err(ReadError::Malformed { what: "ARM64_RELOC_SUBTRACTOR not followed by UNSIGNED", at: at32(plus.at) });
    }
    if minus.pcrel || plus.pcrel || minus.length != plus.length {
        return Err(ReadError::Malformed { what: "a SUBTRACTOR pair's r_pcrel or r_length differ", at: at32(minus.at) });
    }
    if !minus.external {
        return Err(ReadError::Unsupported { what: "mach-o non-extern SUBTRACTOR", value: minus.kind, at: at32(minus.at) });
    }
    let (minus_to, _) = target(minus, addresses, nsyms)?;
    let kind = match minus.length {
        2 => RelocKind::Delta32 { minus: minus_to },
        3 => RelocKind::Delta64 { minus: minus_to },
        other => return Err(ReadError::Unsupported { what: "mach-o SUBTRACTOR r_length (2 or 3 only)", value: other, at: at32(minus.at) }),
    };
    let place = place_fits(u64::from(plus.address), kind, section.size, plus.at, Platform::MacosArm64)?;
    let (to, base) = target(plus, addresses, nsyms)?;
    let value = embedded(section, place, width(kind, Platform::MacosArm64), plus.at)?;
    let addend = value.checked_sub_unsigned(base).ok_or(ReadError::Malformed { what: "a SUBTRACTOR pair's bytes are below its section's address", at: at32(plus.at) })?;
    Ok(Reloc { section: number, offset: place, kind, to, addend })
}

/// PAGEOFF12's scale, read from the instruction: an ADD (immediate) takes the low 12 bits as
/// they are (0); a load or store (unsigned immediate) scales them by its access size, `size` in
/// bits 30-31, and 4 for the 128-bit SIMD form (`size` 0 with `V` and `opc<1>` set) (Arm ARM,
/// "Load/store register (unsigned immediate)"; lld's `encodePageOff12`).
fn pageoff_scale(section: &Section<'_>, place: u32, at: usize) -> Result<u8, ReadError> {
    let p = index(u64::from(place), at)?;
    let insn = u32_at(section.bytes, p).map_err(|e| at_relocation(e, at))?;
    if insn & 0x7fc0_0000 == 0x1100_0000 {
        return Ok(0);
    }
    if insn & 0x3b00_0000 == 0x3900_0000 {
        let [_, _, _, high] = insn.to_le_bytes();
        let size = high >> 6;
        if size == 0 && insn & 0x0480_0000 == 0x0480_0000 {
            return Ok(4);
        }
        return Ok(size);
    }
    Err(ReadError::Unsupported { what: "PAGEOFF12 on an instruction that is neither ADD (immediate) nor a load or store (unsigned immediate)", value: insn, at: at32(at) })
}

/// The place an Abs64 relocation points at: a section plus the addend, or a defined symbol
/// plus the addend.
fn point_of(reloc: &Reloc, symbols: &[Symbol<'_>], what: &'static str) -> Result<Point, ReadError> {
    let malformed = ReadError::Malformed { what, at: reloc.offset };
    let (section, base) = match reloc.to {
        RelocTo::Section(s) => (s, 0u64),
        RelocTo::Symbol(k) => {
            let i = usize::try_from(k)
                .map_err(|cause| ReadError::Integer { what: "relocation symbol index", at: reloc.offset, cause })?;
            match symbols.get(i).map(|s| s.def) {
                Some(Def::In { section, offset }) => (section, offset),
                Some(Def::Undefined | Def::Common { .. } | Def::Absolute(_)) | None => return Err(malformed),
            }
        }
    };
    let offset = base.checked_add_signed(reloc.addend).ok_or(malformed)?;
    Ok(Point { section, offset })
}

/// The rows of one `__LD,__compact_unwind` section; `Malformed`'s `at` here is the row's
/// offset in the section.
fn read_compact_unwind(section: &Section<'_>, sections: &[Section<'_>], relocs: &[Reloc], symbols: &[Symbol<'_>], unwind: &mut Vec<UnwindRow>) -> Result<(), ReadError> using alloc: Alloc<'_> {
    if section.bytes.len() % COMPACT_UNWIND_ROW != 0 {
        return Err(ReadError::Malformed { what: "__compact_unwind's size is not a multiple of 32", at: 0 });
    }
    let start = index(u64::from(section.relocs.start), 0)?;
    let end = index(u64::from(section.relocs.end), 0)?;
    let own = relocs.get(start..end).ok_or(ReadError::Malformed { what: "invalid compact unwind relocation range", at: 0 })?;
    for r in own {
        if !matches!(index(u64::from(r.offset), 0)? % COMPACT_UNWIND_ROW, 0 | 16 | 24) {
            return Err(ReadError::Malformed { what: "a compact unwind relocation outside a pointer field", at: r.offset });
        }
    }
    let at = |offset: u32| match own.binary_search_by_key(&offset, |r| r.offset) {
        Ok(i) => own.get(i),
        Err(_) => None,
    };
    let section_size = |point: Point, row_at: u32| -> Result<u64, ReadError> {
        let invalid = ReadError::Malformed { what: "compact unwind pointer names no section", at: row_at };
        let i = usize::try_from(point.section)
            .map_err(|cause| ReadError::Integer { what: "compact unwind section index", at: row_at, cause })?;
        Ok(sections.get(i).ok_or(invalid)?.size)
    };
    for row in 0..section.bytes.len() / COMPACT_UNWIND_ROW {
        let base = row.strict_mul(COMPACT_UNWIND_ROW);
        // fits(bytes) and the complete 32-byte row bound every field offset to u32.
        let row_at = at32(base);
        let function = match at(row_at) {
            Some(r) if r.kind == RelocKind::Abs64 => point_of(r, symbols, "a compact unwind row's function is not defined in this object")?,
            Some(_) | None => return Err(ReadError::Malformed { what: "a compact unwind row without an UNSIGNED 64-bit relocation for its function", at: row_at }),
        };
        let personality = match at(row_at.strict_add(16)) {
            Some(r) if r.kind == RelocKind::Abs64 && r.addend == 0 => Some(r.to),
            Some(_) => return Err(ReadError::Malformed { what: "a compact unwind row's personality relocation is not an UNSIGNED 64-bit with no addend", at: row_at }),
            None if u64_at(section.bytes, base.strict_add(16))? == 0 => None,
            None => return Err(ReadError::Malformed { what: "a compact unwind row's personality is nonzero with no relocation", at: row_at }),
        };
        let lsda = match at(row_at.strict_add(24)) {
            Some(r) if r.kind == RelocKind::Abs64 => Some(point_of(r, symbols, "a compact unwind row's LSDA is not defined in this object")?),
            Some(_) => return Err(ReadError::Malformed { what: "a compact unwind row's LSDA relocation is not an UNSIGNED 64-bit", at: row_at }),
            None if u64_at(section.bytes, base.strict_add(24))? == 0 => None,
            None => return Err(ReadError::Malformed { what: "a compact unwind row's LSDA is nonzero with no relocation", at: row_at }),
        };
        let length = u32_at(section.bytes, base.strict_add(8))?;
        let size = section_size(function, row_at)?;
        if !matches!(function.offset.checked_add(u64::from(length)), Some(end) if end <= size) {
            return Err(ReadError::Malformed { what: "compact unwind function extends past its section", at: row_at });
        }
        if let Some(p) = lsda {
            if p.offset >= section_size(p, row_at)? {
                return Err(ReadError::Malformed { what: "compact unwind LSDA outside its section", at: row_at });
            }
        }
        push(unwind, UnwindRow { function, length, encoding: u32_at(section.bytes, base.strict_add(12))?, personality, lsda })?;
    }
    Ok(())
}

fn trim_nul(field: &[u8]) -> &[u8] {
    field.split(|&b| b == 0).next().unwrap_or(field)
}

#[cfg(test)]
mod tests {
    use super::{
        CPU_TYPE_ARM64, LC_BUILD_VERSION, LC_DYSYMTAB, LC_SEGMENT_64, LC_SYMTAB,
        LC_VERSION_MIN_MACOSX, MH_MAGIC_64, MH_OBJECT, Platform, S_ATTR_DEBUG,
    };
    use crate::object::tests::accepts;

    fn put(bytes: &mut [u8], at: usize, value: u32) {
        let Some(field) = bytes.get_mut(at..at + 4) else { panic!("missing fixture field at {at}") };
        field.copy_from_slice(&value.to_le_bytes());
    }

    // One eight-byte section, an external UNSIGNED relocation, one N_SECT symbol
    // and a string table with an unreferenced trailing empty string.
    fn fixture() -> [u8; 244] {
        let mut bytes = [0; 244];
        for (at, value) in [
            (0, MH_MAGIC_64), (4, CPU_TYPE_ARM64), (12, MH_OBJECT), (16, 2), (20, 176),
            (32, LC_SEGMENT_64), (36, 152), (64, 8), (72, 208), (80, 8), (96, 1),
            (144, 8), (152, 208), (156, 3), (160, 216), (164, 1),
            (184, LC_SYMTAB), (188, 24), (192, 224), (196, 1), (200, 240), (204, 4),
            (220, 0x0e00_0000), (224, 1), (228, 0x010f), (240, 0x7800),
        ] {
            put(&mut bytes, at, value);
        }
        bytes
    }

    fn rejects(at: usize, value: u32) {
        let mut bytes = fixture();
        put(&mut bytes, at, value);
        assert!(!accepts(Platform::MacosArm64, &bytes), "field {at}, value {value}");
    }

    #[test]
    fn header_and_command_extents() {
        let bytes = fixture();
        assert!(accepts(Platform::MacosArm64, &bytes));
        for len in 0..bytes.len() {
            let Some(prefix) = bytes.get(..len) else { panic!("missing fixture prefix of length {len}") };
            assert!(!accepts(Platform::MacosArm64, prefix));
        }
        for (at, value) in [
            (0, 0), (4, 0), (12, 0), (16, 1), (16, 3), (16, u32::MAX),
            (20, 152), (20, 175), (20, u32::MAX), (36, 0), (36, 4), (36, 180),
            (96, u32::MAX), (188, 8), (188, 32), (184, LC_DYSYMTAB),
            (184, LC_BUILD_VERSION), (184, LC_VERSION_MIN_MACOSX),
        ] {
            rejects(at, value);
        }
    }

    #[test]
    fn section_symbol_and_relocation_bounds() {
        for (at, value) in [
            (140, u32::MAX), (148, u32::MAX), (152, 207), (156, 64), (156, u32::MAX),
            (160, 208), (160, 224), (164, u32::MAX), (192, 184), (196, u32::MAX),
            (200, 224), (204, u32::MAX), (220, 0x0e00_0001), (220, 0x0600_0000),
            (220, 0x0600_0002), (224, 4), (228, 0x000f), (228, 0x020f), (228, 0x0101),
            (240, 0x7800_7800),
        ] {
            rejects(at, value);
        }
        let mut bytes = fixture();
        put(&mut bytes, 168, S_ATTR_DEBUG);
        assert!(accepts(Platform::MacosArm64, &bytes));
        put(&mut bytes, 216, 1);
        assert!(!accepts(Platform::MacosArm64, &bytes));
        put(&mut bytes, 216, 0);
        put(&mut bytes, 220, 0x0600_0000);
        assert!(accepts(Platform::MacosArm64, &bytes));
        put(&mut bytes, 220, 0x0600_0002);
        assert!(!accepts(Platform::MacosArm64, &bytes));
        put(&mut bytes, 220, 0x0e00_0001);
        assert!(!accepts(Platform::MacosArm64, &bytes));
    }

    #[test]
    fn auxiliary_command_ranges() {
        let mut bytes = [0; 136];
        for (at, value) in [
            (0, MH_MAGIC_64), (4, CPU_TYPE_ARM64), (12, MH_OBJECT), (16, 2), (20, 104),
            (32, LC_DYSYMTAB), (36, 80), (112, LC_SYMTAB), (116, 24),
        ] {
            put(&mut bytes, at, value);
        }
        assert!(accepts(Platform::MacosArm64, &bytes));
        for (at, value) in [(44, 1), (92, 1), (100, u32::MAX)] {
            let mut invalid = bytes;
            put(&mut invalid, at, value);
            assert!(!accepts(Platform::MacosArm64, &invalid));
        }
    }
}
