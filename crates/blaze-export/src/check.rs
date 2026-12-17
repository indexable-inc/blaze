//! Readers that check a written file against the formats' own structures, independent of the
//! writers: every offset and size in bounds, every load page-aligned, every chained fixup and
//! relocation inside a writable region and naming something that exists, and on Mach-O every
//! code-signature page hash equal to the SHA-256 of the page as it is in the file. The tests run
//! them on every file written; nothing else trusts them.

use core::fmt;

use crate::bytes::{rd_be32, rd_be64, rd_u16, rd_u32, rd_u64};
use crate::input::ElfLinkMode;
use crate::sign;

/// What a checker found wrong, naming the structure and where.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheckError {
    /// Conversion between a file offset or size and a host index failed.
    Offset { what: &'static str, at: u64, cause: core::num::TryFromIntError },
    /// `what` at file offset `at` runs past the file (or past the structure holding it).
    Bounds { what: &'static str, at: u64 },
    /// `what` at `at` is not aligned as its format demands.
    Align { what: &'static str, at: u64 },
    /// `what` holds `value`, which its format (or the writer's promise) does not allow.
    Field { what: &'static str, value: u64 },
    /// The code directory's hash of page `page` is not the SHA-256 of that page.
    PageHash { page: u32 },
    /// A structure the file needs is not there.
    Missing { what: &'static str },
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CheckError::Offset { what, at, cause } => write!(f, "check: {what} at {at:#x}: {cause}"),
            CheckError::Bounds { what, at } => write!(f, "check: {what} at {at:#x} runs past what holds it"),
            CheckError::Align { what, at } => write!(f, "check: {what} at {at:#x} is not aligned"),
            CheckError::Field { what, value } => write!(f, "check: {what} is {value:#x}, which the format does not allow"),
            CheckError::PageHash { page } => write!(f, "check: the code directory's hash of page {page} is not the page's SHA-256"),
            CheckError::Missing { what } => write!(f, "check: the file has no {what}"),
        }
    }
}

impl core::error::Error for CheckError {}

fn file_index(what: &'static str, at: u64) -> Result<usize, CheckError> {
    usize::try_from(at).map_err(|cause| CheckError::Offset { what, at, cause })
}

fn file_size(what: &'static str, size: usize) -> Result<u64, CheckError> {
    u64::try_from(size).map_err(|cause| CheckError::Offset { what, at: 0, cause })
}

fn within(file: &[u8], at: u64, len: u64, what: &'static str) -> Result<(), CheckError> {
    file_bytes(file, at, len, what).map(|_| ())
}

fn r16(file: &[u8], at: u64, what: &'static str) -> Result<u16, CheckError> {
    rd_u16(file, file_index(what, at)?).ok_or(CheckError::Bounds { what, at })
}

fn r32(file: &[u8], at: u64, what: &'static str) -> Result<u32, CheckError> {
    rd_u32(file, file_index(what, at)?).ok_or(CheckError::Bounds { what, at })
}

fn r64(file: &[u8], at: u64, what: &'static str) -> Result<u64, CheckError> {
    rd_u64(file, file_index(what, at)?).ok_or(CheckError::Bounds { what, at })
}

fn field(ok: bool, what: &'static str, value: u64) -> Result<(), CheckError> {
    match ok {
        true => Ok(()),
        false => Err(CheckError::Field { what, value }),
    }
}

fn file_bytes<'a>(file: &'a [u8], at: u64, len: u64, what: &'static str) -> Result<&'a [u8], CheckError> {
    let end = at.checked_add(len).ok_or(CheckError::Bounds { what, at })?;
    file.get(file_index(what, at)?..file_index(what, end)?)
        .ok_or(CheckError::Bounds { what, at })
}

/// Extracts the non-allocated DWARF line section from an emitted little-endian ELF64 file.
pub fn elf_debug_line(file: &[u8]) -> Result<Option<&[u8]>, CheckError> {
    within(file, 0, crate::elf::EHDR, "Elf64_Ehdr")?;
    field(file.starts_with(b"\x7fELF\x02\x01\x01"), "e_ident", 0)?;
    let version = r32(file, 20, "Elf64_Ehdr")?;
    field(version == 1, "e_version", u64::from(version))?;
    let ehsize = u64::from(r16(file, 52, "Elf64_Ehdr")?);
    field(ehsize == crate::elf::EHDR, "e_ehsize", ehsize)?;
    let shoff = r64(file, 40, "Elf64_Ehdr")?;
    let shnum = u64::from(r16(file, 60, "Elf64_Ehdr")?);
    let shstrndx = u64::from(r16(file, 62, "Elf64_Ehdr")?);
    if shoff == 0 && shnum == 0 && shstrndx == 0 {
        return Ok(None);
    }
    let shentsize = u64::from(r16(file, 58, "Elf64_Ehdr")?);
    field(shentsize == 64, "e_shentsize", shentsize)?;
    field(shoff >= ehsize && shoff % 8 == 0, "e_shoff", shoff)?;
    field(shnum < 0xff00, "e_shnum", shnum)?;
    field(shstrndx > 0 && shstrndx < shnum, "e_shstrndx", shstrndx)?;
    let headers = file_bytes(file, shoff, shentsize * shnum, "the section headers")?;
    let names_at = shentsize * shstrndx;
    let names_type = r32(headers, names_at + 4, "Elf64_Shdr")?;
    field(names_type == 3, ".shstrtab's section type", u64::from(names_type))?;
    let names_off = r64(headers, names_at + 24, "Elf64_Shdr")?;
    let names_size = r64(headers, names_at + 32, "Elf64_Shdr")?;
    field(names_off >= 64 && names_off.checked_add(names_size).map_or(false, |end| end <= shoff), ".shstrtab's file placement", names_off)?;
    let names = file_bytes(file, names_off, names_size, ".shstrtab")?;
    field(names.first() == Some(&0) && names.last() == Some(&0), ".shstrtab's NUL boundaries", names_size)?;
    let mut line = None;
    for header in headers.chunks_exact(64).skip(1) {
        let name_offset = r32(header, 0, "Elf64_Shdr")?;
        let name = names
            .get(file_index(".shstrtab name", u64::from(name_offset))?..)
            .filter(|tail| !tail.is_empty())
            .ok_or(CheckError::Bounds { what: "a section name in .shstrtab", at: u64::from(name_offset) })?;
        let flags = r64(header, 8, "Elf64_Shdr")?;
        // A caller can use this name for an allocated custom section.
        if !name.starts_with(b".debug_line\0") || flags & 2 != 0 {
            continue;
        }
        let kind = r32(header, 4, "Elf64_Shdr")?;
        let address = r64(header, 16, "Elf64_Shdr")?;
        let offset = r64(header, 24, "Elf64_Shdr")?;
        let size = r64(header, 32, "Elf64_Shdr")?;
        let align = r64(header, 48, "Elf64_Shdr")?;
        field(line.is_none(), "duplicate .debug_line", offset)?;
        field(kind == 1, ".debug_line's section type", u64::from(kind))?;
        field(flags == 0, ".debug_line's section flags", flags)?;
        field(address == 0, ".debug_line's virtual address", address)?;
        field(align == 1, ".debug_line's section alignment", align)?;
        field(size > 0 && offset >= 64 && offset.checked_add(size).map_or(false, |end| end <= names_off), ".debug_line's file placement", offset)?;
        line = Some(file_bytes(file, offset, size, ".debug_line")?);
    }
    Ok(line)
}

const MACHO_PAGE: u64 = 0x4000;
const DWARF_SEGMENT: &[u8; 16] = b"__DWARF\0\0\0\0\0\0\0\0\0";
const DEBUG_LINE_SECTION: &[u8; 16] = b"__debug_line\0\0\0\0";

fn macho_segment_sections(command: &[u8], at: u64) -> Result<&[u8], CheckError> {
    let count = u64::from(r32(command, 64, "segment_command_64.nsects")?);
    let size = file_size("segment command", command.len())?;
    if size != 72 + 80 * count {
        return Err(CheckError::Bounds { what: "the segment command's sections", at });
    }
    command.get(72..).ok_or(CheckError::Bounds { what: "the segment command", at })
}

fn macho_dwarf_line<'a>(file: &'a [u8], command: &[u8], at: u64) -> Result<Option<&'a [u8]>, CheckError> {
    if command.get(8..24) != Some(DWARF_SEGMENT.as_slice()) {
        return Ok(None);
    }
    let sections = macho_segment_sections(command, at)?;
    field(sections.len() == 80, "__DWARF's section count", file_size("__DWARF section count", sections.len() / 80)?)?;
    field(sections.starts_with(DEBUG_LINE_SECTION), "__DWARF's section name", at)?;
    let vm = r64(command, 24, "segment_command_64")?;
    let vm_size = r64(command, 32, "segment_command_64")?;
    let fileoff = r64(command, 40, "segment_command_64")?;
    let filesize = r64(command, 48, "segment_command_64")?;
    if vm % MACHO_PAGE != 0 || vm_size % MACHO_PAGE != 0 || fileoff % MACHO_PAGE != 0 {
        return Err(CheckError::Align { what: "__DWARF's address, size or file offset", at });
    }
    let protections = r64(command, 56, "segment_command_64")?;
    field(protections == 0, "__DWARF's maximum and initial protections", protections)?;
    field(filesize != 0 && filesize == vm_size, "__DWARF's file size against its mapped size", filesize)?;
    let vm_end = vm.checked_add(vm_size).ok_or(CheckError::Bounds { what: "__DWARF's virtual addresses", at: vm })?;
    let segment = file_bytes(file, fileoff, filesize, "__DWARF")?;
    let address = r64(sections, 32, "section_64")?;
    let size = r64(sections, 40, "section_64")?;
    let offset = u64::from(r32(sections, 48, "section_64")?);
    let align = r32(sections, 52, "section_64")?;
    let flags = r32(sections, 64, "section_64")?;
    field(sections.get(16..32) == Some(DWARF_SEGMENT.as_slice()), "__debug_line's segment name", offset)?;
    field(align == 0, "__debug_line's section alignment exponent", u64::from(align))?;
    field(flags == 0x0200_0000, "__debug_line's section flags", u64::from(flags))?;
    field(offset == fileoff && address == vm, "__debug_line's start in __DWARF", offset)?;
    field(size != 0 && address.checked_add(size).map_or(false, |end| end <= vm_end), "__debug_line's virtual address range", address)?;
    Ok(Some(file_bytes(segment, 0, size, "__debug_line in __DWARF")?))
}

/// Extracts the DWARF line section from an emitted little-endian Mach-O 64-bit file.
pub fn macho_debug_line(file: &[u8]) -> Result<Option<&[u8]>, CheckError> {
    field(r32(file, 0, "mach_header_64.magic")? == 0xFEED_FACF, "mach_header_64.magic", 0)?;
    let ncmds = r32(file, 16, "ncmds")?;
    let sizeofcmds = u64::from(r32(file, 20, "sizeofcmds")?);
    let mut commands = file_bytes(file, 32, sizeofcmds, "the load commands")?;
    let mut line = None;
    for _ in 0..ncmds {
        let remaining = file_size("load commands", commands.len())?;
        let at = 32 + sizeofcmds - remaining;
        let kind = r32(commands, 0, "load_command.cmd")?;
        let size = u64::from(r32(commands, 4, "load_command.cmdsize")?);
        if size < 8 || size % 8 != 0 || size > remaining {
            return Err(CheckError::Bounds { what: "a load command", at });
        }
        let command = file_bytes(commands, 0, size, "a load command")?;
        if kind == 0x19 {
            if let Some(section) = macho_dwarf_line(file, command, at)? {
                field(line.is_none(), "duplicate __DWARF,__debug_line", at)?;
                line = Some(section);
            }
        }
        commands = commands.get(command.len()..).ok_or(CheckError::Bounds { what: "the load commands", at })?;
    }
    field(commands.is_empty(), "load command bytes after ncmds", file_size("load commands", commands.len())?)?;
    Ok(line)
}

/// A Mach-O segment as read.
#[derive(Clone, Copy, Default)]
struct MSeg {
    name: [u8; 16],
    vm: u64,
    vm_size: u64,
    file: u64,
    file_size: u64,
    prot: u32,
}

const MAX_SEGS: usize = 8;

/// What a checked Mach-O file says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MachoFacts {
    /// The entry, as an offset from `__TEXT`.
    pub entry: u64,
    pub rebases: u32,
    pub binds: u32,
    /// The pages the code directory hashes.
    pub pages: u32,
    pub uuid: [u8; 16],
    /// `__text`'s file offset and size.
    pub text: (u64, u64),
    /// `__DATA_CONST,__mod_init_func`'s file offset and size when present.
    pub mod_init: Option<(u64, u64)>,
}

/// Checks a Mach-O arm64 executable.
pub fn macho(file: &[u8]) -> Result<MachoFacts, CheckError> {
    const PAGE: u64 = MACHO_PAGE;
    field(r32(file, 0, "mach_header_64.magic")? == 0xFEED_FACF, "mach_header_64.magic", 0)?;
    let cpu = r32(file, 4, "cputype")?;
    field(cpu == 0x0100_000C, "mach_header_64.cputype", u64::from(cpu))?;
    let file_type = r32(file, 12, "filetype")?;
    field(file_type == 2, "mach_header_64.filetype", u64::from(file_type))?;
    let ncmds = r32(file, 16, "ncmds")?;
    let sizeofcmds = u64::from(r32(file, 20, "sizeofcmds")?);
    within(file, 32, sizeofcmds, "the load commands")?;
    let mut segs = [MSeg::default(); MAX_SEGS];
    let mut nsegs = 0usize;
    let mut segment_file_end = 0u64;
    let mut segment_vm_end = 0u64;
    let mut debug_line = None;
    let mut text_section = None;
    let mut mod_init = None;
    let mut entry = None;
    let mut signature = None;
    let mut fixups = None;
    let mut uuid = None;
    let mut symtab = None;
    let mut starts = None;
    let mut dylinker = false;
    let mut dylibs = 0u32;
    let mut tables_start = u64::MAX;
    let mut tables_end = 0u64;
    let mut at = 32u64;
    for _ in 0..ncmds {
        let cmd = r32(file, at, "load_command.cmd")?;
        let size = u64::from(r32(file, at + 4, "load_command.cmdsize")?);
        if size < 8 || size % 8 != 0 || at + size > 32 + sizeofcmds {
            return Err(CheckError::Bounds { what: "a load command", at });
        }
        let command = file_bytes(file, at, size, "a load command")?;
        let span = crate::commands::table_span(command)
            .ok_or(CheckError::Bounds { what: "a link-edit table command", at })?;
        tables_start = tables_start.min(span.start);
        tables_end = tables_end.max(span.end);
        match cmd {
            0x8000_0028 | 0x1B | 0x2 if size != 24 => {
                return Err(CheckError::Field { what: "LC_MAIN, LC_UUID or LC_SYMTAB.cmdsize", value: size });
            }
            0x8000_0034 | 0x26 if size != 16 => {
                return Err(CheckError::Field { what: "linkedit_data_command.cmdsize", value: size });
            }
            0x19 => {
                if nsegs == MAX_SEGS {
                    return Err(CheckError::Field { what: "the number of segments", value: file_size("segment count", nsegs + 1)? });
                }
                let sections = macho_segment_sections(command, at)?;
                if let Some(line) = macho_dwarf_line(file, command, at)? {
                    field(debug_line.is_none(), "duplicate __DWARF,__debug_line", at)?;
                    debug_line = Some(line);
                }
                let mut name = [0; 16];
                name.copy_from_slice(file_bytes(command, 8, 16, "segment name")?);
                let seg = MSeg {
                    name,
                    vm: r64(file, at + 24, "vmaddr")?,
                    vm_size: r64(file, at + 32, "vmsize")?,
                    file: r64(file, at + 40, "fileoff")?,
                    file_size: r64(file, at + 48, "filesize")?,
                    prot: r32(file, at + 60, "initprot")?,
                };
                if seg.vm == 0 && seg.vm_size == 0x1_0000_0000 {
                    field(seg.file_size == 0, "__PAGEZERO's file size", seg.file_size)?;
                } else {
                    if seg.vm % PAGE != 0 || seg.vm_size % PAGE != 0 {
                        return Err(CheckError::Align { what: "a segment's address or size", at });
                    }
                    if seg.file_size > 0 && seg.file % PAGE != 0 {
                        return Err(CheckError::Align { what: "a segment's file offset", at });
                    }
                    field(seg.file_size <= seg.vm_size, "a segment's file size past its size", seg.file_size)?;
                    within(file, seg.file, seg.file_size, "a segment's file bytes")?;
                }
                if seg.file_size > 0 {
                    field(seg.file >= segment_file_end, "a segment's file offset (overlap or out of order)", seg.file)?;
                    segment_file_end = seg.file.checked_add(seg.file_size).ok_or(CheckError::Bounds { what: "a segment's file bytes", at: seg.file })?;
                }
                field(seg.vm >= segment_vm_end, "a segment's address (overlap or out of order)", seg.vm)?;
                segment_vm_end = seg.vm.checked_add(seg.vm_size).ok_or(CheckError::Bounds { what: "a segment's virtual addresses", at: seg.vm })?;
                let mut section_end = seg.vm;
                for (k, section) in (0u64..).zip(sections.chunks_exact(80)) {
                    let s = at + 72 + 80 * k;
                    let addr = r64(section, 32, "section_64")?;
                    let len = r64(section, 40, "section_64")?;
                    let offset = u64::from(r32(section, 48, "section_64")?);
                    let flags = r32(section, 64, "section_64")?;
                    let shift = r32(section, 52, "section_64")?;
                    let align = 1u64.checked_shl(shift).ok_or(CheckError::Align { what: "a section's alignment exponent", at: s })?;
                    if addr % align != 0 {
                        return Err(CheckError::Align { what: "a section's address", at: s });
                    }
                    if addr < section_end || !addr.checked_add(len).map_or(false, |end| end <= segment_vm_end) {
                        return Err(CheckError::Bounds { what: "a section in its segment", at: s });
                    }
                    section_end = addr + len;
                    // Both ordinary and thread-local zero-fill sections occupy only VM space.
                    if matches!(flags & 0xff, 0x1 | 0x12) {
                        field(offset == 0, "a zero-fill section's file offset", offset)?;
                    } else {
                        let placed = offset >= 32 + sizeofcmds && offset >= seg.file && offset - seg.file == addr - seg.vm;
                        field(placed, "a section's file offset against its address", offset)?;
                        field((offset - seg.file).checked_add(len).map_or(false, |end| end <= seg.file_size), "a section's file range in its segment", offset)?;
                    }
                    if seg.name.starts_with(b"__TEXT\0") && section.starts_with(b"__text\0") {
                        field(text_section.is_none(), "duplicate __text", offset)?;
                        offset.checked_add(len).ok_or(CheckError::Bounds { what: "__text", at: offset })?;
                        text_section = Some((offset, len));
                    }
                    if flags & 0xFF == 0x9 {
                        field(len % 8 == 0, "__mod_init_func's size", len)?;
                        if seg.name.starts_with(b"__DATA_CONST\0") && section.starts_with(b"__mod_init_func\0") {
                            mod_init = Some((offset, len));
                        }
                    }
                }
                *segs.get_mut(nsegs).ok_or(CheckError::Bounds { what: "the segment table", at })? = seg;
                nsegs += 1;
            }
            0x8000_0028 if entry.is_some() => return Err(CheckError::Field { what: "duplicate LC_MAIN", value: at }),
            0x8000_0034 if fixups.is_some() => return Err(CheckError::Field { what: "duplicate LC_DYLD_CHAINED_FIXUPS", value: at }),
            0x26 if starts.is_some() => return Err(CheckError::Field { what: "duplicate LC_FUNCTION_STARTS", value: at }),
            0x8000_0028 => entry = Some(r64(file, at + 8, "entry_point_command.entryoff")?),
            0x1D => {
                field(size == 16, "LC_CODE_SIGNATURE.cmdsize", size)?;
                field(signature.is_none(), "duplicate LC_CODE_SIGNATURE", at)?;
                signature = Some((u64::from(r32(file, at + 8, "dataoff")?), u64::from(r32(file, at + 12, "datasize")?)));
            }
            0x8000_0034 => fixups = Some((u64::from(r32(file, at + 8, "dataoff")?), u64::from(r32(file, at + 12, "datasize")?))),
            0x26 => starts = Some((u64::from(r32(file, at + 8, "dataoff")?), u64::from(r32(file, at + 12, "datasize")?))),
            0x1B => {
                field(uuid.is_none(), "duplicate LC_UUID", at)?;
                let mut id = [0; 16];
                id.copy_from_slice(file_bytes(file, at + 8, 16, "uuid")?);
                uuid = Some(id);
            }
            0x2 => {
                field(symtab.is_none(), "duplicate LC_SYMTAB", at)?;
                let symoff = u64::from(r32(file, at + 8, "symoff")?);
                let nsyms = u64::from(r32(file, at + 12, "nsyms")?);
                let stroff = u64::from(r32(file, at + 16, "stroff")?);
                let strsize = u64::from(r32(file, at + 20, "strsize")?);
                symtab = Some((symoff, nsyms * 16, stroff, strsize));
            }
            0xE => dylinker = true,
            0xC => dylibs += 1,
            _ => {}
        }
        at += size;
    }
    field(at == 32 + sizeofcmds, "the end of the load commands", at)?;
    let segs = segs.get(..nsegs).ok_or(CheckError::Bounds { what: "the segment table", at })?;
    let Some(text) = segs.iter().find(|s| s.name.starts_with(b"__TEXT\0")) else {
        return Err(CheckError::Missing { what: "__TEXT" });
    };
    let Some(link) = segs.last().filter(|s| s.name.starts_with(b"__LINKEDIT\0")) else {
        return Err(CheckError::Missing { what: "__LINKEDIT" });
    };
    field(segment_file_end == file_size("Mach-O file", file.len())?, "__LINKEDIT's file end", segment_file_end)?;
    field(text.file == 0, "__TEXT's file offset", text.file)?;
    field(text.file_size >= at, "load commands outside __TEXT", at)?;
    field(text.prot == 5, "__TEXT's protection", u64::from(text.prot))?;
    let Some((sig, sig_len)) = signature else { return Err(CheckError::Missing { what: "LC_CODE_SIGNATURE" }) };
    if sig % file_size("signature alignment", sign::ALIGNMENT)? != 0 {
        return Err(CheckError::Align { what: "the code signature", at: sig });
    }
    field(sig >= link.file && sig + sig_len == link.file + link.file_size, "the code signature's end", sig + sig_len)?;
    field(tables_start >= link.file && tables_end <= sig, "signed link-edit tables", tables_end)?;
    let in_link = |(off, len): (u64, u64), what: &'static str| -> Result<(), CheckError> {
        match off >= link.file && off + len <= sig {
            true => Ok(()),
            false => Err(CheckError::Bounds { what, at: off }),
        }
    };
    let Some(text_section) = text_section else { return Err(CheckError::Missing { what: "__text" }) };
    let Some(entry) = entry else { return Err(CheckError::Missing { what: "LC_MAIN" }) };
    field(entry % 4 == 0 && entry >= text_section.0
        && entry.checked_add(4).map_or(false, |end| end <= text_section.0 + text_section.1),
        "LC_MAIN's entryoff outside __text or misaligned", entry)?;
    let Some(uuid) = uuid else { return Err(CheckError::Missing { what: "LC_UUID" }) };
    field(uuid != [0; 16], "LC_UUID", 0)?;
    field(dylinker, "LC_LOAD_DYLINKER present", 0)?;
    field(dylibs > 0, "LC_LOAD_DYLIB present", 0)?;
    if let Some((symoff, symlen, stroff, strsize)) = symtab {
        in_link((symoff, symlen), "the symbol table")?;
        in_link((stroff, strsize), "the string table")?;
    }
    if let Some(starts) = starts {
        in_link(starts, "the function starts")?;
    }

    // The chained fixups: every chain walked, every slot inside a writable segment.
    let Some((fx, fx_len)) = fixups else { return Err(CheckError::Missing { what: "LC_DYLD_CHAINED_FIXUPS" }) };
    in_link((fx, fx_len), "the chained fixups")?;
    let blob = file_bytes(file, fx, fx_len, "the chained fixups")?;
    field(r32(blob, 0, "fixups_version")? == 0, "fixups_version", fx)?;
    field(r32(blob, 24, "symbols_format")? == 0, "symbols_format", fx + 24)?;
    let starts_off = u64::from(r32(blob, 4, "starts_offset")?);
    let imports_off = u64::from(r32(blob, 8, "imports_offset")?);
    let symbols_off = u64::from(r32(blob, 12, "symbols_offset")?);
    let imports_count = r32(blob, 16, "imports_count")?;
    let imports_format = r32(blob, 20, "imports_format")?;
    let import_size = match imports_format {
        1 => 4,
        3 => 16,
        _ => return Err(CheckError::Field { what: "imports_format", value: u64::from(imports_format) }),
    };
    let imports_end = imports_off + u64::from(imports_count) * import_size;
    field(imports_end <= symbols_off, "the chained imports' end", imports_end)?;
    within(blob, symbols_off, 0, "the chained import names")?;
    // Every name before the final NUL is terminated, including shared suffixes.
    let last_nul = blob.iter().rposition(|&b| b == 0);
    for k in 0..u64::from(imports_count) {
        let at = imports_off + import_size * k;
        let (ordinal, name_offset) = if imports_format == 1 {
            let import = u64::from(r32(blob, at, "dyld_chained_import")?);
            (import & 0xff, import >> 9)
        } else {
            let import = r64(blob, at, "dyld_chained_import_addend64")?;
            field(import & 0xfffe_0000 == 0, "dyld_chained_import_addend64.reserved", import)?;
            (import & 0xffff, import >> 32)
        };
        let expected = if dylibs > 1 { 0xfffe } else { 1 };
        field(ordinal == expected, "dyld_chained_import.lib_ordinal", ordinal)?;
        let name = symbols_off + name_offset;
        let index = file_index("an import's name", name)?;
        if !last_nul.map_or(false, |end| index <= end) {
            return Err(CheckError::Bounds { what: "an import's name", at: name });
        }
        field(blob.get(index).map_or(false, |&byte| byte != 0), "an import's name length", 0)?;
    }
    let seg_count = u64::from(r32(blob, starts_off, "seg_count")?);
    field(seg_count == file_size("segment count", segs.len())?, "dyld_chained_starts_in_image.seg_count", seg_count)?;
    let mut starts_end = starts_off + 4 + 4 * seg_count;
    field(starts_off >= 28 && starts_end <= imports_off, "chained starts table", starts_off)?;
    let image_end = link.vm + link.vm_size - text.vm;
    let (mut rebases, mut binds) = (0u32, 0u32);
    for (s, seg) in (0u64..).zip(segs.iter()) {
        let info = u64::from(r32(blob, starts_off + 4 + 4 * s, "seg_info_offset")?);
        if info == 0 {
            continue;
        }
        let at = starts_off + info;
        if at % 8 != 0 {
            return Err(CheckError::Align { what: "dyld_chained_starts_in_segment", at });
        }
        let size = u64::from(r32(blob, at, "dyld_chained_starts_in_segment.size")?);
        field(at >= starts_end && at + size <= imports_off, "chained segment range", at)?;
        starts_end = at + size;
        let page_size = u64::from(r16(blob, at + 4, "page_size")?);
        let pointer_format = u64::from(r16(blob, at + 6, "pointer_format")?);
        field(page_size == PAGE, "page_size", page_size)?;
        field(pointer_format == 6, "pointer_format", pointer_format)?;
        let segment_offset = r64(blob, at + 8, "segment_offset")?;
        field(seg.vm.checked_sub(text.vm) == Some(segment_offset), "segment_offset", segment_offset)?;
        field(seg.prot & 2 != 0, "the protection of a segment with fixups", u64::from(seg.prot))?;
        let pages = u64::from(r16(blob, at + 20, "page_count")?);
        field(size == 22 + 2 * pages, "chained segment page table size", size)?;
        field(pages * PAGE <= seg.vm_size, "page_count", pages)?;
        for p in 0..pages {
            let start = r16(blob, at + 22 + 2 * p, "page_start")?;
            if start == 0xFFFF {
                continue;
            }
            let mut in_page = u64::from(start);
            loop {
                let relative = p * PAGE + in_page;
                if in_page % 4 != 0 || in_page + 8 > PAGE || relative + 8 > seg.file_size {
                    return Err(CheckError::Bounds { what: "a chained fixup's slot", at: relative });
                }
                let off = seg.file + relative;
                let value = r64(file, off, "a chained fixup")?;
                if value >> 63 == 1 {
                    field((value & 0xFF_FFFF) < u64::from(imports_count), "a bind's ordinal", value & 0xFF_FFFF)?;
                    binds += 1;
                } else {
                    let target = value & 0xF_FFFF_FFFF;
                    field(target < image_end, "a rebase's target", target)?;
                    rebases += 1;
                }
                let next = (value >> 51) & 0xFFF;
                if next == 0 {
                    break;
                }
                field(next >= 2, "overlapping fixups", next)?;
                in_page += 4 * next;
            }
        }
    }

    // The signature: last in the file, every page's hash the page's SHA-256.
    let blob = file_bytes(file, sig, sig_len, "the code signature")?;
    let blob_header = file_size("CS_SuperBlob", sign::BLOB_HEADER)?;
    let dir_header = file_size("CS_CodeDirectory", sign::DIRECTORY_HEADER)?;
    let hash_page = file_size("signature page", sign::PAGE)?;
    within(blob, 0, blob_header, "CS_SuperBlob")?;
    let be32 = |bytes: &[u8], at: u64| -> Result<u32, CheckError> {
        let what = "a code signature field";
        rd_be32(bytes, file_index(what, at)?).ok_or(CheckError::Bounds { what, at })
    };
    let magic = be32(blob, 0)?;
    field(magic == sign::SUPER_BLOB, "CS_SuperBlob.magic", u64::from(magic))?;
    let signature_bytes = blob;
    let blob = file_bytes(blob, 0, u64::from(be32(blob, 4)?), "CS_SuperBlob.length")?;
    within(blob, 0, blob_header, "CS_SuperBlob index")?;
    let count = u64::from(be32(blob, 8)?);
    let slot = be32(blob, 12)?;
    field(count >= 1 && slot == 0, "the code directory's slot", u64::from(slot))?;
    let cd = u64::from(be32(blob, 16)?);
    field(cd >= 12 + count * 8, "CS_CodeDirectory offset", cd)?;
    let header = file_bytes(blob, cd, dir_header, "CS_CodeDirectory")?;
    let d = file_bytes(blob, cd, u64::from(be32(header, 4)?), "CS_CodeDirectory.length")?;
    within(d, 0, dir_header, "CS_CodeDirectory header")?;
    let directory_magic = be32(d, 0)?;
    field(directory_magic == sign::CODE_DIRECTORY, "CS_CodeDirectory.magic", u64::from(directory_magic))?;
    let version = be32(d, 8)?;
    field(version == sign::VERSION, "CS_CodeDirectory.version", u64::from(version))?;
    let hash_offset = u64::from(be32(d, 16)?);
    field(hash_offset >= dir_header, "CS_CodeDirectory.hashOffset", hash_offset)?;
    let slots = be32(d, 28)?;
    let limit = u64::from(be32(d, 32)?);
    field(limit == sig, "CS_CodeDirectory.codeLimit", limit)?;
    let &[hash_size, hash_type, _, page_shift] = file_bytes(d, 36, 4, "CS_CodeDirectory hash fields")? else {
        return Err(CheckError::Bounds { what: "CS_CodeDirectory hash fields", at: 36 });
    };
    field(usize::from(hash_size) == sign::HASH && hash_type == 2 && page_shift == 12,
        "the hash size, type or page", u64::from(page_shift))?;
    field(u64::from(slots) == limit / hash_page + u64::from(limit % hash_page != 0), "CS_CodeDirectory.nCodeSlots", u64::from(slots))?;
    let exec_limit = rd_be64(d, 72).ok_or(CheckError::Bounds { what: "CS_CodeDirectory.execSegLimit", at: 72 })?;
    field(exec_limit == text.file_size, "CS_CodeDirectory.execSegLimit", exec_limit)?;
    let hashes = file_bytes(d, hash_offset, u64::from(slots) * file_size("page hash", sign::HASH)?, "the code directory's hashes")?;
    let code = file_bytes(file, 0, limit, "the signed pages")?;
    // Require the same exact directory, identifier and outer padding as the patcher.
    let table = sign::hash_offset(signature_bytes, code.len(), text.file_size, true);
    field(table == Some(file_index("CS_CodeDirectory hashes", cd + hash_offset)?), "noncanonical ad-hoc signature", sig)?;
    for (page, (actual, expected)) in (0..slots).zip(code.chunks(sign::PAGE).zip(hashes.chunks_exact(sign::HASH))) {
        if blaze_sha256::digest(actual) != expected {
            return Err(CheckError::PageHash { page });
        }
    }
    Ok(MachoFacts { entry, rebases, binds, pages: slots, uuid, text: text_section, mod_init })
}

/// What a checked ELF file says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ElfFacts {
    /// ELF `e_machine` (`183` for `EM_AARCH64`, `62` for `EM_X86_64`).
    pub machine: u16,
    pub entry: u64,
    pub relative: u32,
    pub binds: u32,
    pub tls_relocs: u32,
    pub needed: u32,
    /// Whether `PT_INTERP` is present (`true` for `DynamicGlibc`, `false` for `StaticPie`).
    pub has_interp: bool,
    /// `DT_INIT_ARRAY`'s `(vaddr, size)` when present.
    pub init_array: Option<(u64, u64)>,
    /// `PT_TLS`'s `(p_filesz, p_memsz, p_align)` when present.
    pub tls: Option<(u64, u64, u64)>,
}

#[derive(Clone, Copy, Default)]
struct Load {
    offset: u64,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
    flags: u32,
}

const MAX_LOADS: usize = 8;

/// Checks an x86-64 (`EM_X86_64`) dynamic glibc ELF executable, refusing any other machine.
pub fn elf_x86_64(file: &[u8]) -> Result<ElfFacts, CheckError> {
    let facts = elf(file)?;
    field(facts.machine == crate::elf::EM_X86_64, "e_machine (EM_X86_64)", u64::from(facts.machine))?;
    Ok(facts)
}

/// Checks an AArch64 (`EM_AARCH64`) or x86-64 (`EM_X86_64`) static-PIE ELF executable (zero
/// `PT_INTERP`, zero `DT_NEEDED`, zero external dynamic symbols, `R_*_RELATIVE`-only `.rela.dyn`).
pub fn elf_static_pie(file: &[u8]) -> Result<ElfFacts, CheckError> {
    elf_with_mode(file, ElfLinkMode::StaticPie)
}

/// Checks an x86-64 (`EM_X86_64`) static-PIE ELF executable, refusing any other machine.
pub fn elf_x86_64_static_pie(file: &[u8]) -> Result<ElfFacts, CheckError> {
    let facts = elf_static_pie(file)?;
    field(facts.machine == crate::elf::EM_X86_64, "e_machine (EM_X86_64)", u64::from(facts.machine))?;
    Ok(facts)
}

/// Checks an AArch64 (`EM_AARCH64`) or x86-64 (`EM_X86_64`) dynamic glibc ELF executable (including
/// executables with merged native C images).
pub fn elf(file: &[u8]) -> Result<ElfFacts, CheckError> {
    elf_with_mode(file, ElfLinkMode::DynamicGlibc)
}

/// Checks an AArch64 (`EM_AARCH64`) or x86-64 (`EM_X86_64`) ELF executable against `mode`
/// ([`ElfLinkMode::DynamicGlibc`] or [`ElfLinkMode::StaticPie`]).
pub fn elf_with_mode(file: &[u8], mode: ElfLinkMode) -> Result<ElfFacts, CheckError> {
    const DT_SYMTAB: u64 = 6;
    const DT_RELAENT: u64 = 9;
    const DT_SYMENT: u64 = 11;
    const DT_GNU_HASH: u64 = 0x6FFF_FEF5;
    const DT_FLAGS_1: u64 = 0x6FFF_FFFB;
    const DF_1_PIE: u64 = 0x0800_0000;

    elf_debug_line(file)?;
    let elf_type = r16(file, 16, "Elf64_Ehdr")?;
    field(elf_type == 3, "e_type", u64::from(elf_type))?;
    let machine = r16(file, 18, "Elf64_Ehdr")?;
    field(
        machine == crate::elf::EM_AARCH64 || machine == crate::elf::EM_X86_64,
        "e_machine",
        u64::from(machine),
    )?;
    let is_x86_64 = machine == crate::elf::EM_X86_64;
    let is_static_pie = mode == ElfLinkMode::StaticPie;
    let entry = r64(file, 24, "Elf64_Ehdr")?;
    let phoff = r64(file, 32, "Elf64_Ehdr")?;
    field(phoff >= crate::elf::EHDR && phoff % 8 == 0, "e_phoff", phoff)?;
    let phentsize = u64::from(r16(file, 54, "Elf64_Ehdr")?);
    field(phentsize == crate::elf::PHDR, "e_phentsize", phentsize)?;
    let phnum = u64::from(r16(file, 56, "Elf64_Ehdr")?);
    within(file, phoff, phentsize * phnum, "the program headers")?;
    let mut loads = [Load::default(); MAX_LOADS];
    let mut nloads = 0usize;
    let (mut interp, mut dynamic, mut note, mut relro, mut eh_frame_hdr, mut stack, mut tls) =
        (None, None, None, None, None, false, None);
    for k in 0..phnum {
        let at = phoff + phentsize * k;
        let kind = r32(file, at, "Elf64_Phdr")?;
        let load = Load {
            flags: r32(file, at + 4, "Elf64_Phdr")?,
            offset: r64(file, at + 8, "Elf64_Phdr")?,
            vaddr: r64(file, at + 16, "Elf64_Phdr")?,
            filesz: r64(file, at + 32, "Elf64_Phdr")?,
            memsz: r64(file, at + 40, "Elf64_Phdr")?,
        };
        let align = r64(file, at + 48, "Elf64_Phdr")?;
        match kind {
            1 => {
                if nloads == MAX_LOADS {
                    return Err(CheckError::Field { what: "the number of loads", value: file_size("load count", nloads + 1)? });
                }
                // A load can start partway through a page. Its file and VM
                // displacements must agree, including for larger p_align.
                // Both architectures support 4 KiB pages. AArch64's writer
                // requests its stronger 64 KiB guarantee through p_align.
                let mapping_align = align.max(4096);
                if (align > 1 && !align.is_power_of_two())
                    || load.offset % mapping_align != load.vaddr % mapping_align
                {
                    return Err(CheckError::Align { what: "a load's page alignment", at });
                }
                field(load.memsz > 0, "a load's memory size", load.memsz)?;
                field(load.vaddr.checked_add(load.memsz).is_some(), "a load's address range", load.vaddr)?;
                field(load.filesz <= load.memsz, "a load's file size past its size", load.filesz)?;
                within(file, load.offset, load.filesz, "a load's bytes")?;
                let previous = loads.get(..nloads).ok_or(CheckError::Bounds { what: "the loads", at })?;
                if load.filesz != 0 && previous.iter().any(|other| {
                    other.filesz != 0 && load.offset < other.offset + other.filesz && other.offset < load.offset + load.filesz
                }) {
                    return Err(CheckError::Field { what: "overlapping load file ranges", value: load.offset });
                }
                if previous.last().map_or(false, |last| load.vaddr < last.vaddr + last.memsz) {
                    return Err(CheckError::Field { what: "a load's address (overlap or out of order)", value: load.vaddr });
                }
                *loads.get_mut(nloads).ok_or(CheckError::Bounds { what: "the loads", at })? = load;
                nloads += 1;
            }
            2 => field(dynamic.replace(load).is_none(), "duplicate PT_DYNAMIC", at)?,
            3 => field(interp.replace(load).is_none(), "duplicate PT_INTERP", at)?,
            4 => note = Some(load),
            7 => {
                field(tls.is_none(), "duplicate PT_TLS", 7)?;
                if !align.is_power_of_two() || load.offset % align != load.vaddr % align {
                    return Err(CheckError::Align { what: "PT_TLS's alignment", at });
                }
                field(load.filesz <= load.memsz, "PT_TLS's filesz past its memsz", load.filesz)?;
                field(load.memsz > 0, "PT_TLS's memsz", load.memsz)?;
                field(load.vaddr.checked_add(load.memsz).is_some(), "PT_TLS's address range", load.vaddr)?;
                if load.filesz > 0 {
                    within(file, load.offset, load.filesz, "PT_TLS's bytes")?;
                }
                tls = Some((load, align));
            }
            0x6474_E550 => eh_frame_hdr = Some(load),
            0x6474_E552 => field(relro.replace(load).is_none(), "duplicate PT_GNU_RELRO", at)?,
            0x6474_E551 => stack = true,
            _ => {}
        }
    }
    let loads = loads.get(..nloads).ok_or(CheckError::Bounds { what: "the loads", at: phoff })?;
    let file_of = |vaddr: u64, len: u64, writable: bool, what: &'static str| -> Result<u64, CheckError> {
        let end = vaddr.checked_add(len).ok_or(CheckError::Bounds { what, at: vaddr })?;
        for l in loads {
            if vaddr >= l.vaddr && end <= l.vaddr + l.filesz && (!writable || l.flags & 2 != 0) {
                return Ok(l.offset + (vaddr - l.vaddr));
            }
        }
        Err(CheckError::Bounds { what, at: vaddr })
    };
    let executable = (is_x86_64 || entry % 4 == 0) && loads.iter().any(|l| {
        l.flags & 1 != 0 && entry >= l.vaddr
            && entry.checked_add(if is_x86_64 { 1 } else { 4 }).map_or(false, |end| end <= l.vaddr + l.filesz)
    });
    field(executable, "e_entry outside an executable load", entry)?;
    field(stack, "PT_GNU_STACK present", 0)?;
    if let Some(n) = note.filter(|n| n.filesz > 0) {
        field(file_of(n.vaddr, n.filesz, false, "PT_NOTE")? == n.offset, "PT_NOTE's file offset", n.offset)?;
    }
    let has_interp = match mode {
        ElfLinkMode::DynamicGlibc => {
            let Some(interp) = interp else { return Err(CheckError::Missing { what: "PT_INTERP" }) };
            field(interp.filesz > 0, "PT_INTERP's size", 0)?;
            let path = file_of(interp.vaddr, interp.filesz, false, "PT_INTERP")?;
            field(path == interp.offset, "PT_INTERP's file offset", interp.offset)?;
            let interp_start = file_index("PT_INTERP", path)?;
            let interp_end = file_index("PT_INTERP", path + interp.filesz)?;
            let interp_bytes = file.get(interp_start..interp_end).ok_or(CheckError::Bounds { what: "PT_INTERP", at: path })?;
            field(interp_bytes.last().copied() == Some(0), "PT_INTERP's terminator", 0)?;
            let expected_interp = if is_x86_64 { crate::elf::INTERP_X86_64 } else { crate::elf::INTERP_AARCH64 };
            let interp_str = interp_bytes
                .get(..interp_bytes.len().saturating_sub(1))
                .ok_or(CheckError::Bounds { what: "PT_INTERP", at: path })?;
            field(interp_str == expected_interp.as_bytes(), "PT_INTERP's dynamic linker path", interp.filesz)?;
            true
        }
        ElfLinkMode::StaticPie => {
            field(interp.is_none(), "PT_INTERP forbidden in StaticPie", 3)?;
            false
        }
    };
    let Some(relro) = relro else { return Err(CheckError::Missing { what: "PT_GNU_RELRO" }) };
    // The loader rounds the protection end down. Cover whole pages of the
    // const load without extending protection into the next writable load.
    let page = if is_x86_64 { crate::elf::PAGE_X86_64 } else { crate::elf::PAGE };
    if relro.vaddr % page != 0 || relro.memsz % page != 0 {
        return Err(CheckError::Align { what: "PT_GNU_RELRO's page range", at: relro.vaddr });
    }
    field(relro.filesz > 0 && relro.filesz <= relro.memsz, "PT_GNU_RELRO's size", relro.memsz)?;
    field(loads.iter().find(|l| l.flags & 2 != 0).map_or(false, |l| {
        l.vaddr == relro.vaddr && l.offset == relro.offset
            && relro.filesz == l.filesz && relro.memsz == l.memsz
    }), "PT_GNU_RELRO must cover the entire const load", relro.vaddr)?;
    if let Some(eh) = eh_frame_hdr.filter(|eh| eh.filesz > 0) {
        field(file_of(eh.vaddr, eh.filesz, false, "PT_GNU_EH_FRAME")? == eh.offset, "PT_GNU_EH_FRAME's file offset", eh.offset)?;
    }
    let tls_facts = match tls {
        None => None,
        Some((load, align)) => {
            if load.filesz > 0 {
                let mapped = file_of(load.vaddr, load.filesz, false, "PT_TLS")?;
                field(mapped == load.offset, "PT_TLS's file offset against its load", load.offset)?;
            }
            Some((load.filesz, load.memsz, align))
        }
    };
    let Some(dynamic) = dynamic else { return Err(CheckError::Missing { what: "PT_DYNAMIC" }) };
    let dyn_at = file_of(dynamic.vaddr, dynamic.filesz, true, "PT_DYNAMIC")?;
    field(dyn_at == dynamic.offset && dynamic.filesz % 16 == 0, "PT_DYNAMIC's file layout", dyn_at)?;
    let (mut rela, mut relasz, mut relaent, mut relacount) = (None, None, None, None);
    let (mut strtab, mut strsz, mut symtab, mut syment, mut hash, mut gnu_hash) = (None, None, None, None, None, None);
    let (mut jmprel, mut pltrelsz, mut pltrel) = (None, None, None);
    let (mut init_array, mut init_arraysz) = (None, None);
    let mut flags_1 = None;
    let mut needed = 0u32;
    let mut k = 0u64;
    loop {
        if 16 * (k + 1) > dynamic.filesz {
            return Err(CheckError::Missing { what: "DT_NULL" });
        }
        let off = dyn_at + 16 * k;
        let tag = r64(file, off, "PT_DYNAMIC")?;
        let value = r64(file, off + 8, "PT_DYNAMIC")?;
        match tag {
            0 => break,
            1 => needed = needed.checked_add(1).ok_or(CheckError::Field { what: "DT_NEEDED count", value: k + 1 })?,
            2 => pltrelsz = Some(value),
            4 => hash = Some(value),
            5 => strtab = Some(value),
            DT_SYMTAB => symtab = Some(value),
            7 => rela = Some(value),
            8 => relasz = Some(value),
            DT_RELAENT => relaent = Some(value),
            10 => strsz = Some(value),
            DT_SYMENT => syment = Some(value),
            20 => pltrel = Some(value),
            23 => jmprel = Some(value),
            25 => init_array = Some(value),
            27 => init_arraysz = Some(value),
            DT_GNU_HASH => gnu_hash = Some(value),
            0x6FFF_FFF9 => relacount = Some(value),
            DT_FLAGS_1 => flags_1 = Some(value),
            _ => {}
        }
        k += 1;
    }
    let init_facts = match (init_array, init_arraysz) {
        (None, None) => None,
        (Some(vaddr), Some(size)) => {
            if vaddr % 8 != 0 {
                return Err(CheckError::Align { what: "DT_INIT_ARRAY", at: vaddr });
            }
            field(size > 0 && size % 8 == 0, "DT_INIT_ARRAYSZ", size)?;
            file_of(vaddr, size, true, "DT_INIT_ARRAY")?;
            Some((vaddr, size))
        }
        (Some(_), None) | (None, Some(_)) => return Err(CheckError::Missing { what: "matching DT_INIT_ARRAY / DT_INIT_ARRAYSZ" }),
    };

    let last = loads.last().ok_or(CheckError::Missing { what: "PT_LOAD" })?;
    let image_end = last.vaddr + last.memsz;
    let (want_rel, want_glob_dat, want_abs64, want_jump_slot, want_tprel, want_tlsdesc) = if is_x86_64 {
        (
            crate::elf::R_X86_64_RELATIVE,
            crate::elf::R_X86_64_GLOB_DAT,
            crate::elf::R_X86_64_64,
            crate::elf::R_X86_64_JUMP_SLOT,
            crate::elf::R_X86_64_TPOFF64,
            crate::elf::R_X86_64_TLSDESC,
        )
    } else {
        (
            crate::elf::R_AARCH64_RELATIVE,
            crate::elf::R_AARCH64_GLOB_DAT,
            crate::elf::R_AARCH64_ABS64,
            1026u64, // R_AARCH64_JUMP_SLOT
            1030u64, // R_AARCH64_TLS_TPREL64
            1031u64, // R_AARCH64_TLSDESC
        )
    };

    if is_static_pie {
        field(needed == 0, "DT_NEEDED forbidden in StaticPie", u64::from(needed))?;
        field(symtab.is_none(), "DT_SYMTAB forbidden in StaticPie", symtab.unwrap_or(0))?;
        field(syment.is_none(), "DT_SYMENT forbidden in StaticPie", syment.unwrap_or(0))?;
        field(strtab.is_none(), "DT_STRTAB forbidden in StaticPie", strtab.unwrap_or(0))?;
        field(strsz.is_none(), "DT_STRSZ forbidden in StaticPie", strsz.unwrap_or(0))?;
        field(hash.is_none(), "DT_HASH forbidden in StaticPie", hash.unwrap_or(0))?;
        field(gnu_hash.is_none(), "DT_GNU_HASH forbidden in StaticPie", gnu_hash.unwrap_or(0))?;
        field(jmprel.is_none(), "DT_JMPREL forbidden in StaticPie", jmprel.unwrap_or(0))?;
        field(pltrelsz.is_none(), "DT_PLTRELSZ forbidden in StaticPie", pltrelsz.unwrap_or(0))?;
        field(pltrel.is_none(), "DT_PLTREL forbidden in StaticPie", pltrel.unwrap_or(0))?;
        let f1 = flags_1.ok_or(CheckError::Missing { what: "DT_FLAGS_1 (DF_1_PIE)" })?;
        field(f1 & DF_1_PIE != 0, "DT_FLAGS_1 missing DF_1_PIE", f1)?;
        let mut relative = 0u32;
        match (rela, relasz) {
            (None, None) => {
                if let Some(count) = relacount {
                    field(count == 0, "DT_RELACOUNT", count)?;
                }
            }
            (Some(rela), Some(relasz)) => {
                field(relaent == Some(24), "DT_RELAENT", relaent.unwrap_or(0))?;
                field(relasz % 24 == 0, "DT_RELASZ", relasz)?;
                field(relasz / 24 <= u64::from(u32::MAX), "DT_RELA count", relasz / 24)?;
                let rela_at = file_of(rela, relasz, false, "DT_RELA")?;
                for r in 0..relasz / 24 {
                    let at = rela_at + 24 * r;
                    let offset = r64(file, at, "Elf64_Rela")?;
                    let info = r64(file, at + 8, "Elf64_Rela")?;
                    let addend = r64(file, at + 16, "Elf64_Rela")?;
                    let rtype = info & 0xFFFF_FFFF;
                    field(rtype == want_rel, "StaticPie non-RELATIVE relocation type", rtype)?;
                    file_of(offset, 8, true, "a relocation's word")?;
                    let target = addend & ((1u64 << 56) - 1);
                    field(info >> 32 == 0 && target < image_end, "a RELATIVE relocation", addend)?;
                    relative += 1;
                }
                if let Some(count) = relacount {
                    field(count == u64::from(relative), "DT_RELACOUNT", count)?;
                }
            }
            (Some(_), None) | (None, Some(_)) => return Err(CheckError::Missing { what: "matching DT_RELA / DT_RELASZ" }),
        }
        return Ok(ElfFacts {
            machine,
            entry,
            relative,
            binds: 0,
            tls_relocs: 0,
            needed: 0,
            has_interp,
            init_array: init_facts,
            tls: tls_facts,
        });
    }

    field(needed > 0, "DT_NEEDED count", u64::from(needed))?;
    let (Some(rela), Some(relasz), Some(strtab), Some(strsz), Some(hash)) = (rela, relasz, strtab, strsz, hash) else {
        return Err(CheckError::Missing { what: "a dynamic entry (DT_RELA, DT_RELASZ, DT_STRTAB, DT_STRSZ, DT_HASH, DT_NEEDED)" });
    };
    field(strsz > 0, "DT_STRSZ", strsz)?;
    let strings = file_of(strtab, strsz, false, "DT_STRTAB")?;
    let strings_end = file_index("DT_STRTAB", strings + strsz - 1)?;
    field(file.get(strings_end).copied() == Some(0), "the string table's terminator", 0)?;
    // The last byte terminates every in-range suffix, so only check its first byte per name.
    for i in 0..k {
        let off = dyn_at + 16 * i;
        if r64(file, off, "PT_DYNAMIC")? == 1 {
            let name_off = r64(file, off + 8, "PT_DYNAMIC")?;
            field(name_off < strsz, "DT_NEEDED's name", name_off)?;
            let start = file_index("DT_NEEDED", strings + name_off)?;
            field(file.get(start).map_or(false, |&byte| byte != 0), "DT_NEEDED's name length", 0)?;
        }
    }
    let hash_at = file_of(hash, 8, false, "DT_HASH")?;
    let buckets = u64::from(r32(file, hash_at, "DT_HASH")?);
    let nsyms = u64::from(r32(file, hash_at + 4, "DT_HASH")?);
    field(buckets > 0 && nsyms > 0, "DT_HASH bucket and chain counts", buckets)?;
    file_of(hash, 8 + 4 * (buckets + nsyms), false, "DT_HASH tables")?;
    field(syment == Some(24), "DT_SYMENT", syment.unwrap_or(0))?;
    file_of(symtab.ok_or(CheckError::Missing { what: "DT_SYMTAB" })?, nsyms * 24, false, "DT_SYMTAB")?;
    field(relaent == Some(24), "DT_RELAENT", relaent.unwrap_or(0))?;
    field(relasz % 24 == 0, "DT_RELASZ", relasz)?;
    field(relasz / 24 <= u64::from(u32::MAX), "DT_RELA count", relasz / 24)?;
    let rela_at = file_of(rela, relasz, false, "DT_RELA")?;
    let (mut relative, mut binds, mut tls_relocs) = (0u32, 0u32, 0u32);
    let mut saw_non_relative = false;
    for r in 0..relasz / 24 {
        let at = rela_at + 24 * r;
        let offset = r64(file, at, "Elf64_Rela")?;
        let info = r64(file, at + 8, "Elf64_Rela")?;
        let addend = r64(file, at + 16, "Elf64_Rela")?;
        let rtype = info & 0xFFFF_FFFF;
        if rtype == want_rel {
            file_of(offset, 8, true, "a relocation's word")?;
            field(!saw_non_relative, "a RELATIVE relocation after a non-relative relocation", r)?;
            let target = addend & ((1u64 << 56) - 1);
            field(info >> 32 == 0 && target < image_end, "a RELATIVE relocation", addend)?;
            relative += 1;
        } else if rtype == want_glob_dat || rtype == want_abs64 || rtype == want_jump_slot {
            saw_non_relative = true;
            file_of(offset, 8, true, "a relocation's word")?;
            field(info >> 32 != 0 && info >> 32 < nsyms, "a bind's symbol", info >> 32)?;
            binds += 1;
        } else if rtype == want_tprel {
            saw_non_relative = true;
            file_of(offset, 8, true, "a TLS_TPREL64 relocation's word")?;
            let Some((_, tls_memsz, _)) = tls_facts else {
                return Err(CheckError::Missing { what: "PT_TLS for TLS TPREL relocation" });
            };
            field(info >> 32 == 0 && addend <= tls_memsz, "a TLS TPREL relocation", addend)?;
            tls_relocs += 1;
        } else if rtype == want_tlsdesc {
            saw_non_relative = true;
            file_of(offset, 16, true, "a TLSDESC relocation's pair")?;
            let Some((_, tls_memsz, _)) = tls_facts else {
                return Err(CheckError::Missing { what: "PT_TLS for TLSDESC relocation" });
            };
            field(info >> 32 == 0 && addend <= tls_memsz, "a TLSDESC relocation", addend)?;
            tls_relocs += 1;
        } else {
            return Err(CheckError::Field { what: "a relocation's type", value: rtype });
        }
    }
    if let Some(count) = relacount {
        field(count == u64::from(relative), "DT_RELACOUNT", count)?;
    }
    match (jmprel, pltrelsz, pltrel) {
        (None, None, None) => {}
        (Some(jmp_vaddr), Some(jmp_sz), Some(jmp_kind)) => {
            field(jmp_kind == 7, "DT_PLTREL (DT_RELA)", jmp_kind)?;
            field(jmp_sz % 24 == 0, "DT_PLTRELSZ", jmp_sz)?;
            field(jmp_sz / 24 <= u64::from(u32::MAX - binds), "PLT and regular bind count", jmp_sz / 24 + u64::from(binds))?;
            let jmp_at = file_of(jmp_vaddr, jmp_sz, false, "DT_JMPREL")?;
            for r in 0..jmp_sz / 24 {
                let at = jmp_at + 24 * r;
                let offset = r64(file, at, "Elf64_Rela")?;
                let info = r64(file, at + 8, "Elf64_Rela")?;
                let rtype = info & 0xFFFF_FFFF;
                field(rtype == want_jump_slot, "a PLT relocation's type (JUMP_SLOT)", rtype)?;
                file_of(offset, 8, true, "a PLT relocation's slot")?;
                field(info >> 32 != 0 && info >> 32 < nsyms, "a PLT bind's symbol", info >> 32)?;
                binds += 1;
            }
        }
        (None, Some(_), None | Some(_))
        | (Some(_), None, None | Some(_))
        | (None, None, Some(_))
        | (Some(_), Some(_), None) => return Err(CheckError::Missing { what: "matching DT_JMPREL / DT_PLTRELSZ / DT_PLTREL" }),
    }
    Ok(ElfFacts { machine, entry, relative, binds, tls_relocs, needed, has_interp, init_array: init_facts, tls: tls_facts })
}

#[cfg(test)]
#[test]
fn elf_rejects_inconsistent_headers_before_reading_loads() {
    use crate::bytes::{set32, set64};
    use crate::elf::{EHDR, EM_X86_64, PAGE_X86_64, PT_LOAD};

    let mut file = [0u8; 120];
    set32(&mut file, 0, u32::from_le_bytes(*b"\x7fELF"));
    set32(&mut file, 4, u32::from_le_bytes([2, 1, 1, 0]));
    set32(&mut file, 16, 3 | (u32::from(EM_X86_64) << 16));
    set32(&mut file, 20, 1);
    set32(&mut file, 56, 1);
    assert_eq!(elf_debug_line(&file), Err(CheckError::Field { what: "e_ehsize", value: 0 }));

    set32(&mut file, 52, 64 | (56 << 16));
    assert_eq!(elf_debug_line(&file), Ok(None));
    set64(&mut file, 32, EHDR - 1);
    assert!(matches!(elf(&file), Err(CheckError::Field { what: "e_phoff", .. })));

    set64(&mut file, 32, EHDR);
    let (truncated, _) = file.split_at(119);
    assert!(matches!(elf(truncated), Err(CheckError::Bounds { what: "the program headers", .. })));
    set32(&mut file, 64, PT_LOAD);
    set64(&mut file, 72, 1);
    set64(&mut file, 80, 2);
    set64(&mut file, 112, PAGE_X86_64);
    assert!(matches!(elf(&file), Err(CheckError::Align { at: EHDR, .. })));
    set64(&mut file, 80, 1);
    set64(&mut file, 112, 2 * PAGE_X86_64);
    assert!(matches!(elf(&file), Err(CheckError::Field { what: "a load's memory size", .. })));
}
