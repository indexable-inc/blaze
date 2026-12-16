//! Pure `#![no_std]` `#![forbid(unsafe_code)]` `#![blaze::sans_io]` AArch64 ELF64 loader and
//! initial Linux user-stack / auxiliary-vector (`auxv`) builder.
//!
//! Supports both static executables (`ET_EXEC`) and PIE / dynamically linked executables
//! (`ET_DYN` + `PT_INTERP`, e.g. `/lib/ld-linux-aarch64.so.1`), building the exact Linux AArch64
//! initial user stack (`argc`, `argv`, `envp`, `auxv` with deterministic `AT_RANDOM` and strict
//! 16-byte stack pointer alignment).

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_own::Alloc;

use crate::guarded::{GuardedString, GuardedVec};
use crate::linux_abi::{
    AARCH64_DETERMINISTIC_HWCAP, AT_BASE, AT_CLKTCK, AT_EGID, AT_ENTRY, AT_EUID, AT_EXECFN,
    AT_FLAGS, AT_GID, AT_HWCAP, AT_HWCAP2, AT_NULL, AT_PAGESZ, AT_PHDR, AT_PHENT, AT_PHNUM,
    AT_PLATFORM, AT_RANDOM, AT_SECURE, AT_UID, PROT_EXEC, PROT_READ, PROT_WRITE,
};

// ---------------------------------------------------------------------------
// ELF64 Constants (AArch64 Little-Endian)
// ---------------------------------------------------------------------------

pub const ELF_MAGIC: [u8; 4] = [0x7F, b'E', b'L', b'F'];
pub const ELFCLASS64: u8 = 2;
pub const ELFDATA2LSB: u8 = 1;
pub const EV_CURRENT: u8 = 1;

pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const EM_AARCH64: u16 = 183;

pub const PT_NULL: u32 = 0;
pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_NOTE: u32 = 4;
pub const PT_PHDR: u32 = 6;
pub const PT_TLS: u32 = 7;
pub const PT_GNU_STACK: u32 = 0x6474_E551;
pub const PT_GNU_RELRO: u32 = 0x6474_E552;

pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

pub const ELF64_EHDR_SIZE: usize = 64;
pub const ELF64_PHDR_SIZE: usize = 56;

/// Default load base for PIE (`ET_DYN`) main executables (4 KiB aligned, canonical Linux VA).
pub const DEFAULT_PIE_BASE: u64 = 0x0000_5555_5555_0000;
/// Default load base for the ELF dynamic interpreter (`PT_INTERP`, e.g. `ld-linux-aarch64.so.1`).
pub const DEFAULT_INTERP_BASE: u64 = 0x0000_7FFF_F7DD_0000;
/// Default top of the initial EL0 user stack (16-byte aligned).
pub const DEFAULT_USER_STACK_TOP: u64 = 0x0000_7FFF_FFFF_0000;
/// Default initial user stack reservation size (8 MiB, matching standard Linux `RLIMIT_STACK`).
pub const DEFAULT_USER_STACK_SIZE: u64 = 8 * 1024 * 1024;
/// Standard Linux AArch64 user page size exposed in `AT_PAGESZ`.
pub const LINUX_PAGE_SIZE: u64 = 4096;
/// Exclusive upper bound for the guest's 48-bit EL0 translation regime.
pub(crate) const LINUX_USER_END: u64 = 1 << 48;

/// Maximum number of ELF program headers accepted from a single image (Rule 18 bound).
pub const MAX_ELF_PHDRS: usize = 64;
/// Maximum `PT_INTERP` path length.
pub const MAX_INTERP_LEN: usize = 256;
/// Maximum initial user stack image bytes built by [`build_initial_stack`].
pub const MAX_INITIAL_STACK_BYTES: usize = 256 * 1024;

// ---------------------------------------------------------------------------
// Typed Errors & Parsed ELF64 Representation
// ---------------------------------------------------------------------------

/// Typed ELF64 parsing / loading refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ElfError {
    TooShort,
    BadMagic,
    NotElf64,
    NotLittleEndian,
    UnsupportedMachine { machine: u16 },
    UnsupportedType { elf_type: u16 },
    BadPhdrTable,
    TooManyPhdrs { count: u16 },
    SegmentOutOfBounds,
    SegmentFileExceedsMem,
    AddressOverflow,
    NoLoadSegments,
    InterpInvalidUtf8,
    InterpTooLong,
    StackOverflow,
}

/// Parsed 64-byte ELF64 file header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elf64Header {
    pub elf_type: u16,
    pub machine: u16,
    pub entry: u64,
    pub phoff: u64,
    pub phentsize: u16,
    pub phnum: u16,
}

/// One parsed 56-byte ELF64 program header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elf64Phdr {
    pub p_type: u32,
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_paddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_align: u64,
}

impl Elf64Phdr {
    /// Converts ELF `PF_R | PF_W | PF_X` flags into Linux `PROT_*` bits.
    pub const fn linux_prot(&self) -> u32 {
        let mut prot = 0u32;
        if self.p_flags & PF_R != 0 {
            prot |= PROT_READ;
        }
        if self.p_flags & PF_W != 0 {
            prot |= PROT_WRITE;
        }
        if self.p_flags & PF_X != 0 {
            prot |= PROT_EXEC;
        }
        prot
    }
}

/// One relocated `PT_LOAD` segment ready to map into guest virtual memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadSegment<'a> {
    /// Page-aligned guest virtual start address.
    pub vaddr_start: u64,
    /// Page-aligned byte length covering `[vaddr_start .. vaddr_start + map_len)`.
    pub map_len: u64,
    /// Exact relocated byte offset where file data begins (`p_vaddr + load_bias`).
    pub data_vaddr: u64,
    /// Linux `PROT_READ | PROT_WRITE | PROT_EXEC` protection mask.
    pub prot: u32,
    /// Segment file bytes (`p_filesz`); trailing `p_memsz - p_filesz` is zero-filled BSS.
    pub file_bytes: GuardedVec<'a, u8>,
    /// Total in-memory segment size (`p_memsz`).
    pub memsz: u64,
}

/// Parsed `PT_TLS` template metadata (used by libc/V8 thread-local storage setup).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlsTemplate {
    pub vaddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub align: u64,
}

/// Fully parsed and relocated AArch64 ELF64 binary image (sans-IO, ready to map).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedElfImage<'a> {
    pub header: Elf64Header,
    pub load_bias: u64,
    pub entry_va: u64,
    /// Zero if the table needs a separate mapping when building the process.
    pub phdr_va: u64,
    pub phent: u64,
    pub phnum: u64,
    /// Highest page-aligned virtual address after all `PT_LOAD` segments (initial `brk`).
    pub brk_base: u64,
    /// Optional dynamic linker path from `PT_INTERP` (e.g. `"/lib/ld-linux-aarch64.so.1"`).
    pub interp_path: Option<GuardedString<'a>>,
    /// Optional `PT_TLS` template.
    pub tls: Option<TlsTemplate>,
    /// Whether `PT_GNU_STACK` requested executable stack (default `false`, W^X safe).
    pub stack_exec: bool,
    /// All `PT_LOAD` segments in file order, then any separate process header page.
    pub segments: GuardedVec<'a, LoadSegment<'a>>,
}

/// Complete process image ready for EL0 execution (main executable + optional interpreter + stack).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcessImage<'a> {
    /// Main executable image.
    pub main: LoadedElfImage<'a>,
    /// Optional loaded interpreter (`PT_INTERP`) image.
    pub interp: Option<LoadedElfImage<'a>>,
    /// Initial EL0 `PC` (interpreter entry if dynamic, else main entry).
    pub start_pc: u64,
    /// Initial EL0 `SP` (strictly 16-byte aligned).
    pub start_sp: u64,
    /// Stack region base VA (`stack_top - stack_size`).
    pub stack_base: u64,
    /// Stack region length in bytes.
    pub stack_size: u64,
    /// Initialized stack bytes to write at `start_sp` (`start_sp + stack_bytes.len() == stack_top`).
    pub stack_bytes: GuardedVec<'a, u8>,
    /// Initial program break (`brk`) after main executable `PT_LOAD` segments.
    pub brk_base: u64,
}

// ---------------------------------------------------------------------------
// Parsing & Loading
// ---------------------------------------------------------------------------

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let slice = bytes.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

pub const fn page_align_down(addr: u64, page_size: u64) -> u64 {
    if page_size == 0 { 0 } else { addr - addr % page_size }
}

pub const fn page_align_up(addr: u64, page_size: u64) -> Option<u64> {
    if page_size == 0 {
        return None;
    }
    let rem = addr % page_size;
    if rem == 0 { Some(addr) } else { addr.checked_add(page_size - rem) }
}

/// Parses and validates an AArch64 ELF64 header without allocating.
pub fn parse_elf64_header(bytes: &[u8]) -> Result<Elf64Header, ElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(ElfError::TooShort);
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(ElfError::BadMagic);
    }
    if bytes[4] != ELFCLASS64 {
        return Err(ElfError::NotElf64);
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(ElfError::NotLittleEndian);
    }
    if bytes[6] != EV_CURRENT || read_u32_le(bytes, 20) != Some(u32::from(EV_CURRENT)) {
        return Err(ElfError::BadMagic);
    }
    let elf_type = read_u16_le(bytes, 16).ok_or(ElfError::TooShort)?;
    if elf_type != ET_EXEC && elf_type != ET_DYN {
        return Err(ElfError::UnsupportedType { elf_type });
    }
    let machine = read_u16_le(bytes, 18).ok_or(ElfError::TooShort)?;
    if machine != EM_AARCH64 {
        return Err(ElfError::UnsupportedMachine { machine });
    }
    let entry = read_u64_le(bytes, 24).ok_or(ElfError::TooShort)?;
    let phoff = read_u64_le(bytes, 32).ok_or(ElfError::TooShort)?;
    let phentsize = read_u16_le(bytes, 54).ok_or(ElfError::TooShort)?;
    let phnum = read_u16_le(bytes, 56).ok_or(ElfError::TooShort)?;
    let ehsize = read_u16_le(bytes, 52).ok_or(ElfError::TooShort)?;
    if usize::from(ehsize) != ELF64_EHDR_SIZE || phoff < u64::from(ehsize) || phoff % 8 != 0
        || usize::from(phentsize) != ELF64_PHDR_SIZE || phnum == 0
    {
        return Err(ElfError::BadPhdrTable);
    }
    if usize::from(phnum) > MAX_ELF_PHDRS {
        return Err(ElfError::TooManyPhdrs { count: phnum });
    }
    let end = phoff.checked_add(u64::from(phentsize) * u64::from(phnum))
        .ok_or(ElfError::BadPhdrTable)?;
    if usize::try_from(end).map_err(|_| ElfError::BadPhdrTable)? > bytes.len() {
        return Err(ElfError::BadPhdrTable);
    }
    Ok(Elf64Header { elf_type, machine, entry, phoff, phentsize, phnum })
}

/// Parses and relocates an AArch64 ELF64 binary into a [`LoadedElfImage`].
///
/// For `ET_DYN` (PIE or shared dynamic linker), `pie_base` is added as the load bias; for
/// `ET_EXEC`, `load_bias` is `0`.
pub fn load_elf64<'a>(
    bytes: &[u8],
    pie_base: u64,
    page_size: u64,
) -> Result<LoadedElfImage<'a>, ElfError> using alloc: Alloc<'a> {
    let header = parse_elf64_header(bytes)?;
    let load_bias = if header.elf_type == ET_DYN { pie_base } else { 0 };
    let phoff = usize::try_from(header.phoff).map_err(|_| ElfError::BadPhdrTable)?;
    let phnum = usize::from(header.phnum);
    // The complete table was bounded by parse_elf64_header.
    let table_len = phnum * ELF64_PHDR_SIZE;
    let table_end = phoff + table_len;
    if !page_size.is_power_of_two() || load_bias % page_size != 0 {
        return Err(ElfError::BadPhdrTable);
    }

    let mut segments: GuardedVec<'a, LoadSegment<'a>> = GuardedVec::new();
    let mut interp_path: Option<GuardedString<'a>> = None;
    let mut tls: Option<TlsTemplate> = None;
    let mut stack_exec = None;
    let mut phdr_va: Option<u64> = None;
    let mut mapped_phdr_va: Option<u64> = None;
    let mut max_end: u64 = 0;

    for idx in 0..phnum {
        let base = phoff + idx * ELF64_PHDR_SIZE;
        let phdr = Elf64Phdr {
            p_type: read_u32_le(bytes, base).ok_or(ElfError::BadPhdrTable)?,
            p_flags: read_u32_le(bytes, base + 4).ok_or(ElfError::BadPhdrTable)?,
            p_offset: read_u64_le(bytes, base + 8).ok_or(ElfError::BadPhdrTable)?,
            p_vaddr: read_u64_le(bytes, base + 16).ok_or(ElfError::BadPhdrTable)?,
            p_paddr: read_u64_le(bytes, base + 24).ok_or(ElfError::BadPhdrTable)?,
            p_filesz: read_u64_le(bytes, base + 32).ok_or(ElfError::BadPhdrTable)?,
            p_memsz: read_u64_le(bytes, base + 40).ok_or(ElfError::BadPhdrTable)?,
            p_align: read_u64_le(bytes, base + 48).ok_or(ElfError::BadPhdrTable)?,
        };

        if phdr.p_type == PT_LOAD || phdr.p_type == PT_TLS {
            if phdr.p_filesz > phdr.p_memsz {
                return Err(ElfError::SegmentFileExceedsMem);
            }
            let align = phdr.p_align.max(1);
            if !align.is_power_of_two() || load_bias % align != 0 {
                return Err(ElfError::BadPhdrTable);
            }
            // Both alignments are powers of two, so the larger implies both.
            // Only a fully aligned PT_LOAD destination can accept an independent
            // byte copy from an unaligned file offset into fresh anonymous pages.
            let required = if phdr.p_type == PT_LOAD { align.max(page_size) } else { align };
            let offset = phdr.p_vaddr % required;
            if offset != phdr.p_offset % required && !(phdr.p_type == PT_LOAD && offset == 0) {
                return Err(ElfError::BadPhdrTable);
            }
        }
        match phdr.p_type {
            PT_LOAD => {
                if phdr.p_memsz == 0 {
                    continue;
                }
                let file_off =
                    usize::try_from(phdr.p_offset).map_err(|_| ElfError::SegmentOutOfBounds)?;
                let file_sz =
                    usize::try_from(phdr.p_filesz).map_err(|_| ElfError::SegmentOutOfBounds)?;
                let file_end =
                    file_off.checked_add(file_sz).ok_or(ElfError::SegmentOutOfBounds)?;
                let seg_slice =
                    bytes.get(file_off..file_end).ok_or(ElfError::SegmentOutOfBounds)?;

                let data_vaddr =
                    phdr.p_vaddr.checked_add(load_bias).ok_or(ElfError::AddressOverflow)?;
                let vaddr_end =
                    data_vaddr.checked_add(phdr.p_memsz).ok_or(ElfError::AddressOverflow)?;
                let vaddr_start = page_align_down(data_vaddr, page_size);
                let map_end =
                    page_align_up(vaddr_end, page_size).ok_or(ElfError::AddressOverflow)?;
                // The VM maps whole pages. A second mapping of even one shared
                // page would discard the first segment's bytes or permissions.
                if map_end > LINUX_USER_END || segments.iter().any(|seg| {
                    seg.vaddr_start < map_end && vaddr_start < seg.vaddr_start + seg.map_len
                }) {
                    return Err(ElfError::SegmentOutOfBounds);
                }
                let map_len = map_end - vaddr_start;
                if file_off <= phoff && table_end <= file_end && phdr.p_flags & PF_R != 0 {
                    let va = data_vaddr + (header.phoff - phdr.p_offset);
                    if va % 8 == 0 && (mapped_phdr_va.is_none() || phdr_va == Some(va)) {
                        mapped_phdr_va = Some(va);
                    }
                }
                if map_end > max_end {
                    max_end = map_end;
                }
                segments.push(LoadSegment {
                    vaddr_start,
                    map_len,
                    data_vaddr,
                    prot: phdr.linux_prot(),
                    file_bytes: GuardedVec::from_slice(seg_slice),
                    memsz: phdr.p_memsz,
                });
            }
            PT_PHDR => {
                if phdr_va.is_some() || !segments.is_empty() || phdr.p_offset != header.phoff
                    || phdr.p_filesz != u64::from(header.phentsize) * u64::from(header.phnum)
                    || phdr.p_memsz != phdr.p_filesz
                {
                    return Err(ElfError::BadPhdrTable);
                }
                phdr_va =
                    Some(phdr.p_vaddr.checked_add(load_bias).ok_or(ElfError::AddressOverflow)?);
            }
            PT_INTERP => {
                let off =
                    usize::try_from(phdr.p_offset).map_err(|_| ElfError::SegmentOutOfBounds)?;
                let sz =
                    usize::try_from(phdr.p_filesz).map_err(|_| ElfError::SegmentOutOfBounds)?;
                if sz > MAX_INTERP_LEN {
                    return Err(ElfError::InterpTooLong);
                }
                let end = off.checked_add(sz).ok_or(ElfError::SegmentOutOfBounds)?;
                let raw = bytes.get(off..end).ok_or(ElfError::SegmentOutOfBounds)?;
                if interp_path.is_some() || sz < 2 || raw[0] != b'/'
                    || raw[sz - 1] != 0 || raw[..sz - 1].contains(&0)
                {
                    return Err(ElfError::BadPhdrTable);
                }
                let trimmed = &raw[..sz - 1];
                let text =
                    core::str::from_utf8(trimmed).map_err(|_| ElfError::InterpInvalidUtf8)?;
                interp_path = Some(GuardedString::from_str(text));
            }
            PT_TLS => {
                let vaddr =
                    phdr.p_vaddr.checked_add(load_bias).ok_or(ElfError::AddressOverflow)?;
                let end = vaddr.checked_add(phdr.p_memsz).ok_or(ElfError::AddressOverflow)?;
                let file_end = phdr.p_offset.checked_add(phdr.p_filesz)
                    .ok_or(ElfError::SegmentOutOfBounds)?;
                if tls.is_some() || end > LINUX_USER_END
                    || usize::try_from(file_end).map_err(|_| ElfError::SegmentOutOfBounds)? > bytes.len()
                {
                    return Err(ElfError::SegmentOutOfBounds);
                }
                tls = Some(TlsTemplate {
                    vaddr,
                    filesz: phdr.p_filesz,
                    memsz: phdr.p_memsz,
                    align: phdr.p_align.max(1),
                });
            }
            PT_GNU_STACK => {
                if stack_exec.is_some() {
                    return Err(ElfError::BadPhdrTable);
                }
                stack_exec = Some((phdr.p_flags & PF_X) != 0);
            }
            _ => {}
        }
    }

    if segments.is_empty() {
        return Err(ElfError::NoLoadSegments);
    }

    let entry_va = header.entry.checked_add(load_bias).ok_or(ElfError::AddressOverflow)?;
    let entry_end = entry_va.checked_add(4).ok_or(ElfError::AddressOverflow)?;
    if entry_va % 4 != 0 || !segments.iter().any(|seg| {
        seg.prot & PROT_EXEC != 0 && entry_va >= seg.data_vaddr
            && usize::try_from(entry_end - seg.data_vaddr)
                .is_ok_and(|end| end <= seg.file_bytes.len())
    }) {
        return Err(ElfError::SegmentOutOfBounds);
    }
    if phdr_va.is_some() && phdr_va != mapped_phdr_va {
        return Err(ElfError::BadPhdrTable);
    }

    Ok(LoadedElfImage {
        header,
        load_bias,
        entry_va,
        phdr_va: mapped_phdr_va.unwrap_or(0),
        phent: u64::from(header.phentsize),
        phnum: u64::from(header.phnum),
        brk_base: max_end,
        interp_path,
        tls,
        stack_exec: stack_exec.unwrap_or(false),
        segments,
    })
}

/// Parameters for building the initial Linux AArch64 EL0 user stack.
#[derive(Clone, Copy, Debug)]
pub struct InitialStackParams<'p> {
    pub stack_top: u64,
    pub page_size: u64,
    pub phdr_va: u64,
    pub phent: u64,
    pub phnum: u64,
    pub entry_va: u64,
    pub interp_base: u64,
    pub uid: u64,
    pub gid: u64,
    pub random_bytes: [u8; 16],
    pub exec_path: &'p str,
    pub argv: &'p [&'p str],
    pub envp: &'p [&'p str],
}

/// Builds the exact Linux AArch64 initial user stack (`argc`, `argv`, `envp`, `auxv`, strings,
/// `AT_RANDOM`, `AT_PLATFORM`, `AT_EXECFN`), guaranteeing `start_sp % 16 == 0` and
/// `start_sp + bytes.len() == params.stack_top`.
pub fn build_initial_stack<'a>(
    params: &InitialStackParams<'_>,
) -> Result<(u64, GuardedVec<'a, u8>), ElfError> using alloc: Alloc<'a> {
    if (params.stack_top & 0xF) != 0 || params.stack_top > LINUX_USER_END
        || !params.page_size.is_power_of_two()
    {
        return Err(ElfError::StackOverflow);
    }

    // Preflight the entire layout before allocating, including the pointer tables,
    // both terminators and all alignment padding. Each string must fit as one C string.
    const AUX_COUNT: usize = 19;
    const PLATFORM: &[u8] = b"aarch64\0";
    let header_words = (3 + AUX_COUNT * 2)
        .checked_add(params.argv.len())
        .and_then(|n| n.checked_add(params.envp.len()))
        .ok_or(ElfError::StackOverflow)?;
    let pad_word = header_words & 1;
    let header_bytes = header_words.checked_add(pad_word)
        .and_then(|n| n.checked_mul(8))
        .ok_or(ElfError::StackOverflow)?;
    if header_bytes > MAX_INITIAL_STACK_BYTES {
        return Err(ElfError::StackOverflow);
    }
    let mut strings_len = 0usize;
    let strings = params.argv.iter().chain(params.envp.iter()).chain(core::iter::once(&params.exec_path));
    for &s in strings.clone() {
        strings_len = strings_len.checked_add(s.len())
            .and_then(|n| n.checked_add(1))
            .ok_or(ElfError::StackOverflow)?;
        if strings_len > MAX_INITIAL_STACK_BYTES - header_bytes || s.as_bytes().contains(&0) {
            return Err(ElfError::StackOverflow);
        }
    }
    let random_offset = header_bytes.checked_add(strings_len)
        .and_then(|n| n.checked_add(PLATFORM.len()))
        .and_then(|n| n.checked_add(15))
        .ok_or(ElfError::StackOverflow)? & !15usize;
    let total_bytes = random_offset.checked_add(params.random_bytes.len())
        .ok_or(ElfError::StackOverflow)?;
    if total_bytes > MAX_INITIAL_STACK_BYTES {
        return Err(ElfError::StackOverflow);
    }
    let total_u64 = u64::try_from(total_bytes).map_err(|_| ElfError::StackOverflow)?;
    let start_sp = params.stack_top.checked_sub(total_u64).ok_or(ElfError::StackOverflow)?;
    let mut stack = GuardedVec::with_capacity(total_bytes);
    let argc = u64::try_from(params.argv.len()).map_err(|_| ElfError::StackOverflow)?;
    stack.extend_from_slice(&argc.to_le_bytes());
    let mut cursor = start_sp + u64::try_from(header_bytes).map_err(|_| ElfError::StackOverflow)?;
    for strings in [params.argv, params.envp] {
        for &s in strings {
            stack.extend_from_slice(&cursor.to_le_bytes());
            cursor += u64::try_from(s.len() + 1).map_err(|_| ElfError::StackOverflow)?;
        }
        stack.extend_from_slice(&0u64.to_le_bytes());
    }
    let execfn_va = cursor;
    let platform_va = cursor + u64::try_from(params.exec_path.len() + 1)
        .map_err(|_| ElfError::StackOverflow)?;
    let random_va = params.stack_top - 16;
    let auxv: [(u64, u64); AUX_COUNT] = [
        (AT_PHDR, params.phdr_va),
        (AT_PHENT, params.phent),
        (AT_PHNUM, params.phnum),
        (AT_PAGESZ, params.page_size),
        (AT_BASE, params.interp_base),
        (AT_FLAGS, 0),
        (AT_ENTRY, params.entry_va),
        (AT_UID, params.uid),
        (AT_EUID, params.uid),
        (AT_GID, params.gid),
        (AT_EGID, params.gid),
        (AT_PLATFORM, platform_va),
        (AT_HWCAP, AARCH64_DETERMINISTIC_HWCAP),
        (AT_CLKTCK, 100),
        (AT_SECURE, 0),
        (AT_RANDOM, random_va),
        (AT_HWCAP2, 0),
        (AT_EXECFN, execfn_va),
        (AT_NULL, 0),
    ];

    for (tag, val) in auxv {
        stack.extend_from_slice(&tag.to_le_bytes());
        stack.extend_from_slice(&val.to_le_bytes());
    }
    if pad_word == 1 {
        stack.extend_from_slice(&0u64.to_le_bytes());
    }
    for &s in strings {
        stack.extend_from_slice(s.as_bytes());
        stack.push(0);
    }
    stack.extend_from_slice(PLATFORM);
    stack.resize(random_offset, 0);
    stack.extend_from_slice(&params.random_bytes);

    Ok((start_sp, stack))
}

/// Loads a main ELF64 binary (plus optional `PT_INTERP` dynamic linker bytes) and constructs
/// the complete [`ProcessImage`] ready to run at EL0.
pub fn build_process_image<'a>(
    main_elf: &[u8],
    interp_elf: Option<&[u8]>,
    exec_path: &str,
    argv: &[&str],
    envp: &[&str],
    random_bytes: [u8; 16],
    uid: u64,
    gid: u64,
) -> Result<ProcessImage<'a>, ElfError> using alloc: Alloc<'a> {
    let mut main = load_elf64(main_elf, DEFAULT_PIE_BASE, LINUX_PAGE_SIZE)?;
    if main.interp_path.is_some() != interp_elf.is_some() {
        return Err(ElfError::BadPhdrTable);
    }
    let interp = match interp_elf {
        Some(bytes) => Some(load_elf64(bytes, DEFAULT_INTERP_BASE, LINUX_PAGE_SIZE)?),
        None => None,
    };
    let (start_pc, interp_base) = match &interp {
        Some(ld) => {
            if ld.interp_path.is_some() {
                return Err(ElfError::BadPhdrTable);
            }
            (ld.entry_va, ld.load_bias)
        }
        None => (main.entry_va, 0),
    };
    let stack_top = DEFAULT_USER_STACK_TOP;
    let stack_size = DEFAULT_USER_STACK_SIZE;
    let stack_base = stack_top - stack_size;
    // Compact byte-copy images may omit the headers from their loadable data.
    // Reserve a read-only page for the actual table instead of guessing AT_PHDR.
    let reserved_base = if main.phdr_va == 0 { stack_base - LINUX_PAGE_SIZE } else { stack_base };
    let overlaps_reserved = |seg: &LoadSegment<'_>| {
        seg.vaddr_start < stack_top && reserved_base < seg.vaddr_start + seg.map_len
    };
    if main.segments.iter().any(overlaps_reserved) {
        return Err(ElfError::SegmentOutOfBounds);
    }
    if let Some(ld) = &interp {
        for seg in &ld.segments {
            if overlaps_reserved(seg) || main.segments.iter().any(|other| {
                other.vaddr_start < seg.vaddr_start + seg.map_len
                    && seg.vaddr_start < other.vaddr_start + other.map_len
            }) {
                return Err(ElfError::SegmentOutOfBounds);
            }
        }
    }
    if main.phdr_va == 0 {
        let off = usize::try_from(main.header.phoff).map_err(|_| ElfError::BadPhdrTable)?;
        let len = usize::from(main.header.phnum) * ELF64_PHDR_SIZE;
        let memsz = u64::try_from(len).map_err(|_| ElfError::BadPhdrTable)?;
        if memsz > LINUX_PAGE_SIZE {
            return Err(ElfError::BadPhdrTable);
        }
        main.phdr_va = reserved_base;
        main.segments.push(LoadSegment {
            vaddr_start: reserved_base,
            map_len: LINUX_PAGE_SIZE,
            data_vaddr: reserved_base,
            prot: PROT_READ,
            file_bytes: GuardedVec::from_slice(&main_elf[off..off + len]),
            memsz,
        });
    }
    let (start_sp, stack_bytes) = build_initial_stack(&InitialStackParams {
        stack_top,
        page_size: LINUX_PAGE_SIZE,
        phdr_va: main.phdr_va,
        phent: main.phent,
        phnum: main.phnum,
        entry_va: main.entry_va,
        interp_base,
        uid,
        gid,
        random_bytes,
        exec_path,
        argv,
        envp,
    })?;
    let brk_base = main.brk_base;
    Ok(ProcessImage {
        main,
        interp,
        start_pc,
        start_sp,
        stack_base,
        stack_size,
        stack_bytes,
        brk_base,
    })
}
