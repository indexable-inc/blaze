//! The ELF writer: a laid-out program as one AArch64 Linux executable, position-independent
//! (`ET_DYN` with `DF_1_PIE`), started by glibc's dynamic loader, which binds its C names and
//! applies its relocations before `_start`. Structures: the System V gABI and its AArch64
//! supplement (`Elf64_Ehdr`, `Elf64_Phdr`, `Elf64_Dyn`, `Elf64_Sym`, `Elf64_Rela`, the SysV hash
//! table; `R_AARCH64_RELATIVE` 1027, `R_AARCH64_GLOB_DAT` 1025, `R_AARCH64_ABS64` 257), and
//! glibc's `<elf.h>` for the GNU program headers and `DT_FLAGS_1`.
//!
//! Loaders use program headers. Section headers expose provenance, line tables and custom sections.
//!
//! | load | holds | protection |
//! |---|---|---|
//! | text | the ELF header, program headers, the interpreter's path, the build-id note, the code | r-x |
//! | const | the dynamic section, the GOT, relro parts, read-only data (`PT_GNU_RELRO` over all of it) | rw-, then r-- |
//! | data | writable statics, zeroed ones past the file bytes | rw- |
//! | meta | `.dynsym`, `.dynstr`, the SysV hash, `.rela.dyn` | r-- |
//!
//! Facts marked "to verify" (by the Linux run test, not written yet: the host test is macOS's):
//! glibc's `ld.so` accepts the dynamic section's tables in a load after the data; an
//! unversioned reference binds to glibc's default version of the name; a one-bucket SysV hash
//! with every chain empty is a valid table for an executable that exports nothing.

#![forbid(unsafe_code)]

#[cfg(feature = "native")]
use blaze_code::record::Symbol;
#[cfg(feature = "native")]
use blaze_native::Platform as NativePlatform;
#[cfg(feature = "native")]
use blaze_native::image::{Image, Region};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{String, Vec};

use super::{bytes, start};
use super::eh_out::EhSections;
use super::error::{ExportError, aligned, u64_of, up, usize_of};
use super::input::{DEFAULT_PRODUCER, ElfLinkMode, Platform};
use super::layout::{FixTo, Laid, Member, Plan, TextEmitPlan};
#[cfg(feature = "native")]
use super::native_merge::{ElfRelaKind, MergeError, MergedElf};
#[cfg(not(feature = "native"))]
use super::input::NoNative as MergedElf;
use super::par::{
    ContiguousSink, EmitError, EmitImage, EmitSink, ExportLinkTimes, ExportRunner, SequentialExportRunner, VecImageSink,
    resize_zero, usize_to_u64,
};
use super::plant::{NoPlant, Plant, Planted};

/// Linux AArch64 maximum page alignment (64 KiB).
pub const PAGE: u64 = 0x1_0000;
/// Linux x86-64 page alignment (4 KiB).
pub const PAGE_X86_64: u64 = 0x1000;

/// ELF `e_machine` for System V AMD64 (`x86_64`).
pub const EM_X86_64: u16 = 62;
/// ELF `e_machine` for AArch64 (`arm64`).
pub const EM_AARCH64: u16 = 183;

/// Dynamic linker path (`PT_INTERP`) for Linux AArch64 glibc.
pub const INTERP_AARCH64: &str = "/lib/ld-linux-aarch64.so.1";
/// Dynamic linker path (`PT_INTERP`) for Linux x86-64 glibc.
pub const INTERP_X86_64: &str = "/lib64/ld-linux-x86-64.so.2";

/// ELF target architecture for the Linux ELF64 writer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ElfArch {
    Aarch64,
    X86_64,
}

impl ElfArch {
    pub const fn of_platform(platform: Platform) -> Self {
        match platform {
            Platform::LinuxX86_64 | Platform::WindowsX86_64 => Self::X86_64,
            Platform::MacosArm64 | Platform::LinuxArm64 | Platform::WindowsArm64 => Self::Aarch64,
        }
    }

    pub const fn platform(self) -> Platform {
        match self {
            Self::Aarch64 => Platform::LinuxArm64,
            Self::X86_64 => Platform::LinuxX86_64,
        }
    }

    #[cfg(feature = "native")]
    pub const fn of_native(platform: NativePlatform) -> Self {
        match platform {
            NativePlatform::LinuxX86_64 => Self::X86_64,
            NativePlatform::MacosArm64 | NativePlatform::LinuxArm64 => Self::Aarch64,
        }
    }

    pub const fn page(self) -> u64 {
        match self {
            Self::Aarch64 => PAGE,
            Self::X86_64 => PAGE_X86_64,
        }
    }

    pub const fn machine(self) -> u16 {
        match self {
            Self::Aarch64 => EM_AARCH64,
            Self::X86_64 => EM_X86_64,
        }
    }

    pub const fn interp(self) -> &'static str {
        match self {
            Self::Aarch64 => INTERP_AARCH64,
            Self::X86_64 => INTERP_X86_64,
        }
    }

    pub const fn rel_relative(self) -> u64 {
        match self {
            Self::Aarch64 => R_AARCH64_RELATIVE,
            Self::X86_64 => R_X86_64_RELATIVE,
        }
    }

    pub const fn rel_glob_dat(self) -> u64 {
        match self {
            Self::Aarch64 => R_AARCH64_GLOB_DAT,
            Self::X86_64 => R_X86_64_GLOB_DAT,
        }
    }

    pub const fn rel_abs64(self) -> u64 {
        match self {
            Self::Aarch64 => R_AARCH64_ABS64,
            Self::X86_64 => R_X86_64_64,
        }
    }

    pub const fn rel_tls_tprel(self) -> u64 {
        match self {
            Self::Aarch64 => R_AARCH64_TLS_TPREL64,
            Self::X86_64 => R_X86_64_TPOFF64,
        }
    }

    pub const fn rel_tlsdesc(self) -> u64 {
        match self {
            Self::Aarch64 => R_AARCH64_TLSDESC,
            Self::X86_64 => R_X86_64_TLSDESC,
        }
    }
}

pub(crate) const EHDR: u64 = 64;
pub(crate) const PHDR: u64 = 56;
pub(crate) const ELF_IDENT: [u8; 16] = *b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0";
/// Every program header at the most: PHDR, INTERP, NOTE, up to six LOADs (text, const, data,
/// native text, native data, meta), DYNAMIC, TLS, GNU_RELRO, GNU_EH_FRAME, GNU_STACK.
const MAX_PHDRS: u64 = 14;
const INTERP_AT: u64 = EHDR + PHDR * MAX_PHDRS;
// Both `/lib/ld-linux-aarch64.so.1\0` (27 B) and `/lib64/ld-linux-x86-64.so.2\0` (28 B) round up
// to the same 4-byte-aligned `NOTE_AT` (876) and 16-byte-aligned `TEXT_AT` (912).
const NOTE_AT: u64 = (INTERP_AT + 28 + 3) & !3;
/// `Elf64_Nhdr` (namesz, descsz, type), "GNU\0", a 16-byte id.
const NOTE_LEN: u64 = 12 + 4 + 16;
pub const TEXT_AT: u64 = (NOTE_AT + NOTE_LEN + 15) & !15;

pub(crate) const PT_LOAD: u32 = 1;
pub(crate) const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_PHDR: u32 = 6;
pub(crate) const PT_TLS: u32 = 7;
/// AArch64 ELF TLS Variant I layout for the main executable's per-thread `ROOT` slots:
/// TCB is 16 bytes at `tpidr_el0`, so with `p_align = 16` and `p_vaddr % p_align == 0`, both
/// glibc and musl place byte 0 of `PT_TLS` at `tpidr_el0 + align_up(16, 16) = tpidr_el0 + 16`.
/// Reserves [`blaze_code::tls::ELF_TLS_ROOT_MEMSZ`] (16 bytes = 2 slots): slot 0 (`+0..+8`) is
/// this executable's own indexed-TLS table pointer; slot 1 (`+8..+16`) is the hosted JIT run's
/// table pointer (`blaze-launcher` / `blaze-ladder`).
pub(crate) const TLS_ROOT_ALIGN: u64 = 16;
pub(crate) const TLS_ROOT_OFFSET: u64 = 16;
pub(crate) const TLS_ROOT_MEMSZ: u64 = blaze_code::tls::ELF_TLS_ROOT_MEMSZ;
/// `.eh_frame_hdr`, which glibc's and libgcc's unwinders find through `dl_iterate_phdr`.
pub(crate) const PT_GNU_EH_FRAME: u32 = 0x6474_E550;
pub(crate) const PT_GNU_STACK: u32 = 0x6474_E551;
pub(crate) const PT_GNU_RELRO: u32 = 0x6474_E552;
pub(crate) const PF_X: u32 = 1;
pub(crate) const PF_W: u32 = 2;
pub(crate) const PF_R: u32 = 4;
const NT_GNU_BUILD_ID: u32 = 3;

pub(crate) const DT_NULL: u64 = 0;
pub(crate) const DT_NEEDED: u64 = 1;
const DT_HASH: u64 = 4;
pub(crate) const DT_STRTAB: u64 = 5;
pub(crate) const DT_SYMTAB: u64 = 6;
pub(crate) const DT_RELA: u64 = 7;
pub(crate) const DT_RELASZ: u64 = 8;
pub(crate) const DT_RELAENT: u64 = 9;
pub(crate) const DT_STRSZ: u64 = 10;
pub(crate) const DT_SYMENT: u64 = 11;
pub(crate) const DT_SONAME: u64 = 14;
const DT_DEBUG: u64 = 21;
const DT_INIT_ARRAY: u64 = 25;
const DT_INIT_ARRAYSZ: u64 = 27;
pub(crate) const DT_FLAGS: u64 = 30;
pub(crate) const DT_RELACOUNT: u64 = 0x6FFF_FFF9;
pub(crate) const DT_FLAGS_1: u64 = 0x6FFF_FFFB;
pub(crate) const DF_BIND_NOW: u64 = 0x8;
pub(crate) const DF_STATIC_TLS: u64 = 0x10;
pub(crate) const DF_1_NOW: u64 = 0x1;
/// `DF_1_NOW | DF_1_PIE`.
const DF_1: u64 = DF_1_NOW | 0x0800_0000;
/// The base dynamic section's entries (excluding extra native `DT_NEEDED` and `DT_INIT_ARRAY`).
const DYN_COUNT: u64 = 16;
/// Static-PIE dynamic section's entries (excluding optional `DT_INIT_ARRAY`/`DT_INIT_ARRAYSZ`):
/// `DT_RELA`, `DT_RELASZ`, `DT_RELAENT`, `DT_RELACOUNT`, `DT_FLAGS`, `DT_FLAGS_1`, `DT_NULL`.
const DYN_COUNT_STATIC_PIE: u64 = 7;

pub(crate) const R_AARCH64_ABS64: u64 = 257;
pub(crate) const R_AARCH64_GLOB_DAT: u64 = 1025;
pub(crate) const R_AARCH64_RELATIVE: u64 = 1027;
const R_AARCH64_TLS_TPREL64: u64 = 1030;
const R_AARCH64_TLSDESC: u64 = 1031;

/// System V AMD64 (`x86_64`) ELF64 relocation codes (`<elf.h>`).
pub const R_X86_64_64: u64 = 1;
pub const R_X86_64_PC32: u64 = 2;
pub const R_X86_64_PLT32: u64 = 4;
pub const R_X86_64_GLOB_DAT: u64 = 6;
pub const R_X86_64_JUMP_SLOT: u64 = 7;
pub const R_X86_64_RELATIVE: u64 = 8;
pub const R_X86_64_GOTPCREL: u64 = 9;
pub const R_X86_64_TPOFF64: u64 = 18;
pub const R_X86_64_TLSDESC: u64 = 36;

pub(crate) const STB_GLOBAL: u8 = 1;
pub(crate) const STB_WEAK: u8 = 2;
pub(crate) const STT_NOTYPE: u8 = 0;
pub(crate) const STT_OBJECT: u8 = 1;
pub(crate) const STT_FUNC: u8 = 2;
const GLOBAL_FUNC: u8 = (STB_GLOBAL << 4) | STT_FUNC;

pub(crate) const SHDR: u64 = 64;
pub(crate) const SYM: u64 = 24;
pub(crate) const RELA: u64 = 24;
const RELA_BYTES: usize = core::mem::size_of::<[u64; 3]>();
const RELA_BLOCK: usize = 512;
const STATIC_PIE_DESC_LEN: usize = start::STATIC_PIE_DESC_MAGIC.len() * 8;
const SHN_LORESERVE: u64 = 0xff00;
pub(crate) const SHT_PROGBITS: u32 = 1;
pub(crate) const SHT_STRTAB: u32 = 3;
pub(crate) const SHF_WRITE: u64 = 0x1;
pub(crate) const SHF_ALLOC: u64 = 0x2;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const SHSTRTAB: &[u8] = b"\0.comment\0.shstrtab\0";
const SHSTR_COMMENT_OFF: u32 = 1;
const SHSTR_SHSTRTAB_OFF: u32 = 10;

/// One resolved symbol exported by an ELF `ET_DYN` shared library (unprefixed C name, sorted & unique).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ElfExport<'n> {
    pub name: &'n str,
    pub at: u64,
    pub is_func: bool,
}

enum ElfKind<'e> {
    Executable(ElfLinkMode),
    Dylib {
        soname: &'e str,
        exports: &'e [ElfExport<'e>],
    },
}

/// System V ELF hash (`DT_HASH`).
fn elf_sysv_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 0;
    for &b in name {
        h = (h << 4).wrapping_add(u32::from(b));
        let g = h & 0xF000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

pub(crate) fn sym(out: &mut Vec<u8>, name: u32, info: u8, shndx: u16, value: u64) using alloc: Alloc<'_> {
    bytes::u32(out, name);
    bytes::u8(out, info);
    bytes::u8(out, 0); // STV_DEFAULT
    bytes::u16(out, shndx);
    bytes::u64(out, value);
    bytes::u64(out, 0); // st_size unknown
}

/// One Elf64_Rela. Preserve the addend's bits for both signed offsets and addresses.
pub(crate) fn rela(at: u64, info: u64, addend: u64) -> [u8; RELA_BYTES] {
    let mut row = [0u8; RELA_BYTES];
    for (word, value) in row.chunks_exact_mut(8).zip([at, info, addend]) {
        word.copy_from_slice(&value.to_le_bytes());
    }
    row
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Shdr {
    pub name: u32,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entsize: u64,
}

impl Shdr {
    pub(crate) fn write(&self, out: &mut Vec<u8>) using alloc: Alloc<'_> {
        bytes::u32(out, self.name);
        bytes::u32(out, self.kind);
        bytes::u64(out, self.flags);
        bytes::u64(out, self.addr);
        bytes::u64(out, self.offset);
        bytes::u64(out, self.size);
        bytes::u32(out, self.link);
        bytes::u32(out, self.info);
        bytes::u64(out, self.align);
        bytes::u64(out, self.entsize);
    }
}

pub(crate) const LIBC: &str = "libc.so.6";
pub(crate) const LIBM: &str = "libm.so.6";
pub(crate) const LIBGCC_S: &str = "libgcc_s.so.1";
const ID_DOMAIN: &str = "blaze-export elf build id 1";

/// The layout plan an AArch64 ELF file with no native image needs: the dynamic section heads the const region.
pub fn plan() -> Plan {
    plan_for_arch(ElfArch::Aarch64, None, false)
}

/// The layout plan an x86-64 ELF file with no native image needs.
pub fn plan_x86_64() -> Plan {
    plan_for_arch(ElfArch::X86_64, None, false)
}

/// The layout plan for an AArch64 ELF file with an optional merged native image.
pub fn plan_for(native_libraries: Option<&[String]>, has_inits: bool) -> Plan {
    plan_for_arch(ElfArch::Aarch64, native_libraries, has_inits)
}

/// The layout plan for an ELF file of `arch` with an optional merged native image: reserves room
/// at the head of the const region for every `DT_NEEDED` soname and optional `DT_INIT_ARRAY` /
/// `DT_INIT_ARRAYSZ` (default [`ElfLinkMode::DynamicGlibc`]).
pub fn plan_for_arch(arch: ElfArch, native_libraries: Option<&[String]>, has_inits: bool) -> Plan {
    plan_for_arch_with_mode(arch, ElfLinkMode::DynamicGlibc, native_libraries, has_inits)
}

/// The layout plan for an ELF file of `arch` under link mode `mode`.
pub fn plan_for_arch_with_mode(
    arch: ElfArch,
    mode: ElfLinkMode,
    native_libraries: Option<&[String]>,
    has_inits: bool,
) -> Plan {
    let init_entries = if has_inits { 2u64 } else { 0u64 };
    let dyn_count = match mode {
        ElfLinkMode::DynamicGlibc => {
            let extra_libs = native_libraries.map_or(0, |libs| libs.iter().fold(0u64, |n, _| n.saturating_add(1)));
            DYN_COUNT + extra_libs + init_entries
        }
        ElfLinkMode::StaticPie => DYN_COUNT_STATIC_PIE + init_entries,
    };
    Plan { page: arch.page(), text_at: TEXT_AT, const_head: dyn_count * 16 }
}

/// Computes the thread-pointer-relative byte offset of Rust's 8-byte `ROOT` pointer for `arch`:
///
/// - AArch64 (ELF TLS Variant I): positive offset `align + up(c_memsz, 8)` from `tpidr_el0`
///   (`+16` without native C TLS).
/// - x86-64 (ELF TLS Variant II): negative offset from `%fs:0`: the static TLS block occupies
///   `[tp - align_up(total_memsz, align), tp)` where `ROOT` sits at `up(c_memsz, 8)` within it
///   (`-16` without native C TLS).
#[cfg(feature = "native")]
pub(crate) fn tls_root_offset_for(arch: ElfArch, natives: Option<&Image<'_>>) -> Result<u64, MergeError> {
    let (c_memsz, align) = match natives {
        None => (0u64, TLS_ROOT_ALIGN),
        Some(image) => {
            let Some(tdata) = image.region(Region::ThreadData) else {
                return Err(MergeError::NoRegion { region: Region::ThreadData });
            };
            let Some(tbss) = image.region(Region::ThreadZero) else {
                return Err(MergeError::NoRegion { region: Region::ThreadZero });
            };
            let tls_at = if tdata.len > 0 { tdata.at } else { tbss.at };
            let data_end = tls_at.checked_add(tdata.len)
                .ok_or(MergeError::Shape { what: "ThreadData end overflows", at: tls_at })?;
            let tls_end = if tbss.len > 0 {
                if tbss.at < data_end {
                    return Err(MergeError::Shape { what: "ThreadZero overlaps or precedes ThreadData", at: tbss.at });
                }
                tbss.at.checked_add(tbss.len)
                    .ok_or(MergeError::Shape { what: "ThreadZero end overflows", at: tbss.at })?
            } else {
                data_end
            };
            let c_memsz = tls_end - tls_at;
            if c_memsz == 0 {
                (0u64, TLS_ROOT_ALIGN)
            } else {
                let log2 = tdata.align_log2.max(tbss.align_log2);
                if log2 > 16 {
                    return Err(MergeError::TooLarge { what: "a TLS alignment past a 64 KiB page", len: u64::from(log2) });
                }
                (c_memsz, (1u64 << log2).max(TLS_ROOT_ALIGN))
            }
        }
    };
    // The ELF writer limits the complete mapped image to 4 GiB. Bound the
    // template before rounding it and appending ROOT for either TLS variant.
    if c_memsz > 1 << 32 {
        return Err(MergeError::TooLarge { what: "native TLS template", len: c_memsz });
    }
    let overflow = MergeError::TooLarge { what: "native TLS root", len: c_memsz };
    let root = aligned(c_memsz, 8).ok_or(overflow)?;
    match arch {
        ElfArch::Aarch64 => align.checked_add(root).ok_or(overflow),
        ElfArch::X86_64 => {
            let total = root.checked_add(TLS_ROOT_MEMSZ)
                .and_then(|n| aligned(n, align)).ok_or(overflow)?;
            Ok(root.wrapping_sub(total)) // Negative TP displacement in two's complement.
        }
    }
}

#[cfg(not(feature = "native"))]
pub(crate) fn tls_root_offset_without_native(arch: ElfArch) -> u64 {
    match arch {
        ElfArch::Aarch64 => TLS_ROOT_ALIGN,
        ElfArch::X86_64 => 0u64.wrapping_sub(TLS_ROOT_MEMSZ) & !(TLS_ROOT_ALIGN - 1),
    }
}

fn u32_of(n: usize, what: &'static str) -> Result<u32, ExportError> {
    u32::try_from(n).map_err(|cause| ExportError::Integer { cause, what, len: usize_to_u64(n) })
}

pub(crate) fn phdr(out: &mut Vec<u8>, kind: u32, flags: u32, offset: u64, vaddr: u64, filesz: u64, memsz: u64, align: u64) using alloc: Alloc<'_> {
    bytes::u32(out, kind);
    bytes::u32(out, flags);
    bytes::u64(out, offset);
    bytes::u64(out, vaddr);
    bytes::u64(out, vaddr); // p_paddr
    bytes::u64(out, filesz);
    bytes::u64(out, memsz);
    bytes::u64(out, align);
}

#[derive(Clone, Copy)]
struct TlsPhdr {
    offset: u64,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
    align: u64,
}

/// First file offset at or after `base` congruent to the TLS mapping.
#[cfg(feature = "native")]
pub(crate) fn tls_file_offset(base: u64, addr: u64, align: u64) -> Option<u64> {
    if !align.is_power_of_two() {
        return None;
    }
    base.checked_add(addr.wrapping_sub(base) & (align - 1))
}

// A copied template is aligned relative to its metadata load. The file and VM
// bases can differ by a page after BSS, so align both to the template as well.
#[cfg(feature = "native")]
fn meta_bases(file: u64, addr: u64, page: u64, tls_align: u64) -> Result<(u64, u64), ExportError> {
    if !tls_align.is_power_of_two() || tls_align > 1 << 16 {
        return Err(ExportError::TooLarge { what: "invalid native TLS alignment", len: tls_align });
    }
    let align = page.max(tls_align);
    Ok((up(file, align)?, up(addr, align)?))
}

/// Writes `laid` as an AArch64 ELF executable into `out` (its contents replaced). `seed` joins the
/// content in the build id (the profile's digest, or zeros). Returns the build id.
pub fn write(laid: &Laid<'_, '_>, eh: &EhSections, seed: &[u8; 32], out: &mut Vec<u8>) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_for(ElfArch::Aarch64, laid, eh, seed, out)
}

/// Writes `laid` as an ELF executable of architecture `arch` into `out`.
pub fn write_for(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    let mut times = ExportLinkTimes::default();
    write_image_par(arch, laid, None, eh, None, DEFAULT_PRODUCER, ElfKind::Executable(ElfLinkMode::DynamicGlibc), seed, out, &SequentialExportRunner, &mut times)
}

/// [`write`] with an optional merged native C image ([`MergedElf`]): its `r-x` and `rw-` loads
/// follow the program's loads, its `DT_NEEDED` sonames follow `libc.so.6`, its `Inits` become
/// `DT_INIT_ARRAY`/`DT_INIT_ARRAYSZ`, its relocations join `.rela.dyn`, and its C TLS template
/// coexists with Rust `Space::Tls` in the executable's single `PT_TLS`.
#[cfg(feature = "native")]
pub fn write_native(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    let mut times = ExportLinkTimes::default();
    write_native_par(laid, eh, native, seed, out, &SequentialExportRunner, &mut times)
}

/// Parallel [`write_native`]: pre-allocates `out` to exact final length, copies `__text` in
/// parallel via `runner`, and records sub-phase durations into `times` (bit-for-bit identical to
/// [`write_native`], Rule 25).
#[cfg(feature = "native")]
pub fn write_native_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_native_with_producer_par(laid, eh, native, DEFAULT_PRODUCER, seed, out, runner, times)
}

/// Parallel [`write_native_par`] with an explicit compiler provenance string (`.comment`) for AArch64.
#[cfg(feature = "native")]
pub fn write_native_with_producer_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    producer: &str,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_native_with_producer_for_par(ElfArch::Aarch64, laid, eh, native, producer, seed, out, runner, times)
}

/// Writes `laid` as an ELF executable of architecture `arch` into `out` under link mode `mode`.
pub fn write_for_with_mode(
    arch: ElfArch,
    mode: ElfLinkMode,
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    let mut times = ExportLinkTimes::default();
    write_image_par(
        arch,
        laid,
        None,
        eh,
        None,
        DEFAULT_PRODUCER,
        ElfKind::Executable(mode),
        seed,
        out,
        &SequentialExportRunner,
        &mut times,
    )
}

/// Parallel [`write_native_par`] for architecture `arch` with an explicit compiler provenance string.
#[cfg(feature = "native")]
pub fn write_native_with_producer_for_par<R: ExportRunner>(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    producer: &str,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_image_par(
        arch,
        laid,
        None,
        eh,
        native,
        producer,
        ElfKind::Executable(ElfLinkMode::DynamicGlibc),
        seed,
        out,
        runner,
        times,
    )
}

pub(crate) fn write_native_with_producer_for_direct_par_into_sink<R: ExportRunner, S: EmitSink>(
    arch: ElfArch,
    mode: ElfLinkMode,
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    eh: &EhSections,
    debug_line_bytes: &[u8],
    native: Option<&MergedElf<'_>>,
    producer: &str,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
    plant: impl Planted<Plant>,
) -> Result<Result<([u8; 16], u64), ExportError>, S::Error> using alloc: Alloc<'_> {
    write_image_par_into_sink(
        arch, laid, Some((members, text_plan)), eh, debug_line_bytes, native, producer,
        ElfKind::Executable(mode), seed, sink, runner, times, plant,
    )
}

/// Parallel AArch64 ELF `ET_DYN` shared library writer (`.so`).
pub fn write_dylib_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    soname: &str,
    exports: &[ElfExport<'_>],
    producer: &str,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_dylib_for_par(ElfArch::Aarch64, laid, eh, native, soname, exports, producer, seed, out, runner, times)
}

/// Parallel ELF `ET_DYN` shared library writer (`.so`) for architecture `arch`: `e_entry = 0`, no
/// `PT_INTERP`, `DT_SONAME = soname`, `DT_FLAGS_1 = DF_1_NOW` (no `DF_1_PIE`), `.dynsym` +
/// `DT_HASH` exporting every symbol in `exports`, and `.comment` carrying `producer`.
pub fn write_dylib_for_par<R: ExportRunner>(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    soname: &str,
    exports: &[ElfExport<'_>],
    producer: &str,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_image_par(
        arch,
        laid,
        None,
        eh,
        native,
        producer,
        ElfKind::Dylib { soname, exports },
        seed,
        out,
        runner,
        times,
    )
}

/// Direct-write variant of [`write_dylib_for_par`] (`mold`-style).
pub(crate) fn write_dylib_for_direct_par<R: ExportRunner>(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    soname: &str,
    exports: &[ElfExport<'_>],
    producer: &str,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_image_par(
        arch,
        laid,
        Some((members, text_plan)),
        eh,
        native,
        producer,
        ElfKind::Dylib { soname, exports },
        seed,
        out,
        runner,
        times,
    )
}

fn write_image_par<R: ExportRunner>(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    text_emit: Option<(&[Member<'_>], &TextEmitPlan<'_>)>,
    eh: &EhSections,
    native: Option<&MergedElf<'_>>,
    producer: &str,
    kind: ElfKind<'_>,
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    let mut sink = ContiguousSink(VecImageSink::new(out, alloc));
    match write_image_par_into_sink(arch, laid, text_emit, eh, &[], native, producer, kind, seed, &mut sink, runner, times, NoPlant) {
        Ok(image) => image.map(|(id, _)| id),
        Err(never) => match never {},
    }
}

fn write_image_par_into_sink<R: ExportRunner, S: EmitSink>(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    text_emit: Option<(&[Member<'_>], &TextEmitPlan<'_>)>,
    eh: &EhSections,
    debug_line_bytes: &[u8],
    native: Option<&MergedElf<'_>>,
    producer: &str,
    kind: ElfKind<'_>,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
    plant: impl Planted<Plant>,
) -> Result<Result<([u8; 16], u64), ExportError>, S::Error> using alloc: Alloc<'_> {
    match plan_and_write_image_par(arch, laid, text_emit, eh, debug_line_bytes, native, producer, kind, seed, sink, runner, times, plant) {
        Ok(image) => image,
        Err(error) => Ok(Err(error)),
    }
}

fn plan_and_write_image_par<R: ExportRunner, S: EmitSink>(
    arch: ElfArch,
    laid: &Laid<'_, '_>,
    text_emit: Option<(&[Member<'_>], &TextEmitPlan<'_>)>,
    eh: &EhSections,
    debug_line_bytes: &[u8],
    native: Option<&MergedElf<'_>>,
    producer: &str,
    kind: ElfKind<'_>,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
    plant: impl Planted<Plant>,
) -> Result<Result<Result<([u8; 16], u64), ExportError>, S::Error>, ExportError> using alloc: Alloc<'_> {
    let page = arch.page();
    let interp = arch.interp();
    let reloc_arch = if arch == ElfArch::X86_64 && plant.has(Plant::WrongElfRelocArch) {
        ElfArch::Aarch64
    } else {
        arch
    };
    let rel_relative = reloc_arch.rel_relative();
    let rel_glob_dat = reloc_arch.rel_glob_dat();
    let rel_abs64 = reloc_arch.rel_abs64();
    #[cfg(feature = "native")]
    let rel_tls_tprel = reloc_arch.rel_tls_tprel();
    #[cfg(feature = "native")]
    let rel_tlsdesc = reloc_arch.rel_tlsdesc();
    let t_write = runner.now_ns();
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" });
    }
    let is_dylib = matches!(kind, ElfKind::Dylib { .. });
    #[cfg(not(feature = "native"))]
    let _ = native;
    let is_static_pie = matches!(kind, ElfKind::Executable(ElfLinkMode::StaticPie));
    let has_interp = matches!(kind, ElfKind::Executable(ElfLinkMode::DynamicGlibc));
    let bad_range = ExportError::TooLarge { what: "ELF mapped range", len: laid.end };
    if laid.end > 1 << 32 || laid.page != page || laid.text_at != TEXT_AT
        || laid.const_at % page != 0 || laid.data_at % page != 0 || laid.end % page != 0
        || laid.const_at > laid.data_at || laid.data_at > laid.end
        || laid.text_at.checked_add(laid.text_len_bytes()).map_or(true, |end| end > eh.end())
        || eh.end() > laid.const_at || eh.platform != arch.platform() || !eh.unwind_info.is_empty()
        || laid.text_end().checked_add(laid.tables_room).and_then(|n| aligned(n, page)) != Some(laid.const_at)
        || usize_to_u64(laid.konst.len()) > laid.data_at - laid.const_at
        || aligned(laid.const_end(), page) != Some(laid.data_at)
        || usize_to_u64(laid.data.len()) > laid.end - laid.data_at
        || (!is_dylib && (!(laid.text_at..laid.text_end()).contains(&laid.entry)
            || (arch == ElfArch::Aarch64 && (laid.entry % 4 != 0 || laid.text_end() - laid.entry < 4))))
    {
        return Err(bad_range);
    }
    let mut previous_end = laid.text_end();
    for (at, len) in [
        (eh.eh_frame_at, eh.eh_frame.len()), (eh.except_tab_at, eh.except_tab.len()),
        (eh.unwind_info_at, eh.unwind_info.len()), (eh.eh_frame_hdr_at, eh.eh_frame_hdr.len()),
    ] {
        if len != 0 {
            if at < previous_end || at % 4 != 0 {
                return Err(bad_range);
            }
            previous_end = at.checked_add(usize_to_u64(len)).ok_or(bad_range)?;
        }
    }
    // Layout emits custom sections in name order independently in each load.
    let mut ro_end = laid.regular_const_end;
    let mut rw_end = laid.regular_data_end;
    for s in laid.placed_sections.iter() {
        let (cursor, start, limit) = if s.writable {
            (&mut rw_end, laid.data_at, laid.data_end())
        } else {
            (&mut ro_end, laid.const_at, laid.const_end())
        };
        if !s.align.is_power_of_two() || s.at % u64::from(s.align) != 0
            || s.at < start || s.at < *cursor || s.at.checked_add(s.len).map_or(true, |end| end > limit)
        {
            return Err(bad_range);
        }
        *cursor = s.at + s.len;
    }
    let exports: &[ElfExport<'_>] = match kind {
        ElfKind::Executable(_) => &[],
        ElfKind::Dylib { exports, soname } => {
            if soname.as_bytes().contains(&0) || exports.iter().any(|exp| exp.name.as_bytes().contains(&0)) {
                return Err(ExportError::InvalidExportName { what: "ELF shared object or export name" });
            }
            exports
        }
    };
    // Program imports defined by the native image — or ELF linker-synthesized symbols such as
    // `__dso_handle` (vaddr 0) and `__start_<sec>`/`__stop_<sec>` (`linkme` distributed slices) —
    // become `R_AARCH64_RELATIVE` / `R_X86_64_RELATIVE` and leave `.dynsym`.
    let direct = |_import: u32, imp_idx: usize| -> Option<u64> {
        #[cfg(feature = "native")]
        if let Some(at) = native.and_then(|m| {
            let Ok(i) = m.direct.binary_search_by_key(&_import, |&(row, _)| row) else { return None };
            m.direct.get(i).map(|&(_, at)| at)
        }) {
            return Some(at);
        }
        laid.imports.get(imp_idx)
            .and_then(|imp| laid.resolve_synthetic(arch.platform(), is_dylib, imp.name))
    };
    let mut kept = LinearGuard::new(Vec::<u32>::try_with_capacity(laid.imports.len())
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    let mut row_of = LinearGuard::new(Vec::<u32>::try_with_capacity(laid.imports.len())
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    let mut direct_of = LinearGuard::new(Vec::<Option<u64>>::try_with_capacity(laid.imports.len())
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    for k in 0..laid.imports.len() {
        row_of.push(u32_of(kept.len(), "an ELF import index")?);
        let idx = u32_of(k, "a program import index")?;
        let d = direct(idx, k);
        direct_of.push(d);
        if d.is_none() {
            kept.push(idx);
        }
    }
    if is_static_pie {
        if let Some(&idx) = kept.first() {
            let imp_idx = usize::try_from(idx)
                .map_err(|cause| ExportError::Integer { cause, what: "a program import index", len: u64::from(idx) })?;
            let Some(import) = laid.imports.get(imp_idx) else {
                return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(idx) });
            };
            return Err(ExportError::static_pie_unresolved(import.symbol, import.name.as_bytes()));
        }
        #[cfg(feature = "native")]
        if let Some(m) = native {
            if let Some(lib) = m.libraries.first() {
                return Err(ExportError::static_pie_dynamic_library(lib.as_str().as_bytes()));
            }
            if let Some(imp) = m.imports.first() {
                let sym = match core::str::from_utf8(imp.name) {
                    Ok(name) => Symbol::of_name(name),
                    Err(err) => {
                        let _valid = err.valid_up_to();
                        Symbol::of_name("")
                    }
                };
                return Err(ExportError::static_pie_unresolved(sym, imp.name));
            }
            if let Some(other) = m.other.first() {
                return Err(ExportError::StaticPieUnsupportedReloc { at: other.at });
            }
        }
    }

    let has_data = !laid.data.is_empty() || laid.zero_len > 0;
    let konst_len = u64_of(laid.konst.len(), "the const region")?;
    let data_len = u64_of(laid.data.len(), "the data region")?;
    let const_mem = up(konst_len, page)?;
    let mut file_end = laid.const_at + const_mem;
    if !laid.data.is_empty() {
        file_end = laid.data_at + up(data_len, page)?;
    }
    #[cfg(feature = "native")]
    let mut vm_end = laid.end;
    #[cfg(not(feature = "native"))]
    let vm_end = laid.end;
    #[cfg(feature = "native")]
    let mut native_file = 0u64;
    #[cfg(feature = "native")]
    let mut native_code_len = 0u64;
    #[cfg(feature = "native")]
    let mut native_data_filesz = 0u64;
    #[cfg(feature = "native")]
    if let Some(m) = native {
        if m.end > 1 << 32 || m.text_at != laid.end || m.data_at % page != 0 || m.end % page != 0
            || m.text_at > m.data_at || m.data_at > m.file_end || m.file_end > m.end
            || m.file_end - m.text_at != usize_to_u64(m.bytes.len())
        {
            return Err(ExportError::TooLarge { what: "ELF native load range", len: m.end });
        }
        native_file = up(file_end, page)?;
        // Keep initialized TLS in its original load even when BSS removed
        // whole pages from the file. Its pointers may have loader relocations.
        if let Some(t) = m.tls {
            if t.filesz != 0 && t.align > page {
                native_file = tls_file_offset(native_file, m.text_at, t.align).ok_or(bad_range)?;
            }
        }
        native_code_len = m.data_at - m.text_at;
        native_data_filesz = m.file_end.saturating_sub(m.data_at);
        let native_end = native_file.checked_add(native_code_len)
            .and_then(|n| n.checked_add(native_data_filesz)).ok_or(bad_range)?;
        file_end = up(native_end, page)?;
        vm_end = m.end;
    }
    #[cfg(feature = "native")]
    let (meta_off, meta_at) = meta_bases(file_end, vm_end, page, native.and_then(|m| m.tls).map_or(1, |t| t.align))?;
    #[cfg(not(feature = "native"))]
    let (meta_off, meta_at) = (file_end, vm_end);

    // The meta load: in `DynamicGlibc` / `Dylib`, `.dynsym`, `.dynstr`, SysV `DT_HASH`, `.rela.dyn`,
    // and optional aligned `.tdata`; in `StaticPie`, ONLY `.rela.dyn` (`R_*_RELATIVE` entries) and
    // optional aligned `.tdata` (zero dynamic symbol/string/hash tables).
    let mut meta = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    #[cfg(feature = "native")]
    let mut extra_needed = LinearGuard::new(Vec::<u32>::new(), move |v| v.drop_with(alloc));
    #[cfg(not(feature = "native"))]
    let extra_needed: &[u32] = &[];
    let mut dynsym_at = 0u64;
    let mut dynstr_at = 0u64;
    let mut dynstr_len = 0u64;
    let mut hash_at = 0u64;
    let mut needed_libc = 0u32;
    let mut needed_libm = 0u32;
    let mut needed_libgcc_s = 0u32;
    let mut soname_at = None;
    #[cfg(feature = "native")]
    let native_sym_base = 1u64 + u64_of(kept.len(), "ELF symbol count")?;
    if !is_static_pie {
        dynsym_at = 0;
        meta.resize(usize_of(SYM, "ELF null symbol")?, 0);
        let mut dynstr = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
        dynstr.push(0);
        needed_libc = u32_of(dynstr.len(), "DT_STRTAB offset")?;
        dynstr.extend_from_slice(LIBC.as_bytes());
        dynstr.push(0);
        needed_libm = u32_of(dynstr.len(), "DT_STRTAB offset")?;
        dynstr.extend_from_slice(LIBM.as_bytes());
        dynstr.push(0);
        needed_libgcc_s = u32_of(dynstr.len(), "DT_STRTAB offset")?;
        dynstr.extend_from_slice(LIBGCC_S.as_bytes());
        dynstr.push(0);
        soname_at = match kind {
            ElfKind::Executable(_) => None,
            ElfKind::Dylib { soname, .. } => {
                let off = u32_of(dynstr.len(), "DT_STRTAB offset")?;
                dynstr.extend_from_slice(soname.as_bytes());
                dynstr.push(0);
                Some(off)
            }
        };
        #[cfg(feature = "native")]
        if let Some(m) = native {
            for lib in m.libraries.iter() {
                if lib.as_str().as_bytes().contains(&0) {
                    return Err(ExportError::InvalidExportName { what: "ELF dependency name" });
                }
                extra_needed.push(u32_of(dynstr.len(), "DT_STRTAB offset")?);
                dynstr.extend_from_slice(lib.as_str().as_bytes());
                dynstr.push(0);
            }
        }
        for &idx in kept.iter() {
            let imp_idx = usize::try_from(idx).map_err(|cause| ExportError::Integer { cause, what: "a program import index", len: u64::from(idx) })?;
            let Some(import) = laid.imports.get(imp_idx) else {
                return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(idx) });
            };
            // `Elf64_Sym`: st_name, st_info, st_other, st_shndx (SHN_UNDEF), st_value, st_size.
            if import.name.as_bytes().contains(&0) {
                return Err(ExportError::InvalidExportName { what: "ELF import name" });
            }
            let info = if import.weak { (STB_WEAK << 4) | STT_NOTYPE } else { GLOBAL_FUNC };
            sym(&mut meta, u32_of(dynstr.len(), "DT_STRTAB offset")?, info, 0, 0);
            dynstr.extend_from_slice(import.name.as_bytes());
            dynstr.push(0);
        }
        #[cfg(feature = "native")]
        if let Some(m) = native {
            for imp in m.imports.iter() {
                if imp.name.contains(&0) {
                    return Err(ExportError::InvalidExportName { what: "ELF native import name" });
                }
                let bind = if imp.weak { STB_WEAK } else { STB_GLOBAL };
                sym(&mut meta, u32_of(dynstr.len(), "DT_STRTAB offset")?, (bind << 4) | STT_NOTYPE, 0, 0);
                dynstr.extend_from_slice(imp.name);
                dynstr.push(0);
            }
        }
        #[cfg(feature = "native")]
        let export_sym_base = 1usize + kept.len() + native.map_or(0, |m| m.imports.len());
        #[cfg(not(feature = "native"))]
        let export_sym_base = 1usize + kept.len();
        for exp in exports {
            let sym_kind = if exp.is_func { STT_FUNC } else { STT_OBJECT };
            sym(&mut meta, u32_of(dynstr.len(), "DT_STRTAB offset")?, (STB_GLOBAL << 4) | sym_kind, 1, exp.at);
            dynstr.extend_from_slice(exp.name.as_bytes());
            dynstr.push(0);
        }
        dynstr_at = u64_of(meta.len(), "meta offset")?;
        dynstr_len = u64_of(dynstr.len(), "DT_STRSZ")?;
        meta.extend_from_slice(&dynstr);
        bytes::pad(&mut meta, 8, bad_range,
            |cause| ExportError::Allocation { what: "ELF metadata padding", cause })?;
        hash_at = u64_of(meta.len(), "meta offset")?;
        let total_syms = export_sym_base.checked_add(exports.len()).ok_or(bad_range)?;
        let nbucket = u32_of(exports.len().max(1), "DT_HASH nbucket")?;
        let nsyms = u32_of(total_syms, "DT_HASH nchain")?;
        let mut buckets = LinearGuard::new(Vec::<u32>::try_from_elem(0, usize_of(u64::from(nbucket), "DT_HASH nbucket")?)
            .map_err(|cause| ExportError::Allocation { what: "DT_HASH buckets", cause })?, move |v| v.drop_with(alloc));
        let mut chains = LinearGuard::new(Vec::<u32>::try_from_elem(0, total_syms)
            .map_err(|cause| ExportError::Allocation { what: "DT_HASH chains", cause })?, move |v| v.drop_with(alloc));
        for (idx, exp) in exports.iter().enumerate() {
            let sym_idx = export_sym_base + idx; // below total_syms
            let sym_idx_u32 = u32_of(sym_idx, "DT_HASH symbol index")?;
            let b = usize_of(u64::from(elf_sysv_hash(exp.name.as_bytes()) % nbucket), "DT_HASH bucket")?;
            let bucket = buckets.get_mut(b).ok_or(bad_range)?;
            *chains.get_mut(sym_idx).ok_or(bad_range)? = *bucket;
            *bucket = sym_idx_u32;
        }
        bytes::u32(&mut meta, nbucket);
        bytes::u32(&mut meta, nsyms);
        for &b in buckets.iter() {
            bytes::u32(&mut meta, b);
        }
        for &c in chains.iter() {
            bytes::u32(&mut meta, c);
        }
        bytes::pad(&mut meta, 8, bad_range,
            |cause| ExportError::Allocation { what: "ELF metadata padding", cause })?;
    }
    let rela_at = u64_of(meta.len(), "meta offset")?;
    let got_at = laid.got_at;
    let got_end = u64_of(laid.imports.len(), "program GOT length")?.checked_mul(8)
        .and_then(|len| got_at.checked_add(len)).ok_or(bad_range)?;
    let const_end = laid.const_at + konst_len;
    if got_at % 8 != 0 || got_at < laid.const_at || got_end > const_end {
        return Err(bad_range);
    }
    let prog_fixups = laid.fixups.as_slice();
    let data_at = laid.data_at;
    let data_end = laid.data_end();
    let program_end = laid.end;
    let direct_of_slice = direct_of.as_slice();
    let row_of_slice = row_of.as_slice();
    #[cfg(feature = "native")]
    let native_rel_len = native.map_or(0, |m| m.relative.len());
    #[cfg(not(feature = "native"))]
    let native_rel_len = 0;
    #[cfg(feature = "native")]
    let native_other_len = native.map_or(0, |m| m.other.len());
    #[cfg(not(feature = "native"))]
    let native_other_len = 0;
    // Parallel 2-pass `.rela.dyn` emission: count relative & bind fixups per block, pre-size `meta`
    // once, then write 24-byte `Elf64_Rela` entries into disjoint slices in parallel via `runner`.
    let num_fblocks = prog_fixups.len() / RELA_BLOCK + usize::from(prog_fixups.len() % RELA_BLOCK != 0);
    let mut block_counts = LinearGuard::new(Vec::<Result<(usize, usize), ExportError>>::try_from_elem(
        Err(ExportError::IncompleteWorker { what: "ELF relocation count" }), num_fblocks,
    ).map_err(|cause| ExportError::Allocation { what: "ELF relocation counts", cause })?, move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(block_counts.as_mut_slice(), 1, |start_b, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            *slot = (|| -> Result<(usize, usize), ExportError> {
                let b = start_b.checked_add(k).ok_or(bad_range)?;
                let lo = b.checked_mul(RELA_BLOCK).ok_or(bad_range)?;
                let hi = lo.saturating_add(RELA_BLOCK).min(prog_fixups.len());
                let mut rel_c = 0usize;
                let mut bind_c = 0usize;
                let slice = prog_fixups.get(lo..hi).ok_or(bad_range)?;
                for (i, f) in slice.iter().enumerate() {
                    let in_const = f.at >= got_at && f.at.checked_add(8).map_or(false, |end| end <= const_end);
                    let in_data = f.at >= data_at && f.at.checked_add(8).map_or(false, |end| end <= data_end);
                    if (!in_const && !in_data) || f.at % 8 != 0
                        || (lo + i).checked_sub(1).and_then(|k| prog_fixups.get(k)).map_or(false, |p| p.at >= f.at)
                    {
                        return Err(ExportError::TooLarge { what: "ELF relocation site", len: f.at });
                    }
                    match f.to {
                        FixTo::Rebase { target } => {
                            if target > program_end {
                                return Err(ExportError::TooLarge { what: "ELF relocation target", len: target });
                            }
                            rel_c += 1;
                        }
                        FixTo::Bind { import } => {
                            let idx = usize::try_from(import).map_err(|cause| ExportError::Integer { cause,
                                what: "a program import index",
                                len: u64::from(import),
                            })?;
                            if direct_of_slice.get(idx).ok_or(ExportError::TooLarge {
                                what: "a program import index", len: u64::from(import),
                            })?.is_some() {
                                rel_c += 1;
                            } else {
                                bind_c += 1;
                            }
                        }
                    }
                }
                Ok((rel_c, bind_c))
            })();
        }
    }).map_err(|error| ExportError::Runner { what: "ELF relocation count", error })?;
    // Every program fixup produces exactly one relative or bind row. Bound both
    // prefix sums and the native rows before multiplying any count by the stride.
    let rela_start_usize = meta.len();
    let rela_end = prog_fixups.len().checked_add(native_rel_len)
        .and_then(|n| n.checked_add(native_other_len))
        .and_then(|n| n.checked_mul(RELA_BYTES))
        .and_then(|n| n.checked_add(rela_start_usize))
        .filter(|&n| isize::try_from(n).is_ok())
        .ok_or(ExportError::TooLarge { what: "ELF relocation table", len: u64::MAX })?;
    let mut rel_splits = LinearGuard::new(Vec::<usize>::try_with_capacity(num_fblocks + 1)
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    let mut bind_splits = LinearGuard::new(Vec::<usize>::try_with_capacity(num_fblocks + 1)
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    rel_splits.push(0);
    bind_splits.push(0);
    let mut prog_rel_total = 0usize;
    let mut prog_bind_total = 0usize;
    for &res in block_counts.iter() {
        let (rc, bc) = res?;
        prog_rel_total += rc;
        prog_bind_total += bc;
        rel_splits.push(prog_rel_total * RELA_BYTES);
        bind_splits.push(prog_bind_total * RELA_BYTES);
    }
    drop(block_counts);
    let relative = u64_of(prog_rel_total + native_rel_len, "DT_RELACOUNT")?;
    if meta_at.checked_add(usize_to_u64(rela_end)).map_or(true, |end| end > 1 << 32) {
        return Err(ExportError::TooLarge { what: "ELF relocation table", len: usize_to_u64(rela_end) });
    }
    meta.try_reserve_exact(rela_end - rela_start_usize)
        .map_err(|cause| ExportError::Allocation { what: "ELF relocation table", cause })?;
    resize_zero(&mut meta, rela_end)?;

    if prog_rel_total > 0 {
        let mut done = LinearGuard::new(Vec::<Option<Result<(), ExportError>>>::try_from_elem(None, num_fblocks)
            .map_err(|cause| ExportError::Allocation { what: "ELF relocation jobs", cause })?, move |v| v.drop_with(alloc));
        let rel_bytes = prog_rel_total * RELA_BYTES;
        let rel_region = meta.get_mut(rela_start_usize..rela_start_usize + rel_bytes).ok_or(bad_range)?;
        runner.try_map_splits_mut(rel_region, rel_splits.as_slice(), done.as_mut_slice(), |b, slice| {
            let lo = b.checked_mul(RELA_BLOCK).ok_or(bad_range)?;
            let hi = lo.saturating_add(RELA_BLOCK).min(prog_fixups.len());
            let mut pos = 0usize;
            let fslice = prog_fixups.get(lo..hi).ok_or(bad_range)?;
            for f in fslice {
                let target_opt = match f.to {
                    FixTo::Rebase { target } => Some(target),
                    FixTo::Bind { import } => {
                        let idx = usize::try_from(import).map_err(|cause| ExportError::Integer { cause,
                            what: "a program import index",
                            len: u64::from(import),
                        })?;
                        direct_of_slice.get(idx).copied().ok_or(bad_range)?
                    }
                };
                if let Some(target) = target_opt {
                    slice.get_mut(pos..pos + RELA_BYTES).ok_or(bad_range)?.copy_from_slice(&rela(f.at, rel_relative, target));
                    pos += RELA_BYTES;
                }
            }
            if pos != slice.len() {
                return Err(bad_range);
            }
            Ok(())
        }).map_err(|error| ExportError::Runner { what: "ELF relative relocations", error })?;
        for &res in done.iter() {
            res.ok_or(ExportError::IncompleteWorker { what: "ELF relative relocations" })??;
        }
    }
    let fn_got_rela_at = if laid.fn_got_count == 0 {
        0
    } else {
        let invalid = ExportError::Remeasured {
            what: "the local function GOT relocations", measured: usize_to_u64(laid.fn_got_count), written: 0,
        };
        let first = prog_fixups.iter().position(|fix| fix.at == laid.fn_got_at).ok_or(invalid)?;
        let block = first / RELA_BLOCK;
        // Relative entries preserve program fixup order. Use the prefix of this block
        // plus the relative fixups earlier in the block to locate the first GOT entry.
        let mut before = 0usize;
        for fix in prog_fixups.get(block * RELA_BLOCK..first).ok_or(invalid)? {
            let relative = match fix.to {
                FixTo::Rebase { .. } => true,
                FixTo::Bind { import } => {
                    let idx = usize_of(u64::from(import), "a program import index")?;
                    direct_of_slice.get(idx).ok_or(invalid)?.is_some()
                }
            };
            before += usize::from(relative);
        }
        let first_rela = *rel_splits.get(block).ok_or(invalid)? + before * RELA_BYTES;
        let rel_cells = meta.get(rela_start_usize..rela_start_usize + prog_rel_total * RELA_BYTES).ok_or(invalid)?;
        if laid.fn_got_count > prog_rel_total {
            return Err(invalid);
        }
        for k in 0..laid.fn_got_count {
            let at = first_rela + k * RELA_BYTES;
            let cell = rel_cells.get(at..at + RELA_BYTES).ok_or(invalid)?;
            let got = laid.fn_got_at.checked_add(8 * usize_to_u64(k)).ok_or(invalid)?;
            if bytes::rd_u64(cell, 0) != Some(got) || bytes::rd_u64(cell, 8) != Some(rel_relative) {
                return Err(ExportError::Remeasured {
                    what: "the local function GOT relocations", measured: usize_to_u64(laid.fn_got_count), written: usize_to_u64(k),
                });
            }
        }
        meta_off + rela_at + usize_to_u64(first_rela)
    };
    let cur_rela = rela_start_usize + prog_rel_total * RELA_BYTES;
    #[cfg(feature = "native")]
    let mut cur_rela = cur_rela;
    #[cfg(feature = "native")]
    if let Some(m) = native {
        for &(at, target) in m.relative.iter() {
            meta.get_mut(cur_rela..cur_rela + RELA_BYTES).ok_or(bad_range)?.copy_from_slice(&rela(at, rel_relative, target));
            cur_rela += RELA_BYTES;
        }
    }
    if relative != 0 && plant.has(Plant::CorruptRelocAddend) {
        let addend_at = rela_start_usize + 16;
        let addend = bytes::rd_u64(&meta, addend_at).ok_or(bad_range)?;
        bytes::put64(&mut meta, addend_at, addend.wrapping_add(8)).ok_or(bad_range)?;
    }
    if prog_bind_total > 0 {
        let mut done = LinearGuard::new(Vec::<Option<Result<(), ExportError>>>::try_from_elem(None, num_fblocks)
            .map_err(|cause| ExportError::Allocation { what: "ELF relocation jobs", cause })?, move |v| v.drop_with(alloc));
        let bind_bytes = prog_bind_total * RELA_BYTES;
        let bind_region = meta.get_mut(cur_rela..cur_rela + bind_bytes).ok_or(bad_range)?;
        runner.try_map_splits_mut(bind_region, bind_splits.as_slice(), done.as_mut_slice(), |b, slice| {
            let lo = b.checked_mul(RELA_BLOCK).ok_or(bad_range)?;
            let hi = lo.saturating_add(RELA_BLOCK).min(prog_fixups.len());
            let mut pos = 0usize;
            let fslice = prog_fixups.get(lo..hi).ok_or(bad_range)?;
            for f in fslice {
                if let FixTo::Bind { import } = f.to {
                    let idx = usize::try_from(import)
                        .map_err(|cause| ExportError::Integer { cause, what: "a program import index", len: u64::from(import) })?;
                    if direct_of_slice.get(idx).copied().ok_or(bad_range)?.is_some() {
                        continue;
                    }
                    let kind = if f.at >= got_at && f.at < got_end { rel_glob_dat } else { rel_abs64 };
                    let Some(&row) = row_of_slice.get(idx) else {
                        return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(import) });
                    };
                    let sym = u64::from(row) + 1;
                    slice.get_mut(pos..pos + RELA_BYTES).ok_or(bad_range)?.copy_from_slice(&rela(f.at, (sym << 32) | kind, 0));
                    pos += RELA_BYTES;
                }
            }
            if pos != slice.len() {
                return Err(bad_range);
            }
            Ok(())
        }).map_err(|error| ExportError::Runner { what: "ELF bind relocations", error })?;
        for &res in done.iter() {
            res.ok_or(ExportError::IncompleteWorker { what: "ELF bind relocations" })??;
        }
        #[cfg(feature = "native")]
        { cur_rela += bind_bytes; }
    }
    #[cfg(feature = "native")]
    if let Some(m) = native {
        for r in m.other.iter() {
            let (info, addend) = match r.kind {
                ElfRelaKind::Import { import, addend, got } => {
                    let kind = if got && addend == 0 { rel_glob_dat } else { rel_abs64 };
                    if usize_of(u64::from(import), "ELF native import")? >= m.imports.len() {
                        return Err(ExportError::TooLarge { what: "ELF native import", len: u64::from(import) });
                    }
                    let sym = native_sym_base + u64::from(import);
                    ((sym << 32) | kind, u64::from_le_bytes(addend.to_le_bytes()))
                }
                ElfRelaKind::TlsDesc { offset } => (rel_tlsdesc, offset),
                ElfRelaKind::TlsTpRel { offset } => (rel_tls_tprel, offset),
            };
            meta.get_mut(cur_rela..cur_rela + RELA_BYTES).ok_or(bad_range)?.copy_from_slice(&rela(r.at, info, addend));
            cur_rela += RELA_BYTES;
        }
    }
    let rela_len = u64_of(meta.len(), "meta offset")? - rela_at;

    // Single `PT_TLS` combining optional native C TLS (`[0, c_memsz)`) and optional Rust
    // `Space::Tls` 8-byte zero-initialized `ROOT` at `up(c_memsz, 8)`.
    #[cfg(feature = "native")]
    let native_tls = native.and_then(|m| m.tls.map(|t| (m, t)));
    #[cfg(not(feature = "native"))]
    let native_tls: Option<core::convert::Infallible> = None;
    let tls_phdr = match (laid.has_tls, native_tls) {
        (false, None) => None,
        (true, None) => Some(TlsPhdr {
            offset: laid.data_at,
            vaddr: laid.data_at,
            filesz: 0,
            memsz: TLS_ROOT_MEMSZ,
            align: TLS_ROOT_ALIGN,
        }),
        #[cfg(not(feature = "native"))]
        (_, Some(never)) => match never {},
        #[cfg(feature = "native")]
        (has_rust_tls, Some((m, c_tls))) => {
            if c_tls.vaddr < m.data_at || c_tls.filesz > c_tls.memsz
                || c_tls.vaddr.checked_add(c_tls.memsz).map_or(true, |end| end > m.end)
                || (c_tls.filesz != 0 && c_tls.vaddr.checked_add(c_tls.filesz).map_or(true, |end| end > m.file_end))
            {
                return Err(ExportError::Native(MergeError::Shape { what: "invalid native TLS template", at: c_tls.vaddr }));
            }
            let align = if has_rust_tls { c_tls.align.max(TLS_ROOT_ALIGN) } else { c_tls.align };
            let memsz = if has_rust_tls { up(c_tls.memsz, 8)? + TLS_ROOT_MEMSZ } else { c_tls.memsz };
            let filesz = c_tls.filesz;
            let (offset, vaddr) = if filesz == 0 {
                (meta_off, meta_at)
            } else if c_tls.vaddr % align == 0 && native_file % align == m.text_at % align {
                (m.file_of(c_tls.vaddr, native_file).map_err(ExportError::Native)?, c_tls.vaddr)
            } else {
                // Loader relocations still target the original writable bytes. A read-only
                // copy would leave stale pointers in every thread. Both lists are sorted
                // and non-overlapping, so inspecting the last cell before the end suffices.
                let end = c_tls.vaddr + filesz;
                let relative = m.relative.partition_point(|&(at, _)| at < end);
                let other = m.other.partition_point(|r| r.at < end);
                if m.relative.get(..relative).ok_or(bad_range)?.last().map_or(false, |&(at, _)| {
                    at.checked_add(8).map_or(true, |end| end > c_tls.vaddr)
                })
                    || m.other.get(..other).ok_or(bad_range)?.last().map_or(false, |r| {
                        let width = if matches!(r.kind, ElfRelaKind::TlsDesc { .. }) { 16 } else { 8 };
                        r.at.checked_add(width).map_or(true, |end| end > c_tls.vaddr)
                    })
                {
                    return Err(ExportError::Native(MergeError::Shape {
                        what: "relocation in copied native .tdata", at: c_tls.vaddr,
                    }));
                }
                // Copy `.tdata` into read-only `meta` at an `align`-aligned offset so
                // `p_vaddr % p_align == 0` and `p_offset % p_align == 0` always hold.
                let align_usize = usize_of(align, "PT_TLS alignment")?;
                bytes::pad(&mut meta, align_usize, bad_range,
                    |cause| ExportError::Allocation { what: "ELF metadata padding", cause })?;
                let in_meta = u64_of(meta.len(), "meta offset")?;
                let src_at = usize_of(c_tls.vaddr - m.text_at, "native .tdata offset")?;
                let src_len = usize_of(filesz, "native .tdata length")?;
                let Some(tdata_bytes) = m.bytes.get(src_at..).and_then(|tail| tail.get(..src_len)) else {
                    return Err(ExportError::Native(MergeError::Shape { what: "native .tdata past image bytes", at: c_tls.vaddr }));
                };
                meta.extend_from_slice(tdata_bytes);
                (meta_off + in_meta, meta_at + in_meta)
            };
            Some(TlsPhdr { offset, vaddr, filesz, memsz, align })
        }
    };

    let meta_len = u64_of(meta.len(), "meta length")?;
    let has_meta = meta_len > 0;
    if meta_at + meta_len > 1 << 32 {
        return Err(ExportError::TooLarge { what: "the image's 4 GiB", len: meta_at + meta_len });
    }
    // Non-alloc `.comment`, optional `.debug_line`, and `.shstrtab` precede the section headers.
    let mut shstrtab = LinearGuard::new(Vec::<u8>::try_with_capacity(SHSTRTAB.len())
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    shstrtab.extend_from_slice(SHSTRTAB);
    let debug_line_shname = if debug_line_bytes.is_empty() {
        None
    } else {
        let name_off = u32_of(shstrtab.len(), ".shstrtab offset")?;
        shstrtab.extend_from_slice(b".debug_line\0");
        Some(name_off)
    };
    let mut custom_shname = LinearGuard::new(Vec::<u32>::try_with_capacity(laid.placed_sections.len())
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    for sec in laid.placed_sections.iter() {
        if sec.section.as_bytes().contains(&0) {
            return Err(ExportError::InvalidExportName { what: "ELF section name" });
        }
        custom_shname.push(u32_of(shstrtab.len(), ".shstrtab offset")?);
        shstrtab.extend_from_slice(sec.section.as_bytes());
        shstrtab.push(0);
    }
    let shnum = (3 + u64::from(debug_line_shname.is_some()))
        .saturating_add(u64_of(laid.placed_sections.len(), "custom ELF sections")?);
    // Counts at or above SHN_LORESERVE require extended section numbering.
    if shnum >= SHN_LORESERVE {
        return Err(ExportError::TooLarge { what: "e_shnum", len: shnum });
    }
    let shnum16 = u16::try_from(shnum).map_err(|cause| ExportError::Integer { cause, what: "e_shnum", len: shnum })?;
    let comment_off = meta_off + meta_len;
    let comment_len = u64_of(producer.len().saturating_add(1), ".comment length")?;
    let file_limit = ExportError::TooLarge { what: "ELF file size", len: u64::MAX };
    let debug_line_off = comment_off.checked_add(comment_len).ok_or(file_limit)?;
    let debug_line_len = u64_of(debug_line_bytes.len(), ".debug_line length")?;
    let shstrtab_off = debug_line_off.checked_add(debug_line_len).ok_or(file_limit)?;
    let shstrtab_len = u64_of(shstrtab.len(), ".shstrtab length")?;
    let shoff = up(shstrtab_off.checked_add(shstrtab_len).ok_or(file_limit)?, 8)?;
    let total_file_len = shoff.checked_add(shnum * SHDR)
        .filter(|&n| isize::try_from(n).is_ok()).ok_or(file_limit)?;

    // Dynamic section entries (written into the reserved head of `laid.konst`).
    let mut dyn_entries = LinearGuard::new(Vec::<(u64, u64)>::try_with_capacity(extra_needed.len().checked_add(18).ok_or(bad_range)?)
        .map_err(|cause| ExportError::Allocation { what: "ELF metadata", cause })?, move |v| v.drop_with(alloc));
    let elf_inits = match laid.inits {
        Some((vaddr, len)) => Some((vaddr, len)),
        #[cfg(feature = "native")]
        None => native.and_then(|m| m.inits).map(|i| (i.vaddr, i.len)),
        #[cfg(not(feature = "native"))]
        None => None,
    };
    #[cfg(feature = "native")]
    let has_native_static_tls = native.map_or(false, |m| m.static_tls);
    #[cfg(not(feature = "native"))]
    let has_native_static_tls = false;
    let dt_flags = if has_native_static_tls || (is_dylib && laid.has_tls) {
        DF_BIND_NOW | DF_STATIC_TLS
    } else {
        DF_BIND_NOW
    };
    let dt_flags_1 = if is_dylib { DF_1_NOW } else { DF_1 };
    if is_static_pie {
        if let Some((vaddr, len)) = elf_inits {
            dyn_entries.push((DT_INIT_ARRAY, vaddr));
            dyn_entries.push((DT_INIT_ARRAYSZ, len));
        }
        if rela_len > 0 {
            dyn_entries.extend_from_slice(&[
                (DT_RELA, meta_at + rela_at),
                (DT_RELASZ, rela_len),
                (DT_RELAENT, RELA),
                (DT_RELACOUNT, relative),
            ]);
        }
        dyn_entries.extend_from_slice(&[
            (DT_FLAGS, dt_flags),
            (DT_FLAGS_1, dt_flags_1),
            (DT_NULL, 0),
        ]);
    } else {
        dyn_entries.push((DT_NEEDED, u64::from(needed_libc)));
        dyn_entries.push((DT_NEEDED, u64::from(needed_libm)));
        dyn_entries.push((DT_NEEDED, u64::from(needed_libgcc_s)));
        for &at in extra_needed.iter() {
            dyn_entries.push((DT_NEEDED, u64::from(at)));
        }
        if let Some(at) = soname_at {
            dyn_entries.push((DT_SONAME, u64::from(at)));
        }
        if let Some((vaddr, len)) = elf_inits {
            dyn_entries.push((DT_INIT_ARRAY, vaddr));
            dyn_entries.push((DT_INIT_ARRAYSZ, len));
        }
        dyn_entries.extend_from_slice(&[
            (DT_HASH, meta_at + hash_at),
            (DT_STRTAB, meta_at + dynstr_at),
            (DT_SYMTAB, meta_at + dynsym_at),
            (DT_STRSZ, dynstr_len),
            (DT_SYMENT, SYM),
            (DT_RELA, meta_at + rela_at),
            (DT_RELASZ, rela_len),
            (DT_RELAENT, RELA),
            (DT_RELACOUNT, relative),
            (DT_FLAGS, dt_flags),
            (DT_FLAGS_1, dt_flags_1),
        ]);
        if !is_dylib {
            dyn_entries.push((DT_DEBUG, 0));
        }
        dyn_entries.push((DT_NULL, 0));
    }
    let dyn_bytes = u64_of(dyn_entries.len(), "PT_DYNAMIC entry count")? * 16;
    let dyn_room = laid.got_at.saturating_sub(laid.const_at);
    if dyn_bytes > dyn_room {
        return Err(ExportError::HeaderRoom { what: "the ELF dynamic section", need: dyn_bytes, room: dyn_room });
    }

    // The ELF header and program headers are small and use the shared ELF encoders.
    let mut header = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let out = &mut *header;
    out.extend_from_slice(&ELF_IDENT);
    #[cfg(feature = "native")]
    let has_native_text = native.is_some() && native_code_len > 0;
    #[cfg(feature = "native")]
    let native_missing = match (native.is_some(), has_native_text) {
        (true, true) => 0u64,
        (true, false) => 1u64,
        (false, false) | (false, true) => 2u64,
    };
    #[cfg(not(feature = "native"))]
    let native_missing = 2;
    let phnum = MAX_PHDRS
        - u64::from(!has_interp)
        - u64::from(!has_data)
        - u64::from(!has_meta)
        - u64::from(tls_phdr.is_none())
        - native_missing;
    let phnum16 = u16::try_from(phnum).map_err(|cause| ExportError::Integer { cause, what: "e_phnum", len: phnum })?;
    let machine = if arch == ElfArch::X86_64 && plant.has(Plant::WrongElfMachine) {
        EM_AARCH64
    } else {
        arch.machine()
    };
    bytes::u16(out, 3); // ET_DYN
    bytes::u16(out, machine);
    bytes::u32(out, 1); // EV_CURRENT
    bytes::u64(out, if is_dylib { 0 } else { laid.entry });
    bytes::u64(out, EHDR); // e_phoff
    bytes::u64(out, shoff); // e_shoff
    bytes::u32(out, 0); // e_flags
    bytes::u16(out, 64); // e_ehsize
    bytes::u16(out, 56); // e_phentsize
    bytes::u16(out, phnum16);
    bytes::u16(out, 64); // e_shentsize
    bytes::u16(out, shnum16); // e_shnum
    bytes::u16(out, 2); // e_shstrndx (.shstrtab)
    phdr(out, PT_PHDR, PF_R, EHDR, EHDR, PHDR * phnum, PHDR * phnum, 8);
    if has_interp {
        let interp_len = u64_of(interp.len(), "PT_INTERP")? + 1;
        if interp_len > NOTE_AT - INTERP_AT {
            return Err(ExportError::TooLarge { what: "PT_INTERP", len: interp_len });
        }
        phdr(out, PT_INTERP, PF_R, INTERP_AT, INTERP_AT, interp_len, interp_len, 1);
    }
    phdr(out, PT_NOTE, PF_R, NOTE_AT, NOTE_AT, NOTE_LEN, NOTE_LEN, 4);
    // The executable load holds the code and, after it, the unwind tables (eh_out.rs).
    phdr(out, PT_LOAD, PF_R | PF_X, 0, 0, eh.end(), eh.end(), page);
    phdr(out, PT_LOAD, PF_R | PF_W, laid.const_at, laid.const_at, konst_len, const_mem, page);
    if has_data {
        phdr(out, PT_LOAD, PF_R | PF_W, laid.data_at, laid.data_at, data_len, laid.end - laid.data_at, page);
    }
    #[cfg(feature = "native")]
    if let Some(m) = native {
        if has_native_text {
            phdr(out, PT_LOAD, PF_R | PF_X, native_file, m.text_at, native_code_len, native_code_len, page);
        }
        phdr(out, PT_LOAD, PF_R | PF_W, native_file + native_code_len, m.data_at, native_data_filesz, m.end - m.data_at, page);
    }
    if has_meta {
        phdr(out, PT_LOAD, PF_R, meta_off, meta_at, meta_len, meta_len, page);
    }
    phdr(out, PT_DYNAMIC, PF_R | PF_W, laid.const_at, laid.const_at, dyn_bytes, dyn_bytes, 8);
    if let Some(t) = tls_phdr {
        phdr(out, PT_TLS, PF_R, t.offset, t.vaddr, t.filesz, t.memsz, t.align);
    }
    phdr(out, PT_GNU_RELRO, PF_R, laid.const_at, laid.const_at, konst_len, const_mem, 1);
    let hdr_len = u64_of(eh.eh_frame_hdr.len(), "PT_GNU_EH_FRAME")?;
    phdr(out, PT_GNU_EH_FRAME, PF_R, eh.eh_frame_hdr_at, eh.eh_frame_hdr_at, hdr_len, hdr_len, 4);
    phdr(out, PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);
    let ph_written = u64_of(out.len(), "program headers")?;
    if ph_written != EHDR + phnum * PHDR {
        return Err(ExportError::Remeasured { what: "the ELF program headers", measured: EHDR + phnum * PHDR, written: ph_written });
    }
    if has_interp {
        out.resize(usize_of(INTERP_AT, "INTERP_AT")?, 0);
        out.extend_from_slice(interp.as_bytes());
        out.push(0);
    }
    out.resize(usize_of(NOTE_AT, "NOTE_AT")?, 0);
    bytes::u32(out, 4); // namesz
    bytes::u32(out, 16); // descsz
    bytes::u32(out, NT_GNU_BUILD_ID);
    out.extend_from_slice(b"GNU\0");
    let id_at = out.len();
    out.extend_from_slice(&[0u8; 16]);

    // Build the trailing section headers before opening the final storage.
    let final_len = usize_of(total_file_len, "ELF final length")?;

    let mut section_headers = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut section = |s: Shdr| s.write(&mut section_headers);
    section(Shdr::default());
    section(Shdr {
        name: SHSTR_COMMENT_OFF, kind: SHT_PROGBITS, flags: SHF_MERGE | SHF_STRINGS,
        offset: comment_off, size: comment_len, align: 1, entsize: 1, ..Shdr::default()
    });
    section(Shdr {
        name: SHSTR_SHSTRTAB_OFF, kind: SHT_STRTAB, offset: shstrtab_off, size: shstrtab_len, align: 1, ..Shdr::default()
    });
    if let Some(name) = debug_line_shname {
        section(Shdr { name, kind: SHT_PROGBITS, offset: debug_line_off, size: debug_line_len, align: 1, ..Shdr::default() });
    }
    for (sec, &name) in laid.placed_sections.iter().zip(custom_shname.iter()) {
        let flags = SHF_ALLOC | if sec.writable { SHF_WRITE } else { 0 };
        section(Shdr {
            name, kind: SHT_PROGBITS, flags, addr: sec.at, offset: sec.at, size: sec.len,
            align: u64::from(sec.align), ..Shdr::default()
        });
    }
    let written_total = shoff + u64_of(section_headers.len(), "ELF section headers")?;
    if written_total != total_file_len {
        return Err(ExportError::Remeasured { what: "the ELF file with section headers", measured: total_file_len, written: written_total });
    }

    Ok(sink.emit(final_len, |out| {
        out.copy(0, &header, runner)?;
        times.aot_io_backend = out.backend();
        let mut direct_reloc_ns = 0u64;
        if let Some((members, text_plan)) = text_emit {
            let t_reloc_emit = runner.now_ns();
            out.text(text_plan, members, laid.imports.as_slice(), laid.text_at, runner)?;
            times.aot_parallel_mmap_atoms = usize_to_u64(text_plan.unique_atom_count());
            direct_reloc_ns = runner.now_ns().saturating_sub(t_reloc_emit);
            times.reloc_ns = times.reloc_ns.saturating_add(direct_reloc_ns);
        } else {
            out.copy(laid.text_at, &laid.text, runner)?;
        }
        if is_static_pie {
            // Patch the emitted startup stub before hashing or capturing the image.
            let desc_offset = match arch {
                ElfArch::Aarch64 => start::STATIC_PIE_DESC_OFF_A64,
                ElfArch::X86_64 => start::STATIC_PIE_DESC_OFF_X64,
            };
            let too_large = ExportError::TooLarge { what: "static-PIE _start descriptor", len: laid.entry };
            let desc_at = laid.entry.checked_add(usize_to_u64(desc_offset)).ok_or(too_large)?;
            let desc_end = desc_at.checked_add(usize_to_u64(STATIC_PIE_DESC_LEN)).ok_or(too_large)?;
            if desc_at < laid.text_at || desc_end > laid.text_end() {
                return Err(ExportError::Remeasured {
                    what: "static-PIE _start descriptor bounds",
                    measured: desc_end,
                    written: laid.text_end(),
                }.into());
            }
            let mut slot = [0; STATIC_PIE_DESC_LEN];
            out.read(desc_at, &mut slot)?;
            for (i, &magic) in start::STATIC_PIE_DESC_MAGIC.iter().enumerate() {
                let got = bytes::rd_u64(&slot, i * 8).ok_or(bad_range)?;
                if got != magic {
                    return Err(ExportError::Remeasured {
                        what: "static-PIE _start descriptor magic",
                        measured: magic,
                        written: got,
                    }.into());
                }
            }
            let (init_vaddr, init_len) = elf_inits.unwrap_or((0, 0));
            let values = [
                laid.entry,
                if rela_len > 0 { meta_at + rela_at } else { 0 },
                rela_len,
                init_vaddr,
                init_len,
            ];
            for (word, value) in slot.chunks_exact_mut(8).zip(values) {
                word.copy_from_slice(&value.to_le_bytes());
            }
            out.copy(desc_at, &slot, runner)?;
        }
        out.copy(eh.eh_frame_at, &eh.eh_frame, runner)?;
        out.copy(eh.except_tab_at, &eh.except_tab, runner)?;
        out.copy(laid.const_at, &laid.konst, runner)?;
        out.copy(laid.data_at, &laid.data, runner)?;
        out.copy(eh.eh_frame_hdr_at, &eh.eh_frame_hdr, runner)?;
        for (k, &(tag, value)) in dyn_entries.iter().enumerate() {
            let at = laid.const_at + 16 * usize_to_u64(k);
            let mut entry = [0; 16];
            bytes::put64(&mut entry, 0, tag).ok_or(bad_range)?;
            bytes::put64(&mut entry, 8, value).ok_or(bad_range)?;
            out.copy(at, &entry, runner)?;
        }
        #[cfg(feature = "native")]
        if let Some(m) = native {
            out.copy(native_file, m.bytes, runner)?;
            // RELA addends are in Elf64_Rela, so the file cells start at zero.
            for &(at, _) in m.relative.iter() {
                out.copy(m.file_of(at, native_file).map_err(ExportError::Native)?, &[0; 8], runner)?;
            }
            for r in m.other.iter() {
                let zeros: &[u8] = if matches!(r.kind, ElfRelaKind::TlsDesc { .. }) { &[0; 16] } else { &[0; 8] };
                out.copy(m.file_of(r.at, native_file).map_err(ExportError::Native)?, zeros, runner)?;
            }
        }
        out.copy(meta_off, &meta, runner)?;
        out.copy(comment_off, producer.as_bytes(), runner)?;
        if debug_line_shname.is_some() {
            out.copy(debug_line_off, debug_line_bytes, runner)?;
        }
        out.copy(shstrtab_off, &shstrtab, runner)?;
        out.copy(shoff, &section_headers, runner)?;
        times.write_ns = runner.now_ns().saturating_sub(t_write).saturating_sub(direct_reloc_ns);

        let t_uuid = runner.now_ns();
        let digest = out.digest(ID_DOMAIN, seed, final_len, runner)?;
        let mut id = [0; 16];
        id.copy_from_slice(digest.get(..16).ok_or(bad_range)?);
        out.copy(usize_to_u64(id_at), &id, runner)?;
        times.uuid_ns = runner.now_ns().saturating_sub(t_uuid);
        times.aot_full_relink_count = 1;
        Ok::<_, EmitError<S::Error>>((id, fn_got_rela_at))
    }))
}

pub(crate) fn matches_patch_image(image: &[u8], arch: ElfArch, expected_build_id: [u8; 16]) -> bool {
    let Ok(header_len) = usize::try_from(EHDR) else { return false };
    let Ok(note_at) = usize::try_from(NOTE_AT) else { return false };
    let Some(header) = image.get(..header_len) else { return false };
    let Some(note) = image.get(note_at..note_at + 32) else { return false };
    let Some(phnum) = bytes::rd_u16(header, 56).map(u64::from) else { return false };
    let Some(shnum) = bytes::rd_u16(header, 60).map(u64::from) else { return false };
    header.starts_with(&ELF_IDENT)
        && bytes::rd_u16(header, 16) == Some(3) // ET_DYN
        && bytes::rd_u16(header, 18) == Some(arch.machine())
        && bytes::rd_u32(header, 20) == Some(1) // EV_CURRENT
        && bytes::rd_u64(header, 32) == Some(EHDR)
        && bytes::rd_u32(header, 48) == Some(0) // e_flags
        && bytes::rd_u16(header, 52).map(u64::from) == Some(EHDR)
        && bytes::rd_u16(header, 54).map(u64::from) == Some(PHDR)
        && (1..=MAX_PHDRS).contains(&phnum)
        && EHDR + phnum * PHDR <= INTERP_AT
        && bytes::rd_u16(header, 58).map(u64::from) == Some(SHDR)
        && bytes::rd_u16(header, 62).map_or(false, |index| u64::from(index) < shnum)
        && bytes::rd_u64(header, 40).and_then(|at| at.checked_add(shnum * SHDR)) == Some(usize_to_u64(image.len()))
        && bytes::rd_u32(note, 0) == Some(4)
        && bytes::rd_u32(note, 4) == Some(16)
        && bytes::rd_u32(note, 8) == Some(NT_GNU_BUILD_ID)
        && note.get(12..16) == Some(b"GNU\0".as_slice())
        && note.ends_with(&expected_build_id)
}

/// Confirm that file offsets are also virtual addresses for every fixed text slot.
/// Both PIE modes use the same zero-based RX load and mapped GNU build-ID note.
pub(crate) fn patch_text_matches(image: &[u8], text_at: u64, text_len: u64) -> bool {
    let Some(end) = text_at.checked_add(text_len) else { return false };
    let page = match bytes::rd_u16(image, 18) {
        Some(EM_AARCH64) => PAGE,
        Some(EM_X86_64) => PAGE_X86_64,
        Some(_) | None => return false,
    };
    let Some(count) = bytes::rd_u16(image, 56) else { return false };
    if text_at != TEXT_AT || u64::from(count) > MAX_PHDRS {
        return false;
    }
    let Ok(start) = usize::try_from(EHDR) else { return false };
    let Ok(stride) = usize::try_from(PHDR) else { return false };
    let Some(table) = image.get(start..start + usize::from(count) * stride) else { return false };
    let mut note = false;
    let mut text = false;
    let mut file_end = 0;
    let mut vm_end = 0;
    for row in table.chunks_exact(stride) {
        let Some(offset) = bytes::rd_u64(row, 8) else { return false };
        let Some(addr) = bytes::rd_u64(row, 16) else { return false };
        let Some(filesz) = bytes::rd_u64(row, 32) else { return false };
        let Some(memsz) = bytes::rd_u64(row, 40) else { return false };
        let Some(kind) = bytes::rd_u32(row, 0) else { return false };
        match kind {
            PT_NOTE => {
                if note || offset != NOTE_AT || addr != NOTE_AT || filesz != NOTE_LEN || memsz != NOTE_LEN
                    || bytes::rd_u32(row, 4) != Some(PF_R) || bytes::rd_u64(row, 48) != Some(4)
                {
                    return false;
                }
                note = true;
            }
            PT_LOAD => {
                // The writer emits independent page-aligned loads. Include the
                // entire unwind tail of RX and zero-fill of RW in overlap checks.
                if bytes::rd_u64(row, 48) != Some(page) || offset % page != 0 || addr % page != 0
                    || offset < file_end || addr < vm_end || filesz > memsz
                {
                    return false;
                }
                let Some(next_file) = offset.checked_add(filesz) else { return false };
                let Some(next_vm) = addr.checked_add(memsz) else { return false };
                if next_file > usize_to_u64(image.len()) || next_vm > 1 << 32 {
                    return false;
                }
                if !text {
                    if offset != 0 || addr != 0 || bytes::rd_u32(row, 4) != Some(PF_R | PF_X)
                        || end > filesz || filesz != memsz
                    {
                        return false;
                    }
                    text = true;
                }
                file_end = next_file;
                vm_end = next_vm;
            }
            _ => {}
        }
    }
    note && text
}

#[cfg(test)]
#[cfg(feature = "native")]
#[test]
fn metadata_preserves_overaligned_tls_after_bss() {
    assert_eq!(tls_file_offset(0x11000, 0x32000, 65536), Some(0x12000));
    assert_eq!(tls_file_offset(0, 0x30000, 65536), Some(0));
    assert_eq!(tls_file_offset(u64::MAX, 0, 16), None);
    let Ok((file, addr)) = meta_bases(0x11000, 0x22000, PAGE_X86_64, 65536) else {
        panic!("expected valid 64 KiB TLS alignment");
    };
    assert_eq!((file, addr), (0x20000, 0x30000));
    assert!(meta_bases(0, 0, PAGE_X86_64, 0).is_err());
    assert!(meta_bases(0, 0, PAGE_X86_64, 3).is_err());
}

#[cfg(test)]
#[test]
fn patch_rejects_load_overlapping_unwind_tail_or_misaligned() -> Result<(), core::num::TryFromIntError> {
    let mut image = [0u8; 8192];
    image[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    image[56..58].copy_from_slice(&3u16.to_le_bytes());
    let note = usize::try_from(EHDR)?;
    let phdr = usize::try_from(PHDR)?;
    let rx = note + phdr;
    let rw = rx + phdr;
    for (row, kind, flags, at, size, align) in [
        (note, PT_NOTE, PF_R, NOTE_AT, NOTE_LEN, 4),
        (rx, PT_LOAD, PF_R | PF_X, 0, PAGE_X86_64, PAGE_X86_64),
        (rw, PT_LOAD, PF_R | PF_W, PAGE_X86_64, 16, PAGE_X86_64),
    ] {
        bytes::set32(&mut image, row, kind);
        bytes::set32(&mut image, row + 4, flags);
        bytes::set64(&mut image, row + 8, at);
        bytes::set64(&mut image, row + 16, at);
        bytes::set64(&mut image, row + 32, size);
        bytes::set64(&mut image, row + 40, size);
        bytes::set64(&mut image, row + 48, align);
    }
    assert!(patch_text_matches(&image, TEXT_AT, 16));
    bytes::set64(&mut image, rw + 48, 3);
    assert!(!patch_text_matches(&image, TEXT_AT, 16));
    bytes::set64(&mut image, rw + 48, PAGE_X86_64);
    bytes::set64(&mut image, rx + 32, PAGE_X86_64 + 1);
    bytes::set64(&mut image, rx + 40, PAGE_X86_64 + 1);
    assert!(!patch_text_matches(&image, TEXT_AT, 16));
    Ok(())
}
