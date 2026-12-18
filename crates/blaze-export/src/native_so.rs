//! The program's native library record as an ELF shared object (`ET_DYN`) for arm64 Linux
//! (NATIVE.md 3.1, 3.4, 3.5, 3.6, 3.10; piece W5): headers, the dynamic section and its tables
//! placed around a [`blaze_native::image::Image`] that `blaze_native::layout::lay` already laid
//! out at image-relative addresses with [`Layout::LINUX_ARM64`]. Nothing here moves a byte of the
//! image: every region keeps its address, and file offset equals address up to the end of
//! initialized data (`Image::file_start + Image::bytes.len()`).
//!
//! PUBLIC SIGNATURE (W7 makes the record with it, W8 loads it):
//!
//! ```text
//! pub enum SoError<'a> {
//!     NotLinux,                                           // image.platform is not LinuxArm64
//!     Library { name: &'a str },                          // a library resolved for another platform
//!     Alloc(blaze_own::AllocFailure),                       // the output could not be reserved
//!     Integer { what: &'static str, len: u64, at: Option<u64>, cause: core::num::TryFromIntError },
//!     Soname { len: usize },                              // empty, or holds a NUL byte
//!     TooLarge { what: &'static str, len: u64 },          // a field of the format too narrow
//!     Shape { what: &'static str, at: u64 },              // the image breaks a promise of image.rs
//!     Remeasured { what: &'static str, measured: u64, written: u64 }, // a size the writer named came out other
//! }
//! pub fn write<'a>(image: &Image<'a>, soname: &str, out: &mut Vec<u8>)
//!     -> Result<(), SoError<'a>> using alloc: Alloc<'_>;
//! ```
//!
//! Structures: the System V gABI (`Elf64_Ehdr`, `Elf64_Phdr`, `Elf64_Shdr`, `Elf64_Sym`,
//! `Elf64_Rela`, `Elf64_Dyn`), its AArch64 supplement (`R_AARCH64_ABS64` 257, `GLOB_DAT` 1025,
//! `RELATIVE` 1027, `TLS_TPREL64` 1030, `TLSDESC` 1031) and glibc's `<elf.h>` (`PT_TLS` 7,
//! `PT_GNU_*`, `DT_GNU_HASH`, `DT_FLAGS_1`, `DF_STATIC_TLS`, `SHT_GNU_HASH`). The file, in order:
//!
//! | load | holds | protection |
//! |---|---|---|
//! | 1 | the ELF header and program headers (the image's first 0x10000 bytes), Text, Const, EhFrame, UnwindInfo (`.eh_frame_hdr`) | r-x |
//! | 2 | Got (`PT_GNU_RELRO` over it), Data (the descriptor `__blaze_native_v1` first), Words, Inits, ThreadData, ThreadZero, Zero | rw- |
//! | 3 | `.rela.dyn`, `.gnu.hash`, `.dynsym`, `.dynstr` | r-- |
//! | 4 | `.dynamic` | rw- (glibc before 2.35 adjusts its pointers in place) |
//!
//! Then `.shstrtab` and the section headers (no load): tools and debuggers read them, the loader
//! does not. Loads 3 and 4 follow the image in the file with no padding: each takes the next free
//! page of address space at the address congruent to its file offset (`p_offset % p_align ==
//! p_vaddr % p_align`), as lld places them.
//!
//! Program headers: the four `PT_LOAD`s, `PT_DYNAMIC`, `PT_TLS` (the template ThreadData then
//! ThreadZero, when non-empty), `PT_GNU_EH_FRAME` (the image's UnwindInfo, when non-empty),
//! `PT_GNU_RELRO` (the Got, when non-empty: the image puts Data on the page after it), and
//! `PT_GNU_STACK` (rw-). Dynamic entries: `DT_NEEDED` per distinct soname (`libc.so.6` first,
//! then the image's libraries in order), `DT_SONAME`, `DT_GNU_HASH`, `DT_STRTAB`, `DT_SYMTAB`,
//! `DT_STRSZ`, `DT_SYMENT`, `DT_RELA`, `DT_RELASZ`, `DT_RELAENT`, `DT_RELACOUNT`, `DT_FLAGS`
//! (`DF_BIND_NOW`, and `DF_STATIC_TLS` when any `TlsReloc::TpRel` exists), `DT_FLAGS_1`
//! (`DF_1_NOW`), `DT_NULL`. No `DT_INIT_ARRAY`: the members' initializers are
//! `.data.blaze_inits`, which the launcher runs after it has filled the words (NATIVE.md 3.4).
//!
//! Relocations (`.rela.dyn`, every cell's file bytes 0, the value in the addend):
//! - `FixTo::Rebase` -> `R_AARCH64_RELATIVE`, first, sorted by address (`DT_RELACOUNT` of them).
//! - `FixTo::Import` -> `R_AARCH64_GLOB_DAT` for a Got cell with addend 0, `R_AARCH64_ABS64`
//!   otherwise (a data pointer, or an addend); the symbol is the import's, `STB_WEAK` when
//!   `Import::weak` (glibc then binds 0 where no library defines it).
//! - `TlsReloc::Desc` -> `R_AARCH64_TLSDESC` on the Got pair, `TlsReloc::TpRel` ->
//!   `R_AARCH64_TLS_TPREL64` on the Got cell; both with symbol 0 (the image's own module) and the
//!   variable's offset in the template as the addend, as lld emits them for a local variable.
//! - `FixTo::Word` -> none: the descriptor's pointer rows list the cell (BNL2, blaze-native
//!   descriptor.rs) and the launcher writes it with the function's one address, its slot's thunk.
//!
//! Symbols (`.dynsym`): the null symbol, then the imports in the image's order (undefined), then
//! the exports in `.gnu.hash` bucket order (the table requires the hashed symbols last and grouped
//! by bucket; within a bucket the image's name order): `STT_FUNC` in Text, `STT_TLS` in the
//! template (value: offset in the template), `STT_OBJECT` elsewhere; each with its section's
//! index. Imports are bound by the default lookup among the libraries the image needs and the
//! global scope (NATIVE.md 3.5: no symbol versions, so the bytes depend on no machine's libraries).
//!
//! Determinism (NATIVE.md 3.10): the bytes are a function of the image and the soname: no path
//! but the sonames, every table in a fixed order, no time, no build id of the machine.

use blaze_hash::cap::Map;
use blaze_native::Platform;
use blaze_native::image::{FixTo, Image, Region, TlsReloc};
use blaze_native::layout::Layout;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::bytes;
use crate::par::usize_to_u64;
use crate::elf::{
    self, DF_1_NOW, DF_BIND_NOW, DF_STATIC_TLS, DT_FLAGS, DT_FLAGS_1, DT_NEEDED, DT_NULL, DT_RELA,
    DT_RELACOUNT, DT_RELAENT, DT_RELASZ, DT_SONAME, DT_STRSZ, DT_STRTAB, DT_SYMENT, DT_SYMTAB,
    EHDR, ELF_IDENT, PF_R, PF_W, PF_X, PHDR, PT_DYNAMIC, PT_GNU_EH_FRAME, PT_GNU_RELRO,
    PT_GNU_STACK, PT_LOAD, PT_TLS, RELA, SHDR, SHF_ALLOC, SHF_WRITE, SHT_PROGBITS, SHT_STRTAB,
    STB_GLOBAL, STB_WEAK, STT_FUNC, STT_NOTYPE, STT_OBJECT, SYM, Shdr, sym,
};

/// Why the image could not be written as a shared object; each names the thing and the rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SoError<'a> {
    /// The image is not for arm64 Linux (NATIVE.md 3.1: ELF on Linux; macOS is W4's).
    NotLinux,
    /// A library of the image resolved for another platform than Linux: its install name is no
    /// `DT_NEEDED` soname (NATIVE.md 3.5).
    Library { name: &'a str },
    /// The output's room could not be reserved.
    Alloc(blaze_own::AllocFailure),
    /// Integer conversion for an ELF field, with its image address when known.
    Integer { what: &'static str, len: u64, at: Option<u64>, cause: core::num::TryFromIntError },
    /// The soname is empty or holds a NUL byte: `DT_SONAME` is a C string (gABI).
    Soname { len: usize },
    /// A value does not fit the format's field `what` (32-bit string offsets, 16-bit header
    /// counts, the header room of `Layout::header_reserve`).
    TooLarge { what: &'static str, len: u64 },
    /// The image breaks a promise image.rs makes (`what`), at image address `at`.
    Shape { what: &'static str, at: u64 },
    /// `what` came out at `written` where the writer had measured `measured` and already named
    /// it in a header or `.dynamic`: a bug of this file's, refused in every build.
    Remeasured { what: &'static str, measured: u64, written: u64 },
}

const DYN: u64 = 16;

const ET_DYN: u16 = 3;
const EV_CURRENT: u32 = 1;

const DT_GNU_HASH: u64 = 0x6FFF_FEF5;

const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_NOBITS: u32 = 8;
const SHT_DYNSYM: u32 = 11;
const SHT_GNU_HASH: u32 = 0x6FFF_FFF6;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_TLS: u64 = 0x400;

const STT_TLS: u8 = 6;

/// `.gnu.hash`'s second bloom shift, lld's for ELF64.
const BLOOM_SHIFT: u32 = 26;

/// The image's regions as sections: name, type, flags, kept when empty.
const REGION_SECTIONS: [(Region, &str, u32, u64, bool); 11] = [
    (Region::Text, ".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, true),
    (Region::Const, ".rodata", SHT_PROGBITS, SHF_ALLOC, false),
    (Region::EhFrame, ".eh_frame", SHT_PROGBITS, SHF_ALLOC, false),
    (Region::UnwindInfo, ".eh_frame_hdr", SHT_PROGBITS, SHF_ALLOC, false),
    (Region::Got, ".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, false),
    (Region::Data, ".data", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, true),
    (Region::Words, ".data.blaze_words", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, false),
    (Region::Inits, ".data.blaze_inits", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, false),
    (Region::ThreadData, ".tdata", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, false),
    (Region::ThreadZero, ".tbss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE | SHF_TLS, false),
    (Region::Zero, ".bss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE, false),
];

fn shape<'a>(what: &'static str, at: u64) -> SoError<'a> {
    SoError::Shape { what, at }
}

/// One `Elf64_Rela`: `info` is `sym << 32 | type`.
#[derive(Clone, Copy)]
struct Rela {
    at: u64,
    info: u64,
    addend: i64,
}

/// Appends `name` and its NUL to a string table; its offset there.
fn intern<'a>(table: &mut Vec<u8>, name: &[u8]) -> Result<u32, SoError<'a>> using alloc: Alloc<'_> {
    let at = usize_to_u64(table.len());
    if name.contains(&0) {
        return Err(shape("embedded NUL in an ELF string", at));
    }
    let at = u32::try_from(at).map_err(|cause| SoError::Integer {
        what: "a string table's 32-bit offset", len: at, at: None, cause,
    })?;
    table.extend_from_slice(name);
    table.push(0);
    Ok(at)
}

/// The GNU hash of a symbol name (`dl_new_hash`: h = h * 33 + c from 5381, 32-bit).
fn gnu_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 5381;
    for &c in name {
        h = h.wrapping_mul(33).wrapping_add(u32::from(c));
    }
    h
}

fn dynamic(out: &mut Vec<u8>, tag: u64, value: u64) using alloc: Alloc<'_> {
    bytes::u64(out, tag);
    bytes::u64(out, value);
}

/// Writes `image` as an ELF shared object for arm64 Linux whose `DT_SONAME` is `soname` (the
/// record's hex id), into `out` (its contents replaced). The libraries are `image.libraries`,
/// after `libc.so.6`.
pub fn write<'a>(image: &Image<'a>, soname: &str, out: &mut Vec<u8>) -> Result<(), SoError<'a>> using alloc: Alloc<'_> {
    if !image.platform.is_linux() {
        return Err(SoError::NotLinux);
    }
    if soname.is_empty() || soname.bytes().any(|b| b == 0) {
        return Err(SoError::Soname { len: soname.len() });
    }
    let arch = elf::ElfArch::of_native(image.platform);
    let layout = match image.platform {
        Platform::LinuxArm64 => Layout::LINUX_ARM64,
        Platform::LinuxX86_64 => Layout::LINUX_X86_64,
        Platform::MacosArm64 => return Err(SoError::NotLinux),
    };
    let page = layout.page;
    if image.file_start != layout.header_reserve {
        return Err(shape("the image's header room does not match Linux's layout header_reserve", image.file_start));
    }
    let rel_relative = arch.rel_relative();
    let rel_glob_dat = arch.rel_glob_dat();
    let rel_abs64 = arch.rel_abs64();
    let rel_tls_tprel = arch.rel_tls_tprel();
    let rel_tlsdesc = arch.rel_tlsdesc();
    let add = |at: u64, len: u64| at.checked_add(len).ok_or(shape("an ELF range exceeds 64 bits", at));
    let up = |at: u64, to: u64| crate::error::aligned(at, to).ok_or(shape("ELF alignment exceeds 64 bits", at));
    let index_of = |len: u64| usize::try_from(len).map_err(|cause| SoError::Integer {
        what: "an ELF file offset or table index", len, at: None, cause,
    });
    let alignment = |log2: u8, at: u64| 1u64.checked_shl(u32::from(log2)).ok_or(shape("an invalid section alignment", at));
    let region = |r: Region| image.region(r).ok_or(SoError::Shape { what: "a region the image does not list", at: 0 });
    let text = region(Region::Text)?;
    let unwind = region(Region::UnwindInfo)?;
    let got = region(Region::Got)?;
    let data = region(Region::Data)?;
    let words = region(Region::Words)?;
    let inits = region(Region::Inits)?;
    let thread_vars = region(Region::ThreadVars)?;
    let tdata = region(Region::ThreadData)?;
    let tbss = region(Region::ThreadZero)?;
    if text.at < image.file_start {
        return Err(shape("Text starts inside the header room", text.at));
    }
    if thread_vars.len != 0 {
        return Err(shape("Mach-O __thread_vars descriptors in an ELF image", thread_vars.at));
    }

    // The loads' bounds (image.rs: the writable segment starts on a new page; Data on the page
    // after a non-empty Got).
    let init_end = add(image.file_start, usize_to_u64(image.bytes.len()))?;
    crate::native_merge::check_native_tables(image, data, words, inits, init_end, shape)?;
    // The image lists exactly one placement per region in address order.
    // Check the full sequence before a by-name lookup can hide a duplicate.
    if image.regions.len() != REGION_SECTIONS.len() + 1 {
        return Err(shape("wrong number of native regions", usize_to_u64(image.regions.len())));
    }
    let mut previous_end = image.file_start;
    for p in image.regions.iter() {
        let align = alignment(p.align_log2, p.at)?;
        if p.at < previous_end || (p.len != 0 && p.at % align != 0) {
            return Err(shape("overlapping or misaligned native region", p.at));
        }
        previous_end = add(p.at, p.len)?;
        if previous_end > image.end {
            return Err(shape("native region past the image", p.at));
        }
    }
    let text_end = add(unwind.at, unwind.len)?;
    if got.at != up(text_end, page)? {
        return Err(shape("the Got does not start the page after UnwindInfo", got.at));
    }
    let got_end = add(got.at, got.len)?;
    // layout::lay aligns the descriptor to the strongest Data alignment,
    // which can exceed the page size.
    let data_at = up(got_end, page.max(alignment(data.align_log2, data.at)?))?;
    if data.at != data_at {
        return Err(shape("Data does not start at the aligned address after the Got", data.at));
    }
    if init_end <= data_at || image.end < init_end {
        return Err(shape("the image's file bytes end outside its writable regions", init_end));
    }
    // The TLS template: ThreadData then ThreadZero (layout.rs's `tls_start`, the base of every
    // `TlsReloc` offset).
    let tls_at = if tdata.len > 0 { tdata.at } else { tbss.at };
    if tdata.len > 0 && tbss.len > 0 && add(tdata.at, tdata.len)? > tbss.at {
        return Err(shape("ThreadZero overlaps or precedes ThreadData", tbss.at));
    }
    let tls_end = if tbss.len > 0 { add(tbss.at, tbss.len)? } else { add(tls_at, tdata.len)? };
    let tls_len = tls_end.checked_sub(tls_at).ok_or(shape("the TLS template ends before its start", tls_at))?;
    if !image.tls.is_empty() && tls_len == 0 {
        return Err(shape("TLS relocations with no TLS template", tls_at));
    }

    // Validate the dynamic symbol range and table size before allocating.
    let n_imports = image.imports.len();
    let first_export = add(usize_to_u64(n_imports), 1)?;
    let symoffset = u32::try_from(first_export).map_err(|cause| SoError::Integer {
        what: "the first exported symbol index in 32 bits", len: first_export, at: None, cause,
    })?;
    let n_exports = image.exports.len();
    if n_exports == 0 {
        return Err(shape("an image that exports nothing (the descriptor is always exported)", data.at));
    }
    let n_exports32 = u32::try_from(n_exports).map_err(|cause| SoError::Integer {
        what: "the export count in 32 bits", len: usize_to_u64(n_exports), at: None, cause,
    })?;
    let last_symbol = add(usize_to_u64(n_imports), u64::from(n_exports32))?;
    let last_symbol = u32::try_from(last_symbol).map_err(|cause| SoError::Integer {
        what: "the last exported symbol index in 32 bits", len: last_symbol, at: None, cause,
    })?;
    let symbol_count = add(u64::from(last_symbol), 1)?;
    let symbol_bytes = symbol_count.checked_mul(SYM)
        .ok_or(SoError::TooLarge { what: ".dynsym entries", len: symbol_count })?;
    let symbol_capacity = index_of(symbol_bytes)?;

    // The relocations.
    let mut relative = LinearGuard::new(Vec::<Rela>::new(), move |v| v.drop_with(alloc));
    let mut other = LinearGuard::new(Vec::<Rela>::new(), move |v| v.drop_with(alloc));
    let mut launcher_cells = LinearGuard::new(Vec::<u64>::new(), move |v| v.drop_with(alloc));
    let mut last: Option<u64> = None;
    for f in image.fixups.iter() {
        if last.map_or(false, |l| f.at <= l) {
            return Err(shape("fixups not sorted by address, or two at one address", f.at));
        }
        last = Some(f.at);
        if f.at % 8 != 0 || f.at < got.at || add(f.at, 8)? > init_end {
            return Err(shape("a fixup outside the writable file bytes, or not 8-aligned", f.at));
        }
        if f.at.checked_sub(words.at).is_some_and(|offset| offset < words.len) {
            return Err(shape("a fixup overlaps the launcher's word table", f.at));
        }
        match f.to {
            FixTo::Rebase { address, high8 } => {
                // RELATIVE's addend is the whole pointer, its tag included.
                let addend = i64::from_le_bytes(address.tagged(high8).to_le_bytes());
                relative.push(Rela { at: f.at, info: rel_relative, addend });
            }
            FixTo::DsoHandle => relative.push(Rela { at: f.at, info: rel_relative, addend: 0 }),
            FixTo::Import { index, addend } => {
                if index_of(u64::from(index))? >= n_imports {
                    return Err(shape("a fixup's import index past the image's imports", f.at));
                }
                let kind = if addend == 0 && f.at < got_end { rel_glob_dat } else { rel_abs64 };
                other.push(Rela { at: f.at, info: (add(u64::from(index), 1)? << 32) | kind, addend });
            }
            // The launcher's cell (the descriptor's pointer rows): no dynamic relocation.
            FixTo::Word { index } => {
                if index_of(u64::from(index))? >= image.words.len() {
                    return Err(shape("a fixup's word index past the image's words", f.at));
                }
                launcher_cells.push(f.at);
            }
        }
    }
    let mut static_tls = false;
    for t in image.tls.iter() {
        let (at, offset, kind, len) = match *t {
            TlsReloc::Desc { got_at, offset } => (got_at, offset, rel_tlsdesc, 16),
            TlsReloc::TpRel { got_at, offset } => {
                static_tls = true;
                (got_at, offset, rel_tls_tprel, 8)
            }
        };
        if at % 8 != 0 || at < got.at || add(at, len)? > got_end {
            return Err(shape("a TLS relocation's cell outside the Got, or not 8-aligned", at));
        }
        let first = image.fixups.partition_point(|f| f.at < at);
        if image.fixups.get(first).map_or(false, |f| f.at - at < len) {
            return Err(shape("a TLS relocation overlaps a pointer cell", at));
        }
        // Match native layout's zero-sized symbol at the template endpoint.
        if offset > tls_len {
            return Err(shape("a TLS relocation's offset past the TLS template", at));
        }
        let addend = i64::try_from(offset).map_err(|cause| SoError::Integer {
            what: "a TLS offset in a 64-bit signed addend", len: offset, at: Some(at), cause,
        })?;
        other.push(Rela { at, info: kind, addend });
    }
    // Imports are a subsequence of the strictly address-ordered fixups.
    if !image.tls.is_empty() {
        other.sort_unstable_by_key(|r| (r.at, r.info));
    }
    for (prior, next) in other.iter().zip(other.iter().skip(1)) {
        let width = if prior.info == rel_tlsdesc { 16 } else { 8 };
        if add(prior.at, width)? > next.at {
            return Err(shape("overlapping relocation cells", next.at));
        }
    }

    // The needed libraries: libc and libm first (matching macOS libSystem, which provides both
    // libc and IEEE-754 libm symbols that Rust code calls without an explicit `-lm`, and keeping
    // `dlsym(handle, ...)` on RTLD_LOCAL guest libraries able to resolve `log2`/`sin`/`fmod` etc.),
    // then each distinct soname in the image's order.
    let mut needed = LinearGuard::new(Vec::<&str>::from_slice(&[elf::LIBC, elf::LIBM]), move |v| v.drop_with(alloc));
    let mut seen = LinearGuard::new(Map::<&str, ()>::new(), |m| m.free());
    for library in image.libraries.iter() {
        if library.platform() != image.platform {
            return Err(SoError::Library { name: library.library().name });
        }
        let soname = library.install();
        if soname != elf::LIBC && soname != elf::LIBM && seen.try_insert(soname, ()).map_err(|e| SoError::Alloc(e.why))?.is_none() {
            needed.push(soname);
        }
    }

    // The image's regions as sections (index 0 is the null section).
    let mut shstr = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    shstr.push(0);
    let mut sections = LinearGuard::new(Vec::<(Option<Region>, Shdr)>::new(), move |v| v.drop_with(alloc));
    sections.push((None, Shdr::default()));
    for &(r, name, kind, flags, keep_empty) in REGION_SECTIONS.iter() {
        let p = region(r)?;
        if p.len == 0 && !keep_empty {
            continue;
        }
        let offset = if kind == SHT_NOBITS { init_end } else { p.at };
        let (start, limit) = if kind == SHT_NOBITS {
            (init_end, image.end)
        } else if flags & SHF_WRITE != 0 {
            (got.at, init_end)
        } else {
            (image.file_start, text_end)
        };
        if p.at < start || add(p.at, p.len)? > limit {
            return Err(shape("a section extends past its load", p.at));
        }
        let name = intern(&mut shstr, name.as_bytes())?;
        sections.push((Some(r), Shdr {
            name, kind, flags, addr: p.at, offset, size: p.len, align: alignment(p.align_log2, p.at)?, ..Shdr::default()
        }));
    }
    // The tables' indices: `.rela.dyn`, `.gnu.hash`, `.dynsym`, `.dynstr`, `.dynamic` follow.
    let section_limit = SoError::TooLarge { what: "the dynamic section indices", len: usize_to_u64(sections.len()) };
    let dynsym_index = u32::try_from(sections.len()).map_err(|cause| SoError::Integer {
        what: "the dynamic section indices", len: usize_to_u64(sections.len()), at: None, cause,
    })?.checked_add(2).ok_or(section_limit)?;
    let dynstr_index = dynsym_index.checked_add(1).ok_or(section_limit)?;

    // `.dynstr` and `.dynsym`: imports, then exports in bucket order.
    let mut dynstr = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    dynstr.push(0);
    let soname_at = intern(&mut dynstr, soname.as_bytes())?;
    let mut needed_at = LinearGuard::new(Vec::<u32>::try_with_capacity(needed.len()).map_err(SoError::Alloc)?, move |v| v.drop_with(alloc));
    for n in needed.iter() {
        needed_at.push(intern(&mut dynstr, n.as_bytes())?);
    }
    let mut dynsym = LinearGuard::new(Vec::<u8>::try_with_capacity(symbol_capacity)
        .map_err(SoError::Alloc)?, move |v| v.drop_with(alloc));
    dynsym.try_resize(index_of(SYM)?, 0).map_err(SoError::Alloc)?;
    for import in image.imports.iter() {
        let name = intern(&mut dynstr, import.name)?;
        let bind = if import.weak { STB_WEAK } else { STB_GLOBAL };
        sym(&mut dynsym, name, (bind << 4) | STT_NOTYPE, 0, 0);
    }
    let nbuckets = (n_exports32 / 4).max(1);
    let mask_words = (n_exports32 / 8 + u32::from(n_exports32 % 8 != 0)).next_power_of_two();
    // Stable counting sort by bucket. Forward insertion preserves the original
    // export index as the tie-breaker, even when two full hashes collide.
    let mut buckets = LinearGuard::new(Vec::<u32>::try_from_elem(0, index_of(u64::from(nbuckets))?)
        .map_err(SoError::Alloc)?, move |v| v.drop_with(alloc));
    let mut chains = LinearGuard::new(Vec::<u32>::try_with_capacity(n_exports).map_err(SoError::Alloc)?, move |v| v.drop_with(alloc));
    for &(name, _) in image.exports.iter() {
        let h = gnu_hash(name);
        chains.push(h);
        let b = u64::from(h % nbuckets);
        let count = buckets.get_mut(index_of(b)?).ok_or(shape("GNU hash bucket", b))?;
        *count += 1;
    }
    let mut start = 0u32;
    for count in buckets.iter_mut() {
        let len = *count;
        *count = start;
        start += len;
    }
    let mut order = LinearGuard::new(Vec::<(u32, u32, u32)>::try_from_elem((0, 0, 0), n_exports)
        .map_err(SoError::Alloc)?, move |v| v.drop_with(alloc));
    for (k, &h) in (0..n_exports32).zip(chains.iter()) {
        let b = h % nbuckets;
        let cursor = buckets.get_mut(index_of(u64::from(b))?).ok_or(shape("GNU hash bucket", u64::from(b)))?;
        let slot = u64::from(*cursor);
        *order.get_mut(index_of(slot)?).ok_or(shape("GNU hash slot", slot))? = (b, k, h);
        *cursor += 1;
    }
    // Reuse the histogram and cached hash storage for the on-disk tables.
    buckets.as_mut_slice().fill(0);
    chains.clear();
    for &(_, index, _) in order.iter() {
        let k = index_of(u64::from(index))?;
        let (name, at) = *image.exports.get(k).ok_or(shape("ELF export index", usize_to_u64(k)))?;
        let found = sections.iter().position(|(region, s)| region.is_some() && at.checked_sub(s.addr).map_or(false, |d| d < s.size));
        let found = found.or_else(|| sections.iter().position(|(region, s)| region.is_some() && at.checked_sub(s.addr) == Some(s.size)));
        let index = found.ok_or(shape("an export outside every region", at))?;
        let shndx = u16::try_from(index).map_err(|cause| SoError::Integer {
            what: "an export in a section past 16-bit st_shndx", len: usize_to_u64(index), at: Some(at), cause,
        })?;
        let (kind, value) = match sections.get(index).ok_or(shape("ELF export section", at))?.0 {
            Some(Region::Text) => (STT_FUNC, at),
            Some(Region::ThreadData | Region::ThreadZero) => (STT_TLS, at.checked_sub(tls_at).ok_or(shape("a TLS export before the template", at))?),
            None | Some(
                Region::Const | Region::EhFrame | Region::UnwindInfo | Region::Got | Region::Data
                | Region::Words | Region::Inits | Region::ThreadVars | Region::Zero,
            ) => (STT_OBJECT, at),
        };
        let name = intern(&mut dynstr, name)?;
        sym(&mut dynsym, name, (STB_GLOBAL << 4) | kind, shndx, value);
    }

    // `.gnu.hash`: header, bloom words, buckets, chains (glibc's `_dl_setup_hash` reads it so).
    let mut bloom = LinearGuard::new(Vec::<u64>::new(), move |v| v.drop_with(alloc));
    bloom.try_resize(index_of(u64::from(mask_words))?, 0).map_err(SoError::Alloc)?;
    let mut symbols = order.iter().zip(symoffset..=last_symbol).peekable();
    while let Some((&(b, _, h), index)) = symbols.next() {
        let word = u64::from((h / 64) % mask_words);
        let bits = bloom.get_mut(index_of(word)?).ok_or(shape("GNU bloom word", word))?;
        *bits |= (1u64 << (h % 64)) | (1u64 << ((h >> BLOOM_SHIFT) % 64));
        let bucket = buckets.get_mut(index_of(u64::from(b))?).ok_or(shape("GNU hash bucket", u64::from(b)))?;
        if *bucket == 0 {
            *bucket = index;
        }
        let last_in_bucket = symbols.peek().map_or(true, |(n, _)| n.0 != b);
        chains.push((h & !1) | u32::from(last_in_bucket));
    }
    drop(order);

    // Load 3 (`.rela.dyn`, `.gnu.hash`, `.dynsym`, `.dynstr`) right after the file bytes, at the
    // next free page of address space with its offset's congruence.
    let n_rela = add(usize_to_u64(relative.len()), usize_to_u64(other.len()))?;
    let rela_size = n_rela.checked_mul(RELA).ok_or(SoError::TooLarge { what: ".rela.dyn entries", len: n_rela })?;
    // Four header words, 64-bit bloom words, then 32-bit buckets and chains.
    let hash_len = 16 + 8 * u64::from(mask_words) + 4 * (u64::from(nbuckets) + u64::from(n_exports32));
    let tables_len = add(up(rela_size, 8)?, up(hash_len, 8)?)?;
    let capacity = add(tables_len, add(symbol_bytes, usize_to_u64(dynstr.len()))?)?;
    let mut meta = LinearGuard::new(Vec::<u8>::try_with_capacity(index_of(capacity)?)
        .map_err(SoError::Alloc)?, move |v| v.drop_with(alloc));
    for r in relative.iter().chain(other.iter()) {
        meta.extend_from_slice(&elf::rela(r.at, r.info, u64::from_le_bytes(r.addend.to_le_bytes())));
    }
    let rela_len = usize_to_u64(meta.len());
    let invalid = shape("ELF metadata alignment", usize_to_u64(meta.len()));
    bytes::pad(&mut meta, 8, invalid,
        SoError::Alloc)?;
    let hash_at = usize_to_u64(meta.len());
    bytes::u32(&mut meta, nbuckets);
    bytes::u32(&mut meta, symoffset);
    bytes::u32(&mut meta, mask_words);
    bytes::u32(&mut meta, BLOOM_SHIFT);
    for &w in bloom.iter() {
        bytes::u64(&mut meta, w);
    }
    for &b in buckets.iter() {
        bytes::u32(&mut meta, b);
    }
    for &c in chains.iter() {
        bytes::u32(&mut meta, c);
    }
    drop(bloom);
    drop(buckets);
    drop(chains);
    let invalid = shape("ELF metadata alignment", usize_to_u64(meta.len()));
    bytes::pad(&mut meta, 8, invalid,
        SoError::Alloc)?;
    let dynsym_at = usize_to_u64(meta.len());
    meta.extend_from_slice(&dynsym);
    let dynstr_at = usize_to_u64(meta.len());
    meta.extend_from_slice(&dynstr);
    let meta_len = usize_to_u64(meta.len());
    let meta_off = up(init_end, 8)?;
    let meta_vaddr = add(up(image.end, page)?, meta_off % page)?;
    let hash_addr = add(meta_vaddr, hash_at)?;
    let dynstr_addr = add(meta_vaddr, dynstr_at)?;
    let dynsym_addr = add(meta_vaddr, dynsym_at)?;

    // Load 4: `.dynamic`.
    let mut flags = DF_BIND_NOW;
    if static_tls {
        flags |= DF_STATIC_TLS;
    }
    let mut dyn_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    for &at in needed_at.iter() {
        dynamic(&mut dyn_bytes, DT_NEEDED, u64::from(at));
    }
    dynamic(&mut dyn_bytes, DT_SONAME, u64::from(soname_at));
    dynamic(&mut dyn_bytes, DT_GNU_HASH, hash_addr);
    dynamic(&mut dyn_bytes, DT_STRTAB, dynstr_addr);
    dynamic(&mut dyn_bytes, DT_SYMTAB, dynsym_addr);
    dynamic(&mut dyn_bytes, DT_STRSZ, usize_to_u64(dynstr.len()));
    dynamic(&mut dyn_bytes, DT_SYMENT, SYM);
    dynamic(&mut dyn_bytes, DT_RELA, meta_vaddr);
    dynamic(&mut dyn_bytes, DT_RELASZ, rela_len);
    dynamic(&mut dyn_bytes, DT_RELAENT, RELA);
    dynamic(&mut dyn_bytes, DT_RELACOUNT, usize_to_u64(relative.len()));
    dynamic(&mut dyn_bytes, DT_FLAGS, flags);
    dynamic(&mut dyn_bytes, DT_FLAGS_1, DF_1_NOW);
    dynamic(&mut dyn_bytes, DT_NULL, 0);
    let dyn_len = usize_to_u64(dyn_bytes.len());
    let dyn_off = up(add(meta_off, meta_len)?, 8)?;
    let dyn_vaddr = add(up(add(meta_vaddr, meta_len)?, page)?, dyn_off % page)?;
    add(dyn_vaddr, dyn_len)?;

    // The tables' sections, then `.shstrtab` and the section headers after everything loaded.
    let tables: [(&str, u32, u64, u64, u64, u64, u32, u32, u64, u64); 5] = [
        (".rela.dyn", SHT_RELA, SHF_ALLOC, meta_vaddr, meta_off, rela_len, dynsym_index, 0, 8, RELA),
        (".gnu.hash", SHT_GNU_HASH, SHF_ALLOC, hash_addr, add(meta_off, hash_at)?, hash_len, dynsym_index, 0, 8, 0),
        // `sh_info`: the first non-local symbol, after the null one.
        (".dynsym", SHT_DYNSYM, SHF_ALLOC, dynsym_addr, add(meta_off, dynsym_at)?, usize_to_u64(dynsym.len()), dynstr_index, 1, 8, SYM),
        (".dynstr", SHT_STRTAB, SHF_ALLOC, dynstr_addr, add(meta_off, dynstr_at)?, usize_to_u64(dynstr.len()), 0, 0, 1, 0),
        (".dynamic", SHT_DYNAMIC, SHF_ALLOC | SHF_WRITE, dyn_vaddr, dyn_off, dyn_len, dynstr_index, 0, 8, DYN),
    ];
    for &(name, kind, flags, addr, offset, size, link, info, align, entsize) in tables.iter() {
        let name = intern(&mut shstr, name.as_bytes())?;
        sections.push((None, Shdr { name, kind, flags, addr, offset, size, link, info, align, entsize }));
    }
    // `.dynstr`'s index was named (in `.dynsym`'s and `.dynamic`'s `sh_link`) before it was pushed.
    let measured = add(u64::from(dynstr_index), 2)?;
    if usize_to_u64(sections.len()) != measured {
        return Err(SoError::Remeasured { what: "the section count before .shstrtab", measured, written: usize_to_u64(sections.len()) });
    }
    let shstr_index = sections.len();
    let shstr_name = intern(&mut shstr, b".shstrtab")?;
    let shstr_off = add(dyn_off, dyn_len)?;
    sections.push((None, Shdr {
        name: shstr_name, kind: SHT_STRTAB, offset: shstr_off, size: usize_to_u64(shstr.len()), align: 1, ..Shdr::default()
    }));
    let shoff = up(add(shstr_off, usize_to_u64(shstr.len()))?, 8)?;
    let shnum = u16::try_from(sections.len()).map_err(|cause| SoError::Integer {
        what: "e_shnum's 16 bits", len: usize_to_u64(sections.len()), at: None, cause,
    })?;
    let shstrndx = u16::try_from(shstr_index).map_err(|cause| SoError::Integer {
        what: "e_shstrndx's 16 bits", len: usize_to_u64(shstr_index), at: None, cause,
    })?;

    // The program headers.
    let mut ph = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let rx = PF_R | PF_X;
    let rw = PF_R | PF_W;
    elf::phdr(&mut ph, PT_LOAD, rx, 0, 0, text_end, text_end, page);
    let file_len = init_end.checked_sub(got.at).ok_or(shape("the file ends before the Got", got.at))?;
    let mem_len = image.end.checked_sub(got.at).ok_or(shape("the image ends before the Got", got.at))?;
    elf::phdr(&mut ph, PT_LOAD, rw, got.at, got.at, file_len, mem_len, page);
    elf::phdr(&mut ph, PT_LOAD, PF_R, meta_off, meta_vaddr, meta_len, meta_len, page);
    elf::phdr(&mut ph, PT_LOAD, rw, dyn_off, dyn_vaddr, dyn_len, dyn_len, page);
    elf::phdr(&mut ph, PT_DYNAMIC, rw, dyn_off, dyn_vaddr, dyn_len, dyn_len, 8);
    if tls_len > 0 {
        let tls_align = alignment(tdata.align_log2.max(tbss.align_log2), tls_at)?;
        // A zero-file template may start beyond the last initialized byte.
        // Choose an in-file congruent offset across padding before .tbss.
        let offset = if tls_at > init_end {
            elf::tls_file_offset(0, tls_at, tls_align).filter(|&off| off <= init_end)
                .ok_or(shape("no congruent file offset for .tbss", tls_at))?
        } else {
            tls_at
        };
        elf::phdr(&mut ph, PT_TLS, PF_R, offset, tls_at, tdata.len, tls_len, tls_align);
    }
    if unwind.len > 0 {
        elf::phdr(&mut ph, PT_GNU_EH_FRAME, PF_R, unwind.at, unwind.at, unwind.len, unwind.len, 4);
    }
    if got.len > 0 {
        // Up to Data's page, so glibc's rounding down of the end keeps every Got page.
        let relro_len = data_at.checked_sub(got.at).ok_or(shape("Data starts before the Got", data_at))?;
        elf::phdr(&mut ph, PT_GNU_RELRO, PF_R, got.at, got.at, relro_len, relro_len, 1);
    }
    elf::phdr(&mut ph, PT_GNU_STACK, rw, 0, 0, 0, 0, 16);
    let phnum = u16::try_from(usize_to_u64(ph.len()) / PHDR).map_err(|cause| SoError::Integer {
        what: "ELF program header count", len: usize_to_u64(ph.len()) / PHDR, at: None, cause,
    })?;
    let header_end = add(EHDR, usize_to_u64(ph.len()))?;
    if header_end > text.at.min(image.file_start) {
        return Err(SoError::TooLarge { what: "the ELF header and program headers past the image's header room", len: header_end });
    }

    // The file.
    let shsize = SHDR.checked_mul(u64::from(shnum)).ok_or(SoError::TooLarge { what: "section headers", len: u64::from(shnum) })?;
    let total = add(shoff, shsize)?;
    let capacity = usize::try_from(total).map_err(|cause| SoError::Integer {
        what: "the shared object's file size", len: total, at: None, cause,
    })?;
    out.clear();
    out.try_reserve(capacity).map_err(SoError::Alloc)?;
    let mut header = LinearGuard::new(Vec::<u8>::with_capacity(index_of(SHDR.max(EHDR))?), move |v| v.drop_with(alloc));
    header.extend_from_slice(&ELF_IDENT);
    bytes::u16(&mut header, ET_DYN);
    bytes::u16(&mut header, arch.machine());
    bytes::u32(&mut header, EV_CURRENT);
    bytes::u64(&mut header, 0); // e_entry: none, a library
    bytes::u64(&mut header, EHDR); // e_phoff
    bytes::u64(&mut header, shoff);
    bytes::u32(&mut header, 0); // e_flags
    let field_size = |len: u64| u16::try_from(len).map_err(|cause| SoError::Integer {
        what: "ELF header entry size", len, at: None, cause,
    });
    bytes::u16(&mut header, field_size(EHDR)?);
    bytes::u16(&mut header, field_size(PHDR)?);
    bytes::u16(&mut header, phnum);
    bytes::u16(&mut header, field_size(SHDR)?);
    bytes::u16(&mut header, shnum);
    bytes::u16(&mut header, shstrndx);
    out.extend_from_slice(&header);
    out.extend_from_slice(&ph);
    out.resize(index_of(image.file_start)?, 0);
    out.extend_from_slice(&image.bytes);
    // RELA: each relocated cell's bytes are 0 (the value is the addend), and the launcher's
    // cells stay 0 until it writes them.
    let clear_word = |out: &mut [u8], at: u64| -> Result<(), SoError<'a>> {
        out.get_mut(index_of(at)?..).and_then(|tail| tail.get_mut(..8))
            .ok_or(shape("a relocation word outside the file", at))?.fill(0);
        Ok(())
    };
    for r in relative.iter().chain(other.iter()) {
        clear_word(out, r.at)?;
        if r.info == rel_tlsdesc {
            clear_word(out, add(r.at, 8)?)?;
        }
    }
    for &at in launcher_cells.iter() {
        clear_word(out, at)?;
    }
    out.resize(index_of(meta_off)?, 0);
    out.extend_from_slice(&meta);
    out.resize(index_of(dyn_off)?, 0);
    out.extend_from_slice(&dyn_bytes);
    out.extend_from_slice(&shstr);
    out.resize(index_of(shoff)?, 0);
    for (_, s) in sections.iter() {
        header.clear();
        s.write(&mut header);
        out.extend_from_slice(&header);
    }
    if usize_to_u64(out.len()) != total {
        return Err(SoError::Remeasured { what: "the shared object's bytes", measured: total, written: usize_to_u64(out.len()) });
    }
    if rela_size != rela_len {
        return Err(SoError::Remeasured { what: ".rela.dyn", measured: rela_size, written: rela_len });
    }
    Ok(())
}
