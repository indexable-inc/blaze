//! Export merges the native image (NATIVE.md 3.9, piece W9; main's rulings of 2026-11-16): the
//! program's native library image (blaze-native `layout::lay`, the same image the run path loads
//! as a dylib or ELF shared object) placed inside the exported Mach-O or ELF executable, so the
//! file runs with no blaze and no native library record beside it.
//!
//! # Where the image goes
//!
//! The image is moved as ONE block by one `shift` (image address + `shift` = the executable's
//! image offset), a multiple of the platform's page: its first byte after the header room
//! (`Image::file_start`) lands on the program's end (`Laid::end`). Every pc-relative reference
//! inside the image (a branch, an `adrp` to its GOT, a word stub) keeps its distance, so
//! `layout::lay`'s resolution stands and only the 64-bit pointers (the fixups) move. Two
//! segments/loads hold it: code and constants (`__NATIVE_TEXT` on Mach-O, an `r-x` `PT_LOAD` on
//! ELF; the image's own unwind bytes ride along unread) and writable data (`__NATIVE_DATA` on
//! Mach-O, an `rw-` `PT_LOAD` on ELF: GOT, data, words, initializers, thread-local descriptors
//! and templates, zero fill). In the file the block starts on the page after the program's file
//! bytes (the program's `__bss`/zero-fill takes no file bytes); its file offsets are its image
//! offsets less one constant ([`Merged::file_of`] / [`MergedElf::file_of`]).
//!
//! # What each part of the image becomes
//!
//! - A word (C calling Rust, NATIVE.md 3.4) becomes a direct address: word `i`'s cell and every
//!   `FixTo::Word { index: i }` cell (the BNL2 pointer rows) is a rebase (`R_AARCH64_RELATIVE`
//!   on ELF) to the Rust function the word names, found through `ProgramIn::exports` (sorted by
//!   name; the front end gives it from `#[no_mangle]` and `#[export_name]` items) and
//!   `Laid::placed`. No launcher writes anything.
//! - The initializers (`Inits`) become `__mod_init_func` on Mach-O and `DT_INIT_ARRAY` /
//!   `DT_INIT_ARRAYSZ` on ELF: the platform's loader runs them before `main`, after the
//!   libraries' own (the order of a normal executable, NATIVE.md 3.4).
//! - Thread-locals: on Mach-O, `__thread_vars` (descriptors whose thunk binds `__tlv_bootstrap`),
//!   `__thread_data`, `__thread_bss`, and `MH_HAS_TLV_DESCRIPTORS` coexist with Rust's indexed
//!   descriptor; on ELF, C's `.tdata`/`.tbss` and Rust's 8-byte `ROOT` share the executable's
//!   single `PT_TLS` (C at `[0, c_memsz)`, Rust `ROOT` after it in the zero-filled tail at
//!   `up(c_memsz, 8)`, so every `R_AARCH64_TLSDESC`/`R_AARCH64_TLS_TPREL64` offset is unchanged).
//! - Imports: on Mach-O, flat lookup (`BIND_SPECIAL_DYLIB_FLAT_LOOKUP`, NATIVE.md 3.5) among
//!   libSystem and `LC_LOAD_DYLIB` per distinct install name of `Image::libraries`; on ELF,
//!   `.dynsym` + `R_AARCH64_GLOB_DAT`/`R_AARCH64_ABS64` against `libc.so.6` and `DT_NEEDED` per
//!   distinct soname of `Image::libraries`.
//! - A program import the image defines (a Rust call to a C function of the image) binds to it
//!   directly: its GOT cell becomes a rebase (`R_AARCH64_RELATIVE` on ELF) and its row leaves the
//!   import table (`direct`), as the run path's `dlsym(handle, name)` finds the image's definition
//!   first.
//! - The unwind rows and frame entries (`Image::unwind`, `frames`, `eh_pointers`) go to
//!   eh_out.rs, which builds the file's ONE `__eh_frame` and ONE `__unwind_info` / `.eh_frame_hdr`
//!   from the Rust rows and these ([`crate::eh_out::Outside`]).

use core::fmt;

use blaze_code::record::Symbol;
use blaze_hash::cap::Map;
use blaze_native::Platform as NativePlatform;
use blaze_native::image::{Addr56, FixTo as NativeFix, Image, Placed, Region, TlsReloc};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, LinearGuard};

use crate::elf;
use crate::input::CExport;
use crate::layout::Laid;
use crate::macho::{self, Chain, ChainImport};
use crate::native_dylib::FLAT_LOOKUP;

/// The page both blocks of the image move by a multiple of (macOS on arm64).
const PAGE: u64 = macho::PAGE;
/// `S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS`.
const S_CODE: u32 = 0x8000_0000 | 0x400;
const S_REGULAR: u32 = 0x0;
const S_ZEROFILL: u32 = 0x1;
const S_MOD_INIT_FUNC_POINTERS: u32 = 0x9;
const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
/// `MH_HAS_TLV_DESCRIPTORS`.
const MH_HAS_TLV_DESCRIPTORS: u32 = 0x80_0000;
/// The segments' names (16 bytes at most, `segment_command_64::segname`).
pub(crate) const NATIVE_TEXT: &str = "__NATIVE_TEXT";
pub(crate) const NATIVE_DATA: &str = "__NATIVE_DATA";
/// The sections the two segments may hold, in order, as (region, name, flags, zero fill); an
/// empty region has none. The executable's header room counts every one (macho.rs
/// `command_room`, from [`CODE_SECTIONS`] and [`DATA_SECTIONS`]), never a hand count.
const CODE_PARTS: [(Region, &str, u32, bool); 2] = [(Region::Text, "__text", S_CODE, false), (Region::Const, "__const", S_REGULAR, false)];
const DATA_PARTS: [(Region, &str, u32, bool); 8] = [
    (Region::Got, "__got", S_REGULAR, false),
    (Region::Data, "__data", S_REGULAR, false),
    (Region::Words, "__blaze_words", S_REGULAR, false),
    (Region::Inits, "__mod_init_func", S_MOD_INIT_FUNC_POINTERS, false),
    (Region::ThreadVars, "__thread_vars", S_THREAD_LOCAL_VARIABLES, false),
    (Region::ThreadData, "__thread_data", S_THREAD_LOCAL_REGULAR, false),
    (Region::ThreadZero, "__thread_bss", S_THREAD_LOCAL_ZEROFILL, true),
    (Region::Zero, "__bss", S_ZEROFILL, true),
];
/// `__NATIVE_TEXT`'s sections at most.
pub(crate) const CODE_SECTIONS: usize = CODE_PARTS.len();
/// `__NATIVE_DATA`'s sections at most.
pub(crate) const DATA_SECTIONS: usize = DATA_PARTS.len();

/// Why a native image could not be merged into an executable. Indices name the image's own
/// tables (`Image::words`, `Image::libraries`), which the caller holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MergeError {
    /// Word `word` (`Image::words[word]`, a C name C code calls) names no function of
    /// `ProgramIn::exports`, or one the program does not place (NATIVE.md 3.4).
    RustWordMissing { word: u32 },
    /// A fixup's (import, addend) pair is missing from the sorted chained import rows.
    ImportRowMissing { index: u32, addend: i64, insertion: usize },
    /// Two items export one C name (Reference, abi, `no_mangle`: "the symbol ... is the
    /// identifier"; two of them collide at link time).
    TwoExports { first: Symbol, second: Symbol },
    /// `ProgramIn::exports` is not sorted by name at row `at` (the front end sorts it).
    ExportsUnsorted { at: u32 },
    /// Library `library` (`Image::libraries[library]`) was resolved for another platform than
    /// the executable's (NATIVE.md 3.5).
    Library { library: u32 },
    /// An image laid for another platform than the executable's.
    Platform,
    /// The image lacks region `region` (`layout::lay` lists every region, so this is a broken image).
    NoRegion { region: Region },
    /// The image's GOT does not start a page, so its two blocks could not move together.
    Unaligned { at: u64 },
    /// The image breaks a structural invariant (`what`) at image address `at`.
    Shape { what: &'static str, at: u64 },
    /// A number past its field.
    TooLarge { what: &'static str, len: u64 },
    /// A native count or index cannot be represented in the target integer.
    Integer { what: &'static str, len: u64, cause: core::num::TryFromIntError },
    /// Allocation failed while preparing the native image.
    Alloc(blaze_own::AllocFailure),
}

impl core::error::Error for MergeError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Integer { cause, .. } = self {
            Some(cause)
        } else if let Self::Alloc(cause) = self {
            Some(cause)
        } else {
            None
        }
    }
}

impl fmt::Display for MergeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            MergeError::RustWordMissing { word } => write!(
                f,
                "the native image's word {word} names a Rust function no `#[no_mangle]` or `#[export_name]` item of the program exports (NATIVE.md 3.4)"
            ),
            MergeError::ImportRowMissing { index, addend, insertion } => write!(
                f, "native import {index} with addend {addend} is missing at chained row {insertion}"
            ),
            MergeError::TwoExports { first, second } => write!(f, "functions {first} and {second} export one C name (Reference, abi: no_mangle)"),
            MergeError::ExportsUnsorted { at } => write!(f, "the program's C exports are not sorted by name at row {at}"),
            MergeError::Library { library } => write!(f, "the native image's library {library} was resolved for another platform than the executable's (NATIVE.md 3.5)"),
            MergeError::Platform => write!(f, "the native image was laid for another platform than the executable's"),
            MergeError::NoRegion { region } => write!(f, "the native image has no {region:?} region"),
            MergeError::Unaligned { at } => write!(f, "the native image's GOT at {at:#x} does not start a page"),
            MergeError::Shape { what, at } => write!(f, "the native image breaks {what} at {at:#x}"),
            MergeError::TooLarge { what, len } => write!(f, "{what} ({len:#x}) is past its field"),
            MergeError::Integer { what, len, cause } => write!(f, "{what} ({len:#x}) is past its field: {cause}"),
            MergeError::Alloc(cause) => write!(f, "preparing the native image: {cause}"),
        }
    }
}

/// One section of a native segment, at executable image offsets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Sect {
    pub name: &'static str,
    pub at: u64,
    pub len: u64,
    /// No file bytes (`S_ZEROFILL`, `S_THREAD_LOCAL_ZEROFILL`).
    pub zero: bool,
    pub align_log2: u32,
    pub flags: u32,
}

/// The image merged for Mach-O: where its blocks are, what the loader fixes in them, the import
/// rows and libraries they add, their sections. The executable writer (macho.rs `write_native`)
/// copies `bytes` and writes the rest.
#[blaze::linear]
pub struct Merged<'i> {
    /// Image address + `shift` = executable image offset.
    pub shift: u64,
    /// The image's file bytes (from `Image::file_start`).
    pub(crate) bytes: &'i [u8],
    /// `__NATIVE_TEXT`'s start and `__NATIVE_DATA`'s start (both on a page), the end of the
    /// file bytes and the end of the block (on a page), as executable image offsets.
    pub text_at: u64,
    pub data_at: u64,
    pub file_end: u64,
    pub end: u64,
    /// Sorted by address; binds count from the program's import rows that stay (`import` +
    /// `Laid::imports.len()` - `direct.len()`).
    pub(crate) fixups: Vec<(u64, Chain)>,
    /// The program's import rows the image defines, each with the executable address it binds
    /// to, sorted by row. macho.rs `chained` makes their slots rebases, drops the rows and
    /// numbers the rest in order (dyld resolves every row of the table at launch).
    pub(crate) direct: Vec<(u32, u64)>,
    /// The image's import rows (flat lookup), after the program's.
    pub(crate) imports: Vec<ChainImport<'i>>,
    /// Install names, distinct, in the image's order, libSystem left out (always first).
    pub libraries: Vec<String>,
    pub(crate) code: Vec<Sect>,
    pub(crate) data: Vec<Sect>,
    pub(crate) thread_vars: bool,
}

impl Merged<'_> {
    /// Releases the merge tables and every library name in the active allocator.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.fixups.free();
        self.direct.free();
        self.imports.free();
        self.libraries.drop_with_alloc_elems(alloc);
        self.code.free();
        self.data.free();
    }

    /// The image's import rows the executable binds.
    pub fn imports(&self) -> usize {
        self.imports.len()
    }

    /// The executable's import rows when the program has `program` of its own: those the image
    /// does not define, then the image's.
    /// Returns None for an inconsistent program count or an unrepresentable total.
    pub fn bound(&self, program: usize) -> Option<usize> {
        program.checked_sub(self.direct.len())?.checked_add(self.imports.len())
    }

    /// `mach_header_64::flags` the image adds.
    pub(crate) fn header_flags(&self) -> u32 {
        if self.thread_vars { MH_HAS_TLV_DESCRIPTORS } else { 0 }
    }

    /// The file offset of executable image offset `at`, the block's file start being `file`.
    pub(crate) fn file_of(&self, at: u64, file: u64) -> Result<u64, MergeError> {
        if at >= self.text_at { checked_offset(file, at - self.text_at, "a native file offset") } else { Ok(at) }
    }
}

/// One non-relative ELF relocation emitted for the merged native image (at executable offsets).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ElfRela {
    pub at: u64,
    pub kind: ElfRelaKind,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ElfRelaKind {
    /// `R_AARCH64_GLOB_DAT` (when `got && addend == 0`) or `R_AARCH64_ABS64`: `import` indexes
    /// [`MergedElf::imports`].
    Import { import: u32, addend: i64, got: bool },
    /// `R_AARCH64_TLSDESC` on a 16-byte GOT pair: symbol 0, addend = template offset.
    TlsDesc { offset: u64 },
    /// `R_AARCH64_TLS_TPREL64` on an 8-byte GOT cell: symbol 0, addend = template offset.
    TlsTpRel { offset: u64 },
}

/// Native C TLS template metadata on ELF (when `memsz > 0`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ElfTls {
    /// Start of `.tdata` (or `.tbss` when `.tdata` is empty) at executable image offset.
    pub vaddr: u64,
    /// `.tdata` length (bytes in file).
    pub filesz: u64,
    /// `.tdata` + `.tbss` length (bytes in memory).
    pub memsz: u64,
    /// Required power-of-two alignment (`1 << max(tdata.align_log2, tbss.align_log2)`).
    pub align: u64,
}

/// Native `DT_INIT_ARRAY` metadata on ELF (when `Region::Inits` is non-empty).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ElfInits {
    pub vaddr: u64,
    pub len: u64,
}

/// One external symbol imported by the native ELF image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ElfImport<'i> {
    pub name: &'i [u8],
    pub weak: bool,
}

/// The image merged for ELF arm64: where its two loads sit, its relative and dynamic
/// relocations, its imports, `DT_NEEDED` sonames, optional `DT_INIT_ARRAY`, and optional C TLS
/// template. The executable writer (`elf::write_native`) copies `bytes` and writes the rest.
#[blaze::linear]
pub struct MergedElf<'i> {
    /// Image address + `shift` = executable image offset.
    pub shift: u64,
    /// The image's file bytes (from `Image::file_start`).
    pub(crate) bytes: &'i [u8],
    /// Native text (`r-x`) and data (`rw-`) load starts, end of file bytes, and end in memory.
    pub text_at: u64,
    pub data_at: u64,
    pub file_end: u64,
    pub end: u64,
    /// Program import rows defined by the native image: `(program_row, target_vaddr)`, sorted.
    pub(crate) direct: Vec<(u32, u64)>,
    /// External imports of the native image, in `Image::imports` order.
    pub(crate) imports: Vec<ElfImport<'i>>,
    /// `R_AARCH64_RELATIVE` entries `(r_offset, r_addend)`, sorted by `r_offset`.
    pub(crate) relative: Vec<(u64, u64)>,
    /// Non-relative relocations (`GLOB_DAT`, `ABS64`, `TLSDESC`, `TLS_TPREL64`), sorted by `at`.
    pub(crate) other: Vec<ElfRela>,
    /// Distinct `DT_NEEDED` sonames in image order, `libc.so.6`, `libm.so.6`, and `libgcc_s.so.1` excluded.
    pub libraries: Vec<String>,
    /// `DT_INIT_ARRAY` / `DT_INIT_ARRAYSZ` when `Region::Inits` is non-empty.
    pub(crate) inits: Option<ElfInits>,
    /// Native C TLS template when `.tdata` / `.tbss` is non-empty.
    pub(crate) tls: Option<ElfTls>,
    /// True when any `TlsReloc::TpRel` is present (`DF_STATIC_TLS`).
    pub(crate) static_tls: bool,
}

impl MergedElf<'_> {
    /// Releases the merge tables and every library name in the active allocator.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.direct.free();
        self.imports.free();
        self.relative.free();
        self.other.free();
        self.libraries.drop_with_alloc_elems(alloc);
    }

    /// The image's external import symbols.
    pub fn imports(&self) -> usize {
        self.imports.len()
    }

    /// The executable's bound external symbols when the program has `program` of its own.
    /// Returns None for an inconsistent program count or an unrepresentable total.
    pub fn bound(&self, program: usize) -> Option<usize> {
        program.checked_sub(self.direct.len())?.checked_add(self.imports.len())
    }

    /// The file offset of executable image offset `at`, the block's file start being `file`.
    pub(crate) fn file_of(&self, at: u64, file: u64) -> Result<u64, MergeError> {
        if at >= self.text_at { checked_offset(file, at - self.text_at, "a native file offset") } else { Ok(at) }
    }
}

fn u64_of_usize(n: usize, what: &'static str) -> Result<u64, MergeError> {
    u64::try_from(n).map_err(|cause| MergeError::Integer { what, len: u64::MAX, cause })
}

fn u32_of_usize(n: usize, what: &'static str) -> Result<u32, MergeError> {
    u32::try_from(n).map_err(|cause| MergeError::Integer { what, len: u64::try_from(n).unwrap_or(u64::MAX), cause })
}

fn usize_of_u32(n: u32, what: &'static str) -> Result<usize, MergeError> {
    usize::try_from(n).map_err(|cause| MergeError::Integer { what, len: u64::from(n), cause })
}

/// The install names (macOS) or sonames (Linux) of `image`'s libraries: distinct, in the image's
/// order, with the platform's base libraries (`libSystem.B.dylib` on macOS; `libc.so.6`,
/// `libm.so.6`, and `libgcc_s.so.1` on Linux, always first) left out. Computed once, before layout,
/// since header / dynamic room depends on them.
pub fn libraries(image: &Image<'_>) -> Result<Vec<String>, MergeError> using alloc: Alloc<'_> {
    let bases: &[&str] = match image.platform {
        NativePlatform::MacosArm64 => &[macho::LIB_SYSTEM],
        NativePlatform::LinuxArm64 | NativePlatform::LinuxX86_64 => &[elf::LIBC, elf::LIBM, elf::LIBGCC_S],
    };
    let mut seen = LinearGuard::new(Map::<&str, ()>::new(), |m| m.free());
    let mut paths = LinearGuard::new(Vec::<String>::new(), |v| v.drop_with_alloc_elems(alloc));
    for (k, library) in image.libraries.iter().enumerate() {
        if library.platform() != image.platform {
            return Err(MergeError::Library { library: u32_of_usize(k, "a library index")? });
        }
        let install = library.install();
        if bases.contains(&install) || seen.try_insert(install, ()).map_err(|e| MergeError::Alloc(e.why))?.is_some() {
            continue;
        }
        paths.try_reserve(1).map_err(MergeError::Alloc)?;
        let path = LinearGuard::new(String::try_from_str(install).map_err(MergeError::Alloc)?, |s| s.free());
        paths.push(LinearGuard::dismiss(path));
    }
    Ok(LinearGuard::dismiss(paths))
}

fn check_exports(exports: &[CExport<'_>]) -> Result<(), MergeError> {
    for (k, (first, second)) in exports.iter().zip(exports.iter().skip(1)).enumerate() {
        match first.name.cmp(second.name) {
            core::cmp::Ordering::Less => {}
            core::cmp::Ordering::Equal => return Err(MergeError::TwoExports { first: first.symbol, second: second.symbol }),
            core::cmp::Ordering::Greater => return Err(MergeError::ExportsUnsorted { at: u32_of_usize(k + 1, "an export row")? }),
        }
    }
    Ok(())
}

struct Blocks {
    shift: u64,
    text_at: u64,
    data_at: u64,
    file_end: u64,
    end: u64,
    got_at: u64,
    got_end: u64,
    init_end: u64,
}

fn checked_offset(at: u64, offset: u64, what: &'static str) -> Result<u64, MergeError> {
    at.checked_add(offset).ok_or(MergeError::TooLarge { what, len: u64::MAX })
}

fn word_cell(at: u64, index: usize) -> Result<u64, MergeError> {
    let index = u64_of_usize(index, "a word cell index")?;
    let offset = index.checked_mul(8).ok_or(MergeError::TooLarge { what: "a word cell offset", len: index })?;
    checked_offset(at, offset, "a native word cell")
}

/// The descriptor and the symbol lookup tables must agree with the same image
/// whether it is merged into an executable or loaded as a shared library.
pub(crate) fn check_native_tables<E>(
    image: &Image<'_>,
    data: &Placed,
    words: &Placed,
    inits: &Placed,
    init_end: u64,
    shape: impl Fn(&'static str, u64) -> E,
) -> Result<(), E> {
    if crate::par::usize_to_u64(image.words.len()).checked_mul(8) != Some(words.len)
        || (words.len != 0 && words.at % 8 != 0)
    {
        return Err(shape("native word table size or alignment", words.at));
    }
    if inits.len != u64::from(image.inits) * 8 || (inits.len != 0 && inits.at % 8 != 0) {
        return Err(shape("native initializer table size or alignment", inits.at));
    }
    let mut end = data.at.checked_add(data.len).ok_or_else(|| shape("native data end", data.at))?;
    for table in [words, inits] {
        if table.len != 0 {
            end = table.at.checked_add(table.len)
                .filter(|&limit| table.at >= end && limit <= init_end)
                .ok_or_else(|| shape("native table overlaps data or exceeds file bytes", table.at))?;
        }
    }
    let mut previous = None;
    for &(name, at) in image.exports.iter() {
        if name.is_empty() || name.contains(&0) {
            return Err(shape("empty native export name or embedded NUL", at));
        }
        if previous.is_some_and(|prior| prior >= name) {
            return Err(shape("native exports not strictly sorted", at));
        }
        previous = Some(name);
    }
    Ok(())
}

fn place_blocks(laid: &Laid<'_, '_>, image: &Image<'_>, page: u64) -> Result<Blocks, MergeError> {
    if !page.is_power_of_two() {
        return Err(MergeError::Shape { what: "native page size is not a power of two", at: page });
    }
    let got = image.region(Region::Got).ok_or(MergeError::NoRegion { region: Region::Got })?;
    if got.at % page != 0 || image.file_start % page != 0 {
        return Err(MergeError::Unaligned { at: got.at });
    }
    if laid.end % page != 0 {
        return Err(MergeError::Unaligned { at: laid.end });
    }
    let shift = laid.end.checked_sub(image.file_start).ok_or(MergeError::TooLarge { what: "the native image's header room", len: image.file_start })?;
    let bytes_len = u64_of_usize(image.bytes.len(), "the native image's bytes")?;
    let init_end = checked_offset(image.file_start, bytes_len, "the native image's file bytes")?;
    let text_at = laid.end;
    let data_at = checked_offset(got.at, shift, "the shifted native GOT")?;
    let got_end = checked_offset(got.at, got.len, "the native GOT end")?;
    let file_end = checked_offset(init_end, shift, "the shifted native file end")?;
    let shifted_end = checked_offset(image.end, shift, "the shifted native image end")?;
    let end = crate::error::aligned(shifted_end, page)
        .ok_or(MergeError::TooLarge { what: "the page-aligned native image end", len: shifted_end })?;
    if got.at < image.file_start || got_end > init_end || init_end > image.end {
        return Err(MergeError::Shape { what: "native GOT or file bytes outside the image", at: got.at });
    }
    let mut previous_end = image.file_start;
    for (index, p) in image.regions.iter().enumerate() {
        // Image::region returns the first match, including empty rows. At most
        // twelve distinct regions can precede the first duplicate.
        if image.regions.iter().take(index).any(|other| other.region == p.region) {
            return Err(MergeError::Shape { what: "duplicate native region", at: p.at });
        }
        if p.len == 0 {
            continue;
        }
        let (start, limit) = match p.region {
            Region::Text | Region::Const | Region::EhFrame | Region::UnwindInfo => (image.file_start, got.at),
            Region::Got | Region::Data | Region::Words | Region::Inits | Region::ThreadVars | Region::ThreadData => (got.at, init_end),
            Region::ThreadZero | Region::Zero => (init_end, image.end),
        };
        let region_end = checked_offset(p.at, p.len, "a native region end")?;
        if p.at < previous_end || p.at < start || region_end > limit {
            return Err(MergeError::Shape { what: "overlapping native regions or a region outside its segment", at: p.at });
        }
        // A page-sized shift can break a region's stronger alignment.
        let align = 1u64.checked_shl(u32::from(p.align_log2))
            .ok_or(MergeError::Shape { what: "native region alignment exponent", at: p.at })?;
        if p.at % align != 0 || shift % align != 0 {
            return Err(MergeError::Shape { what: "misaligned original or shifted native region", at: p.at });
        }
        previous_end = region_end;
    }
    let words = image.region(Region::Words).ok_or(MergeError::NoRegion { region: Region::Words })?;
    let inits = image.region(Region::Inits).ok_or(MergeError::NoRegion { region: Region::Inits })?;
    let data = image.region(Region::Data).ok_or(MergeError::NoRegion { region: Region::Data })?;
    check_native_tables(image, data, words, inits, init_end, |what, at| MergeError::Shape { what, at })?;
    Ok(Blocks { shift, text_at, data_at, file_end, end, got_at: got.at, got_end, init_end })
}

fn resolve_words(
    laid: &Laid<'_, '_>,
    image: &Image<'_>,
    exports: &[CExport<'_>],
    strip_underscore: bool,
) -> Result<Vec<u64>, MergeError> using alloc: Alloc<'_> {
    let mut word_at = LinearGuard::new(Vec::try_with_capacity(image.words.len()).map_err(MergeError::Alloc)?, |v| v.free());
    // Placement order is unrelated to export order. Index only exported symbols and
    // keep their first placement, as in the single-word lookup.
    let multiple = image.words.len() > 1;
    let capacity = if multiple { exports.len() } else { 0 };
    let mut homes = LinearGuard::new(Map::<Symbol, Option<u64>>::try_with_capacity(capacity).map_err(MergeError::Alloc)?, |m| m.free());
    if multiple {
        for export in exports {
            let _ = homes.try_insert(export.symbol, None).map_err(|e| MergeError::Alloc(e.why))?;
        }
        for p in laid.placed.iter() {
            if let Some(slot) = homes.get_mut(&p.symbol) {
                if slot.is_none() {
                    *slot = Some(p.at);
                }
            }
        }
    }
    for (k, &word) in image.words.iter().enumerate() {
        let missing = MergeError::RustWordMissing { word: u32_of_usize(k, "a word index")? };
        let name = if strip_underscore { word.strip_prefix(b"_").ok_or(missing)? } else { word };
        let i = match exports.binary_search_by(|e| e.name.cmp(name)) {
            Ok(i) => i,
            Err(_insertion_point) => return Err(missing),
        };
        let symbol = exports.get(i).ok_or(missing)?.symbol;
        let at = if multiple {
            homes.get(&symbol).copied().flatten()
        } else {
            laid.placed.iter().find(|p| p.symbol == symbol).map(|p| p.at)
        };
        word_at.push(at.ok_or(missing)?);
    }
    Ok(LinearGuard::dismiss(word_at))
}

fn resolve_direct(
    laid: &Laid<'_, '_>,
    image: &Image<'_>,
    shift: u64,
    add_underscore: bool,
) -> Result<Vec<(u32, u64)>, MergeError> using alloc: Alloc<'_> {
    let mut direct = LinearGuard::new(Vec::new(), |v| v.free());
    let mut mangled = LinearGuard::new(Vec::new(), |v| v.free());
    for (k, import) in laid.imports.iter().enumerate() {
        let needle: &[u8] = if add_underscore {
            if let Some(rest) = import.name.as_bytes().strip_prefix(&[blaze_native::resolve::VERBATIM]) {
                rest
            } else {
                mangled.clear();
                mangled.try_push(b'_').map_err(|e| MergeError::Alloc(e.why))?;
                mangled.try_extend_from_slice(import.name.as_bytes()).map_err(MergeError::Alloc)?;
                mangled.as_slice()
            }
        } else {
            import.name.as_bytes().strip_prefix(&[blaze_native::resolve::VERBATIM]).unwrap_or(import.name.as_bytes())
        };
        if let Ok(i) = image.exports.binary_search_by(|&(name, _)| name.cmp(needle)) {
            let export = image.exports.get(i).ok_or(MergeError::Shape {
                what: "missing native export row", at: u64_of_usize(i, "a native export row")?,
            })?;
            let at = checked_offset(export.1, shift, "a shifted native export")?;
            direct.try_push((u32_of_usize(k, "a program import row")?, at)).map_err(|e| MergeError::Alloc(e.why))?;
        }
    }
    Ok(LinearGuard::dismiss(direct))
}

/// Places a macOS `image` after `laid` and turns its fixups, words, imports and regions into the
/// Mach-O executable's terms (the module's doc says how). `exports` is `ProgramIn::exports`;
/// `libraries` is [`libraries`]'s answer for `image`.
pub fn merge<'i>(
    laid: &Laid<'_, '_>,
    image: &'i Image<'_>,
    exports: &[CExport<'_>],
    libraries: Vec<String>,
) -> Result<Merged<'i>, MergeError> using alloc: Alloc<'_> {
    let libraries = LinearGuard::new(libraries, |v| v.drop_with_alloc_elems(alloc));
    if image.platform != NativePlatform::MacosArm64 {
        return Err(MergeError::Platform);
    }
    if !image.tls.is_empty() {
        return Err(MergeError::Shape { what: "ELF TLS relocations in a Mach-O image", at: image.file_start });
    }
    check_exports(exports)?;
    let region = |r: Region| image.region(r).map(|p| (p.at, p.len, u32::from(p.align_log2))).ok_or(MergeError::NoRegion { region: r });
    let blocks = place_blocks(laid, image, PAGE)?;
    let shift = blocks.shift;

    // Each word's Rust function, by name (Mach-O names carry the platform's `_`).
    let word_at = LinearGuard::new(resolve_words(laid, image, exports, true)?, |v| v.free());

    // Import rows: one per distinct (import, addend), in that order.
    let mut rows = LinearGuard::new(Vec::new(), |v| v.free());
    for f in image.fixups.iter() {
        if let NativeFix::Import { index, addend } = f.to {
            rows.try_push((index, addend)).map_err(|e| MergeError::Alloc(e.why))?;
        }
    }
    rows.sort_unstable();
    crate::layout::dedup_by(&mut rows, |a, b| a == b);
    // The program's imports the image defines: bound to the definition, moved (`exports` of
    // the image are sorted by their mangled name).
    let direct = LinearGuard::new(resolve_direct(laid, image, shift, true)?, |v| v.free());
    let unbound = laid.imports.len().checked_sub(direct.len())
        .ok_or(MergeError::Shape { what: "more direct bindings than program imports", at: shift })?;
    let first_row = u32_of_usize(unbound, "a chained import base")?;
    let mut imports = LinearGuard::new(Vec::try_with_capacity(rows.len()).map_err(MergeError::Alloc)?, |v| v.free());
    for &(index, addend) in rows.iter() {
        let idx = usize_of_u32(index, "an import index of the native image")?;
        let row = image.imports.get(idx).ok_or(MergeError::TooLarge { what: "an import index of the native image", len: u64::from(index) })?;
        imports.push(ChainImport { lead: b"", name: row.name, ordinal: FLAT_LOOKUP, weak: row.weak, addend });
    }

    // The fixups: the image's, moved; then each word's cell, a rebase to its function.
    let (words_at, _, _) = region(Region::Words)?;
    let count = image.fixups.len().checked_add(image.words.len())
        .ok_or(MergeError::TooLarge { what: "native fixup count", len: u64::MAX })?;
    let mut fixups = LinearGuard::new(Vec::try_with_capacity(count).map_err(MergeError::Alloc)?, |v| v.free());
    // An executable image offset as a chained rebase's 36-bit target, refused where it is made.
    let target36 = |offset: u64| macho::Target36::new(offset).ok_or(MergeError::TooLarge { what: macho::REBASE_TOO_FAR, len: offset });
    for f in image.fixups.iter() {
        let to = match f.to {
            // The tag stays; the image address moves by `shift`.
            NativeFix::Rebase { address, high8 } => Chain::Rebase {
                target: target36(checked_offset(address.get(), shift, "a shifted native rebase")?)?, high8,
            },
            // The enclosing executable's header stays at offset 0.
            NativeFix::DsoHandle => Chain::Rebase { target: macho::Target36::ZERO, high8: 0 },
            NativeFix::Import { index, addend } => {
                let k = rows.binary_search(&(index, addend))
                    .map_err(|insertion| MergeError::ImportRowMissing { index, addend, insertion })?;
                let row = checked_offset(u64::from(first_row), u64_of_usize(k, "an import row")?, "a chained import index")?;
                let import = u32::try_from(row)
                    .map_err(|cause| MergeError::Integer { what: "a chained import index", len: row, cause })?;
                Chain::Bind { import }
            }
            NativeFix::Word { index } => {
                let idx = usize_of_u32(index, "a Rust word index of the native image")?;
                let at = word_at.get(idx).ok_or(MergeError::RustWordMissing { word: index })?;
                Chain::Rebase { target: target36(*at)?, high8: 0 }
            }
        };
        let at = checked_offset(f.at, shift, "a shifted native fixup")?;
        if at % 4 != 0 || at < blocks.data_at || checked_offset(at, 8, "a shifted native fixup end")? > blocks.file_end {
            return Err(MergeError::Shape { what: "a fixup outside writable file bytes or not 4-aligned", at: f.at });
        }
        fixups.push((at, to));
    }
    for (k, &at) in word_at.iter().enumerate() {
        let cell = word_cell(words_at, k)?;
        if cell < blocks.got_at || checked_offset(cell, 8, "a native word cell end")? > blocks.init_end {
            return Err(MergeError::Shape { what: "a word cell outside writable file bytes", at: cell });
        }
        let moved = checked_offset(cell, shift, "a shifted native word cell")?;
        fixups.push((moved, Chain::Rebase { target: target36(at)?, high8: 0 }));
    }
    fixups.sort_unstable_by_key(|&(at, _)| at);
    for (first, second) in fixups.iter().zip(fixups.iter().skip(1)) {
        if second.0.saturating_sub(first.0) < 8 {
            return Err(MergeError::Shape { what: "overlapping native chained fixups", at: second.0 });
        }
    }

    // The sections, at executable offsets; empty regions have none.
    let mut code = LinearGuard::new(Vec::new(), |v| v.free());
    let mut data = LinearGuard::new(Vec::new(), |v| v.free());
    for (r, name, flags, zero) in CODE_PARTS {
        let (at, len, align_log2) = region(r)?;
        if len > 0 {
            let at = checked_offset(at, shift, "a shifted native section")?;
            checked_offset(at, len, "a shifted native section end")?;
            code.push(Sect { name, at, len, zero, align_log2, flags });
        }
    }
    let mut thread_vars = false;
    for (r, name, flags, zero) in DATA_PARTS {
        let (at, len, align_log2) = region(r)?;
        if len > 0 {
            thread_vars |= r == Region::ThreadVars;
            let at = checked_offset(at, shift, "a shifted native section")?;
            checked_offset(at, len, "a shifted native section end")?;
            data.push(Sect { name, at, len, zero, align_log2, flags });
        }
    }

    Ok(Merged {
        shift,
        bytes: &image.bytes,
        text_at: blocks.text_at,
        data_at: blocks.data_at,
        file_end: blocks.file_end,
        end: blocks.end,
        fixups: LinearGuard::dismiss(fixups),
        direct: LinearGuard::dismiss(direct),
        imports: LinearGuard::dismiss(imports),
        libraries: LinearGuard::dismiss(libraries),
        code: LinearGuard::dismiss(code),
        data: LinearGuard::dismiss(data),
        thread_vars,
    })
}

/// Places a Linux arm64 `image` after `laid` and turns its fixups, words, imports, initializers
/// and TLS relocations into the ELF executable's terms (the module's doc says how). `exports` is
/// `ProgramIn::exports`; `libraries` is [`libraries`]'s answer for `image`.
pub fn merge_elf<'i>(
    laid: &Laid<'_, '_>,
    image: &'i Image<'_>,
    exports: &[CExport<'_>],
    libraries: Vec<String>,
) -> Result<MergedElf<'i>, MergeError> using alloc: Alloc<'_> {
    let libraries = LinearGuard::new(libraries, |v| v.drop_with_alloc_elems(alloc));
    if !image.platform.is_linux() {
        return Err(MergeError::Platform);
    }
    check_exports(exports)?;
    let region = |r: Region| image.region(r).ok_or(MergeError::NoRegion { region: r });
    let blocks = place_blocks(laid, image, elf::ElfArch::of_native(image.platform).page())?;
    let shift = blocks.shift;
    let got_at = blocks.got_at;
    let got_end = blocks.got_end;
    let init_end = blocks.init_end;

    let thread_vars = region(Region::ThreadVars)?;
    if thread_vars.len != 0 {
        return Err(MergeError::Shape { what: "Mach-O __thread_vars descriptors in an ELF image", at: thread_vars.at });
    }

    // Native C TLS template: ThreadData then ThreadZero.
    let tdata = region(Region::ThreadData)?;
    let tbss = region(Region::ThreadZero)?;
    let tls_at = if tdata.len > 0 { tdata.at } else { tbss.at };
    let tdata_end = checked_offset(tdata.at, tdata.len, "the native ThreadData end")?;
    let tls_end = if tbss.len > 0 {
        checked_offset(tbss.at, tbss.len, "the native ThreadZero end")?
    } else if tdata.len > 0 {
        tdata_end
    } else {
        tls_at
    };
    let tls_len = tls_end.checked_sub(tls_at)
        .ok_or(MergeError::Shape { what: "native TLS end before its start", at: tls_at })?;
    if !image.tls.is_empty() && tls_len == 0 {
        return Err(MergeError::Shape { what: "TLS relocations with no TLS template", at: tls_at });
    }
    let tls = if tls_len > 0 {
        let log2 = tdata.align_log2.max(tbss.align_log2);
        if log2 > 16 {
            return Err(MergeError::TooLarge { what: "a TLS alignment past a 64 KiB page", len: u64::from(log2) });
        }
        if tdata.len > 0 && (tdata.at < got_at || tdata_end > init_end) {
            return Err(MergeError::Shape { what: "ThreadData outside writable file bytes", at: tdata.at });
        }
        let vaddr = checked_offset(tls_at, shift, "the shifted native TLS template")?;
        checked_offset(tls_end, shift, "the shifted native TLS end")?;
        Some(ElfTls { vaddr, filesz: tdata.len, memsz: tls_len, align: 1u64 << log2 })
    } else {
        None
    };

    // Initializers: `DT_INIT_ARRAY` / `DT_INIT_ARRAYSZ` when non-empty. When `laid.native_inits_at`
    // reserves a trailing slice inside `laid.inits` (program has both Rust `.init_array` statics
    // and native C `Region::Inits`), redirect every fixup inside `Region::Inits` into that slice
    // so the ELF carries one contiguous `DT_INIT_ARRAY`.
    let inits_reg = region(Region::Inits)?;
    let inits_end = checked_offset(inits_reg.at, inits_reg.len, "the native Inits end")?;
    let inits = if inits_reg.len > 0 {
        let vaddr = checked_offset(inits_reg.at, shift, "the shifted native Inits address")?;
        Some(ElfInits { vaddr, len: inits_reg.len })
    } else {
        None
    };
    let native_inits_dest = laid.native_inits_at;
    if let Some(dest) = native_inits_dest {
        let Some((laid_at, laid_len)) = laid.inits else {
            return Err(MergeError::Shape { what: "native_inits_at without laid.inits", at: dest });
        };
        let dest_end = checked_offset(dest, inits_reg.len, "the native Inits destination end")?;
        let laid_end = checked_offset(laid_at, laid_len, "the reserved initializer array end")?;
        if inits_reg.len == 0 || dest % 8 != 0 || dest < laid_at || dest_end != laid_end || laid_end > laid.end {
            return Err(MergeError::Shape { what: "native Inits past reserved laid.inits tail", at: dest });
        }
    }
    let fixup_vaddr = |at: u64| {
        if let Some(dest) = native_inits_dest.filter(|_| (inits_reg.at..inits_end).contains(&at)) {
            checked_offset(dest, at - inits_reg.at, "a redirected native initializer")
        } else {
            checked_offset(at, shift, "a shifted native fixup")
        }
    };

    // ELF C names carry no leading underscore.
    let word_at = LinearGuard::new(resolve_words(laid, image, exports, false)?, |v| v.free());
    let direct = LinearGuard::new(resolve_direct(laid, image, shift, false)?, |v| v.free());
    let mut imports = LinearGuard::new(Vec::try_with_capacity(image.imports.len()).map_err(MergeError::Alloc)?, |v| v.free());
    for imp in image.imports.iter() {
        imports.push(ElfImport { name: imp.name, weak: imp.weak });
    }

    let words_reg = region(Region::Words)?;
    let count = image.fixups.len().checked_add(image.words.len())
        .ok_or(MergeError::TooLarge { what: "native fixup count", len: u64::MAX })?;
    let mut relative = LinearGuard::new(Vec::try_with_capacity(count).map_err(MergeError::Alloc)?, |v| v.free());
    let mut other = LinearGuard::new(Vec::new(), |v| v.free());
    for f in image.fixups.iter() {
        if f.at % 8 != 0 || f.at < got_at || checked_offset(f.at, 8, "a native fixup end")? > init_end {
            return Err(MergeError::Shape { what: "a fixup outside writable file bytes, or not 8-aligned", at: f.at });
        }
        let target_at = fixup_vaddr(f.at)?;
        match f.to {
            NativeFix::Rebase { address, high8 } => {
                let target = checked_offset(address.get(), shift, "a shifted native rebase")?;
                let moved = Addr56::new(target)
                    .ok_or(MergeError::TooLarge { what: "a rebase target past 56 bits", len: target })?;
                relative.push((target_at, moved.tagged(high8)));
            }
            // The enclosing executable's ELF header stays at vaddr 0 (matching `elf.rs`'s
            // `__dso_handle`), distinct from an ordinary zero-valued `Rebase` which moves by `shift`.
            NativeFix::DsoHandle => relative.push((target_at, 0)),
            NativeFix::Import { index, addend } => {
                let idx = usize_of_u32(index, "an import index of the native image")?;
                if idx >= image.imports.len() {
                    return Err(MergeError::TooLarge { what: "an import index of the native image", len: u64::from(index) });
                }
                other.try_push(ElfRela { at: target_at, kind: ElfRelaKind::Import { import: index, addend, got: f.at < got_end } }).map_err(|e| MergeError::Alloc(e.why))?;
            }
            NativeFix::Word { index } => {
                let idx = usize_of_u32(index, "a Rust word index of the native image")?;
                let at = word_at.get(idx).ok_or(MergeError::RustWordMissing { word: index })?;
                relative.push((target_at, *at));
            }
        }
    }
    for (k, &at) in word_at.iter().enumerate() {
        let cell = word_cell(words_reg.at, k)?;
        if cell % 8 != 0 || cell < got_at || checked_offset(cell, 8, "a native word cell end")? > init_end {
            return Err(MergeError::Shape { what: "a word cell outside writable file bytes", at: cell });
        }
        relative.push((checked_offset(cell, shift, "a shifted native word cell")?, at));
    }
    let mut static_tls = false;
    for t in image.tls.iter() {
        let (at, offset, len, kind) = match *t {
            TlsReloc::Desc { got_at: cell, offset } => (cell, offset, 16u64, ElfRelaKind::TlsDesc { offset }),
            TlsReloc::TpRel { got_at: cell, offset } => {
                static_tls = true;
                (cell, offset, 8u64, ElfRelaKind::TlsTpRel { offset })
            }
        };
        if at % 8 != 0 || at < got_at || checked_offset(at, len, "a native TLS relocation end")? > got_end {
            return Err(MergeError::Shape { what: "a TLS relocation's cell outside the Got, or not 8-aligned", at });
        }
        // A zero-sized TLS symbol can name the end of the template.
        if offset > tls_len {
            return Err(MergeError::Shape { what: "a TLS relocation's offset past the TLS template", at });
        }
        other.try_push(ElfRela { at: checked_offset(at, shift, "a shifted native TLS relocation")?, kind }).map_err(|e| MergeError::Alloc(e.why))?;
    }
    relative.sort_unstable_by_key(|&(at, _)| at);
    for (first, second) in relative.iter().zip(relative.iter().skip(1)) {
        if first.0 == second.0 {
            return Err(MergeError::Shape { what: "two relative relocations at one cell", at: second.0 });
        }
    }
    other.sort_unstable_by_key(|r| r.at);
    // Both lists are 8-aligned. A descriptor owns its second cell too.
    let mut relatives = relative.iter().peekable();
    let mut previous_end = 0;
    for r in other.iter() {
        let width = match r.kind {
            ElfRelaKind::TlsDesc { .. } => 16,
            ElfRelaKind::TlsTpRel { .. } | ElfRelaKind::Import { .. } => 8,
        };
        let end = checked_offset(r.at, width, "a native relocation end")?;
        while matches!(relatives.peek(), Some(next) if next.0 < r.at) {
            let _ = relatives.next();
        }
        if r.at < previous_end || matches!(relatives.peek(), Some(next) if next.0 < end) {
            return Err(MergeError::Shape { what: "overlapping native ELF relocations", at: r.at });
        }
        previous_end = end;
    }

    Ok(MergedElf {
        shift,
        bytes: &image.bytes,
        text_at: blocks.text_at,
        data_at: blocks.data_at,
        file_end: blocks.file_end,
        end: blocks.end,
        direct: LinearGuard::dismiss(direct),
        imports: LinearGuard::dismiss(imports),
        relative: LinearGuard::dismiss(relative),
        other: LinearGuard::dismiss(other),
        libraries: LinearGuard::dismiss(libraries),
        inits,
        tls,
        static_tls,
    })
}

/// Hand-laid images (the shape blaze-native `layout::lay` gives, as blaze-export's
/// tests/native_dylib.rs builds one) merged into a hand-laid program. Rules quoted: NATIVE.md 3.4
/// ("the launcher fills word i"; in an executable, a direct address), 3.9 ("`__blaze_inits`
/// become `__mod_init_func`, imports join with flat lookup ... the unwind rows of both go to one
/// `__unwind_info`"); libunwind reads a DWARF-mode entry's FDE at that offset of THE `__eh_frame`
/// (`<mach-o/compact_unwind_encoding.h>`: "UNWIND_ARM64_DWARF_SECTION_OFFSET").
#[cfg(test)]
mod tests {
    use blaze_code::record::Symbol;
    use blaze_native::Platform as NativePlatform;
    use blaze_native::image::{EhPointer, FixTo, Fixup, Frame, Image, Import, Placed, Region};
    use blaze_native::libraries::{Library, LibraryKind, Linked, Source, source};
    use blaze_native::unwind::Row;
    use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

    use super::{MergeError, merge};
    use crate::eh_out::{Outside, eh_sections_with};
    use crate::error::ExportError;
    use crate::input::{CExport, Platform};
    use crate::layout::{Laid, Placed as Home};
    use crate::macho::{Chain, PAGE};
    use crate::native_dylib::FLAT_LOOKUP;

    use blaze_code::a64::RET;

    const START: u64 = 0x4000;
    /// Where the hand-laid program ends (a page): the image's code lands here.
    const PROGRAM_END: u64 = 0x10000;
    const SHIFT: u64 = PROGRAM_END - START;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    /// `-l<name>` linked as the SDK's stub states (blaze-native libraries.rs: a macOS
    /// library's install name is its stub's, read).
    fn mac_dylib(name: &'static str, stub: &'static [u8]) -> Linked<'static> {
        let Ok(Source::Stub(at)) = source(NativePlatform::MacosArm64, Library { kind: LibraryKind::Dylib, name }) else { panic!("`{name}` is named by its stub") };
        at.linked(stub).unwrap_or_else(|e| panic!("the stub of `{name}`: {e}"))
    }

    fn put32(bytes: &mut [u8], i: usize, value: u32) {
        bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn u32_at(b: &[u8], at: usize) -> u32 {
        u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
    }

    fn u16_at(b: &[u8], at: usize) -> u16 {
        u16::from_le_bytes([b[at], b[at + 1]])
    }

    /// Two functions (`_c_entry` at 0x4000, `_c_callback` at 0x4004); an eh_frame of 32 bytes
    /// whose one FDE (at 0x4010) covers `_c_callback` with a pc-relative `pc_begin` at 0x4018;
    /// rows: `_c_entry` compact with a personality through the GOT cell 0x8000 and an LSDA at
    /// 0x4008 (in the eh_frame's bytes, only an address here), `_c_callback` DWARF mode at
    /// FDE offset 8; one word `_rust_six` (and with `word_pointer` a C pointer cell to it at
    /// 0xC020), one init at 0xC038, imports `_puts` and `_weak_hook` (+8).
    fn image(word_pointer: bool) -> Image<'static> using alloc: Alloc<'static> {
        // These buffers move directly into blaze_native::image::Image.
        let rows: [(Region, u64, u64, u8); 12] = [
            (Region::Text, 0x4000, 8, 2),
            (Region::Const, 0x4008, 0, 0),
            (Region::EhFrame, 0x4008, 32, 3),
            (Region::UnwindInfo, 0x4028, 0, 2),
            (Region::Got, 0x8000, 8, 3),
            (Region::Data, 0xC000, 48, 3),
            (Region::Words, 0xC030, 8, 3),
            (Region::Inits, 0xC038, 8, 3),
            (Region::ThreadVars, 0xC040, 0, 3),
            (Region::ThreadData, 0xC040, 0, 0),
            (Region::ThreadZero, 0xC040, 0, 0),
            (Region::Zero, 0xC040, 16, 3),
        ];
        let mut regions = Vec::with_capacity(rows.len());
        for (region, at, len, align_log2) in rows {
            regions.push(Placed { region, at, len, align_log2 });
        }
        let mut bytes = Vec::from_elem(0, 0xC040 - 0x4000);
        put32(&mut bytes, 0x00, RET);
        put32(&mut bytes, 0x04, RET);
        put32(&mut bytes, 0x08, 4); // minimal CIE with a zero id
        put32(&mut bytes, 0x10, 20); // the FDE's length
        put32(&mut bytes, 0x14, 12); // distance back to the CIE
        put32(&mut bytes, 0x18, u32::from_le_bytes((0x4004i32 - 0x4018).to_le_bytes())); // pc_begin, as lay wrote it
        let first = if word_pointer { FixTo::Word { index: 0 } } else { FixTo::rebase(0x4000) };
        let mut libraries = Vec::with_capacity(2);
        libraries.push(mac_dylib("c", b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n"));
        libraries.push(mac_dylib("c++", b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libc++.1.dylib'\n...\n"));
        Image {
            platform: NativePlatform::MacosArm64,
            regions,
            bytes,
            file_start: START,
            end: 0xC050,
            fixups: Vec::from_slice(&[
                Fixup { at: 0x8000, to: FixTo::Import { index: 0, addend: 0 } },
                Fixup { at: 0xC020, to: first },
                Fixup { at: 0xC028, to: FixTo::Import { index: 1, addend: 8 } },
                Fixup { at: 0xC038, to: FixTo::rebase(0x4004) },
            ]),
            tls: Vec::new(),
            imports: Vec::from_slice(&[
                Import { name: b"_puts", weak: false },
                Import { name: b"_weak_hook", weak: true },
            ]),
            exports: Vec::from_slice(&[
                (b"___blaze_native_v1".as_slice(), 0xC000),
                (b"_c_entry".as_slice(), 0x4000),
            ]),
            words: Vec::from_slice(&[b"_rust_six".as_slice()]),
            inits: 1,
            descriptor_at: 0xC000,
            libraries,
            unwind: Vec::from_slice(&[
                Row { start: 0x4000, length: 4, encoding: 0x0400_0000, personality: Some(0x8000), lsda: Some(0x4008) },
                Row { start: 0x4004, length: 4, encoding: 0x0300_0000 | 8, personality: None, lsda: None },
            ]),
            frames: Vec::from_slice(&[Frame { at: 0x4010, len: 24, start: 0x4004, range: 4 }]),
            eh_pointers: Vec::from_slice(&[EhPointer { at: 0x4018, width: 4, to: 0x4004, minus: 0x4018 }]),
        }
    }

    /// A program of one placed function per `placed` (symbol, offset), ending at
    /// [`PROGRAM_END`], with one C import of its own (`_exit`).
    fn laid(placed: &[(Symbol, u64)]) -> Laid<'static, 'static> using alloc: Alloc<'_> {
        let mut homes = Vec::with_capacity(placed.len());
        for &(symbol, at) in placed {
            homes.push(Home { symbol, at, len: 4, tier: None, folded: false });
        }
        let mut imports = Vec::new();
        imports.push(crate::layout::Import { symbol: Symbol::of_name("exit"), name: "exit", weak: false });
        Laid {
            _alloc: core::marker::PhantomData,
            page: PAGE,
            text_at: START,
            text: Vec::new(),
            deferred_text_len: 0,
            overflow_at: 0,
            overflow_len: 0,
            const_at: 0x8000,
            konst: Vec::new(),
            got_at: 0x8000,
            fn_got_at: 0,
            fn_got_count: 0,
            data_at: 0xC000,
            data: Vec::new(),
            zero_at: 0xC000,
            zero_len: 0,
            end: PROGRAM_END,
            imports,
            fixups: Vec::new(),
            entry: START,
            placed: homes,
            placed_data: Vec::new(),
            placed_sections: Vec::new(),
            regular_const_end: 0x8000,
            regular_data_end: 0xC000,
            placed_member: Vec::new(),
            tables_room: 0x8000 - START,
            inits: None,
            native_inits_at: None,
            has_tls: false,
            tls_count: 0,
            veneers: 0,
        }
    }

    #[test]
    fn native_dylib_rejects_inconsistent_tables_and_word_fixups() -> crate::TestResult {
        use crate::native_dylib::{DylibError, write};
        let alloc = alloc();
        with alloc = alloc {
            let mut img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let mut out = LinearGuard::new(Vec::new(), |v| v.free());
            let id = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
            img.inits = u32::MAX;
            assert!(matches!(write(&img, id, &mut out),
                Err(DylibError::Shape { what: "native initializer table size or alignment", at: 0xC038 })));
            img.inits = 1;
            img.regions[7].at = 0xC040;
            assert!(matches!(write(&img, id, &mut out),
                Err(DylibError::Shape { what: "native table overlaps data or exceeds file bytes", at: 0xC040 })));
            img.regions[7].at = 0xC038;
            img.fixups.as_mut_slice().last_mut().ok_or("missing initializer")?.at = 0xC030;
            assert!(matches!(write(&img, id, &mut out),
                Err(DylibError::Shape { what: "a fixup overlaps the launcher's word table", at: 0xC030 })));
        }
        Ok(())
    }

    #[test]
    fn native_regions_must_be_unique_and_stay_aligned() {
        let alloc = alloc();
        with alloc = alloc {
            let mut img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let program = LinearGuard::new(laid(&[]), |v| v.free());
            assert!(super::place_blocks(&program, &img, PAGE).is_ok());
            // The GOT at 0x8000 moves to 0x14000.
            img.regions[4].align_log2 = 15;
            assert!(super::place_blocks(&program, &img, PAGE).is_err());
            img.regions[4].align_log2 = 64;
            assert!(super::place_blocks(&program, &img, PAGE).is_err());
            img.regions[4].align_log2 = 3;
            img.regions[1].region = Region::Text;
            assert!(super::place_blocks(&program, &img, PAGE).is_err());
        }
    }

    fn exports() -> [CExport<'static>; 1] {
        [CExport { name: b"rust_six", symbol: Symbol::of_name("rust_six") }]
    }

    #[test]
    fn elf_tls_accepts_zero_size_endpoint_only_up_to_template_end() -> Result<(), MergeError> {
        use blaze_native::image::TlsReloc;
        let alloc = alloc();
        with alloc = alloc {
            let mut img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            img.platform = NativePlatform::LinuxX86_64;
            img.words[0] = b"rust_six";
            img.regions[4].len = 16; // GOT import followed by TPREL.
            img.regions[10].len = 8; // .tbss occupies half of the old .bss.
            img.regions[11].at = 0xC048;
            img.regions[11].len = 8;
            img.tls.push(TlsReloc::TpRel { got_at: 0x8008, offset: 8 });
            let program = LinearGuard::new(laid(&[(Symbol::of_name("rust_six"), 0x5000)]), |v| v.free());
            super::merge_elf(&program, &img, &exports(), Vec::new())?.free();
            img.tls[0] = TlsReloc::TpRel { got_at: 0x8008, offset: 9 };
            assert_eq!(super::merge_elf(&program, &img, &exports(), Vec::new()).map(|m| m.free()).err(),
                Some(MergeError::Shape { what: "a TLS relocation's offset past the TLS template", at: 0x8008 }));
        }
        Ok(())
    }

    #[test]
    fn native_words_follow_word_order_and_first_placement() -> Result<(), MergeError> {
        let alloc = alloc();
        with alloc = alloc {
            let mut img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            img.words.push(b"_rust_two");
            let six = Symbol::of_name("rust_six");
            let two = Symbol::of_name("rust_two");
            let names = [CExport { name: b"rust_six", symbol: six }, CExport { name: b"rust_two", symbol: two }];
            let program = LinearGuard::new(laid(&[(two, 0x4100), (six, 0x5000), (two, 0x5100)]), |v| v.free());
            let words = LinearGuard::new(super::resolve_words(&program, &img, &names, true)?, |v| v.free());
            assert_eq!(&words[..], &[0x5000, 0x4100]);
            let partial = LinearGuard::new(laid(&[(six, 0x5000)]), |v| v.free());
            assert_eq!(super::resolve_words(&partial, &img, &names, true).map(|v| v.free()).err(),
                Some(MergeError::RustWordMissing { word: 1 }));
        }
        Ok(())
    }

    #[test]
    fn word_becomes_direct_address() -> Result<(), MergeError> {
        let alloc = alloc();
        with alloc = alloc {
            let img = LinearGuard::new(image(true), |i| i.drop_with(alloc));
            let program = LinearGuard::new(laid(&[(Symbol::of_name("rust_six"), 0x5000)]), |v| v.free());
            let libs = super::libraries(&img)?;
            let m = LinearGuard::new(merge(&program, &img, &exports(), libs)?, |v| v.free());
            assert_eq!(m.shift, SHIFT);
            let find = |at: u64| m.fixups.iter().find(|f| f.0 == at).map(|f| f.1);
            assert_eq!(find(0xC030 + SHIFT), Chain::untagged(0x5000), "word 0's cell is the Rust function's address");
            assert_eq!(find(0xC020 + SHIFT), Chain::untagged(0x5000), "a C pointer to a Rust function is its address");
            assert!(m.fixups.windows(2).all(|w| w[0].0 < w[1].0), "fixups sorted by address");
            // Control: no export of that name, the word is refused by its index.
            let libs = super::libraries(&img)?;
            assert_eq!(merge(&program, &img, &[], libs).map(|m| m.free()).err(), Some(MergeError::RustWordMissing { word: 0 }));
        }
        Ok(())
    }

    #[test]
    fn merged_program_has_init_and_import() -> Result<(), MergeError> {
        let alloc = alloc();
        with alloc = alloc {
            let img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let program = LinearGuard::new(laid(&[(Symbol::of_name("rust_six"), 0x5000)]), |v| v.free());
            let libs = super::libraries(&img)?;
            let m = LinearGuard::new(merge(&program, &img, &exports(), libs)?, |v| v.free());
            let init = m.data.iter().find(|s| s.name == "__mod_init_func").ok_or(MergeError::NoRegion { region: Region::Inits })?;
            assert_eq!((init.at, init.len, init.flags), (0xC038 + SHIFT, 8, 0x9));
            assert_eq!(m.imports.len(), 2);
            assert!(m.imports.iter().all(|i| i.ordinal == FLAT_LOOKUP), "every native import binds by flat lookup");
            assert_eq!((m.imports[1].name, m.imports[1].weak, m.imports[1].addend), (&b"_weak_hook"[..], true, 8));
            assert_eq!(m.fixups.iter().find(|f| f.0 == 0x8000 + SHIFT).map(|f| f.1), Some(Chain::Bind { import: 1 }), "rows count after the program's own");
            assert_eq!(m.fixups.iter().find(|f| f.0 == 0xC038 + SHIFT).map(|f| f.1), Chain::untagged(0x4004 + SHIFT));
            // libSystem (for `c`) is the executable's own first library: not repeated.
            assert_eq!(m.libraries.len(), 1);
            assert_eq!(m.libraries[0].as_str(), "/usr/lib/libc++.1.dylib");
            assert_eq!((m.text_at, m.data_at), (PROGRAM_END, 0x8000 + SHIFT));
        }
        Ok(())
    }

    #[test]
    fn two_exports_of_one_name_refused() -> Result<(), MergeError> {
        let alloc = alloc();
        with alloc = alloc {
            let img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let program = LinearGuard::new(laid(&[]), |v| v.free());
            let two = [
                CExport { name: b"rust_six", symbol: Symbol::of_name("a::rust_six") },
                CExport { name: b"rust_six", symbol: Symbol::of_name("b::rust_six") },
            ];
            let libs = super::libraries(&img)?;
            let e = merge(&program, &img, &two, libs).map(|m| m.free()).err();
            assert_eq!(e, Some(MergeError::TwoExports { first: Symbol::of_name("a::rust_six"), second: Symbol::of_name("b::rust_six") }));
        }
        Ok(())
    }

    /// A program import the image defines binds to it directly and leaves the import table; the
    /// image's binds number after the rows left. Control: an import the image does not define
    /// stays a row and the image's binds start after both.
    #[test]
    fn program_import_the_image_defines_is_direct() -> Result<(), MergeError> {
        let alloc = alloc();
        with alloc = alloc {
            let img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let with = |name: &'static str| {
                let mut program = LinearGuard::new(laid(&[(Symbol::of_name("rust_six"), 0x5000)]), |v| v.free());
                program.imports.push(crate::layout::Import { symbol: Symbol::of_name(name), name, weak: false });
                let libs = super::libraries(&img)?;
                let m = LinearGuard::new(merge(&program, &img, &exports(), libs)?, |v| v.free());
                let first = m.fixups.iter().find(|f| f.0 == 0x8000 + SHIFT).map(|f| f.1);
                Ok::<_, MergeError>((m.direct.len(), m.direct.first().copied(), first, m.bound(program.imports.len())))
            };
            let (rows, direct, first, bound) = with("c_entry")?;
            assert_eq!((rows, direct), (1, Some((1u32, 0x4000 + SHIFT))), "the program's `c_entry` row binds to the image's `_c_entry`, moved");
            assert_eq!(first, Some(Chain::Bind { import: 1 }), "the image's rows follow the one program row left");
            assert_eq!(bound, Some(3), "`exit`, then the image's two");
            let (rows, _, first, bound) = with("c_elsewhere")?;
            assert_eq!(rows, 0, "control: a name the image does not define stays an import");
            assert_eq!(first, Some(Chain::Bind { import: 2 }));
            assert_eq!(bound, Some(4));
        }
        Ok(())
    }

    #[test]
    fn native_eh_pointer_must_fit_the_copied_region() {
        let alloc = alloc();
        with alloc = alloc {
            let mut img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let program = LinearGuard::new(laid(&[]), |v| v.free());
            // The copied region is 0x4008..0x4028. Even the following terminator is off limits.
            for (at, width) in [(0x4007, 4), (0x4024, 8), (0x4028, 4), (0x4018, 2)] {
                img.eh_pointers[0].at = at;
                img.eh_pointers[0].width = width;
                let outside = Outside { image: &img, shift: SHIFT };
                match eh_sections_with(&program, &[], None, Platform::MacosArm64, Some(&outside)) {
                    Err(ExportError::Native(MergeError::Shape { at: bad, .. })) => assert_eq!(bad, at),
                    Err(e) => panic!("unexpected native unwind error {e:?}"),
                    Ok(sections) => {
                        sections.free();
                        panic!("accepted invalid native unwind field at {at:#x} of width {width}");
                    }
                }
            }
        }
    }

    /// The image's rows join the file's ONE `__unwind_info` and its eh_frame the ONE
    /// `__eh_frame` (main's ruling (a)). Control: without the image's rows (`None`), the native
    /// function has no entry and the personality array is empty: a C++ throw in it would find
    /// no handler.
    #[test]
    fn native_rows_join_the_one_unwind_info() -> crate::TestResult {
        let alloc = alloc();
        with alloc = alloc {
            let img = LinearGuard::new(image(false), |i| i.drop_with(alloc));
            let program = LinearGuard::new(laid(&[]), |v| v.free());
            let outside = Outside { image: &img, shift: SHIFT };
            let eh = LinearGuard::new(eh_sections_with(&program, &[], None, Platform::MacosArm64, Some(&outside))?, |v| v.free());
            let u = &eh.unwind_info;
            assert_eq!(u32_at(u, 16), 1, "one personality, the image's");
            let personality_at = usize::try_from(u32_at(u, 12))?;
            assert_eq!(u64::from(u32_at(u, personality_at)), 0x8000 + SHIFT, "named by its GOT cell, moved");
            // First-level entry 0, its regular page, the entries (function offset, encoding).
            let index_at = usize::try_from(u32_at(u, 20))?;
            let page_at = usize::try_from(u32_at(u, index_at + 4))?;
            assert_eq!(u32_at(u, page_at), 2, "a regular page");
            let entries_at = page_at + usize::from(u16_at(u, page_at + 4));
            let count = usize::from(u16_at(u, page_at + 6));
            let mut dwarf = None;
            for k in 0..count {
                if u64::from(u32_at(u, entries_at + 8 * k)) == 0x4004 + SHIFT {
                    dwarf = Some(u32_at(u, entries_at + 8 * k + 4));
                }
            }
            let dwarf = dwarf.ok_or("missing entry for C function")?;
            assert_eq!(dwarf & 0x0F00_0000, 0x0300_0000, "DWARF mode");
            let fde = usize::try_from(dwarf & 0x00FF_FFFF)?;
            // The FDE is the image's, copied into the one eh_frame; its pc_begin re-encoded.
            assert_eq!(u32_at(&eh.eh_frame, fde), 20, "the entry's offset reaches the image's FDE");
            let field = eh.eh_frame_at + crate::par::usize_to_u64(fde) + 8;
            let pc_begin = i32::from_le_bytes(u32_at(&eh.eh_frame, fde + 8).to_le_bytes());
            assert_eq!(i128::from(field) + i128::from(pc_begin), i128::from(0x4004 + SHIFT), "pc_begin reaches the moved function");

            // Control: the image's rows dropped.
            let bare = LinearGuard::new(eh_sections_with(&program, &[], None, Platform::MacosArm64, None)?, |v| v.free());
            let b = &bare.unwind_info;
            assert_eq!(u32_at(b, 16), 0, "control: no personality");
            let mut covered = 0;
            if b.len() > 28 {
                let index_at = usize::try_from(u32_at(b, 20))?;
                let indexes = u32_at(b, 24);
                if indexes > 1 {
                    let page_at = usize::try_from(u32_at(b, index_at + 4))?;
                    let entries_at = page_at + usize::from(u16_at(b, page_at + 4));
                    for k in 0..usize::from(u16_at(b, page_at + 6)) {
                        covered += usize::from(u64::from(u32_at(b, entries_at + 8 * k)) == 0x4004 + SHIFT);
                    }
                }
            }
            assert_eq!(covered, 0, "control: the C function is not covered without the image's rows");
        }
        Ok(())
    }
}
