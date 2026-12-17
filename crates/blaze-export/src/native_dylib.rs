//! The program's native library record as a Mach-O `MH_DYLIB` for arm64 macOS (NATIVE.md 3.1,
//! 3.4, 3.5, 3.6, 3.10; piece W4): headers and load commands placed around a
//! [`blaze_native::image::Image`] that `blaze_native::layout::lay` already laid out at
//! image-relative addresses. Nothing here moves a byte of the image: every region keeps its
//! address, file offset equals address up to the end of initialized data, and only the fixup
//! slots are rewritten into dyld's chained form.
//!
//! PUBLIC SIGNATURE (W7 makes the record with it, W8 loads it, W9 reads the same image):
//!
//! ```text
//! pub enum DylibError<'a> {
//!     NotMac,                                         // image.platform is not MacosArm64
//!     Library { name: &'a str },                      // a library resolved for another platform
//!     TooLarge { what: &'static str, len: u64 },      // a field of the format too narrow
//!     Slot { what: &'static str, value: u64, at: u64 }, // a chained slot's value its field cannot hold
//!     Alloc(blaze_own::AllocFailure),                   // the output could not be reserved
//!     Runner { what: &'static str, error: crate::RunnerError },
//!     IncompleteWorker { what: &'static str },
//!     Integer { what: &'static str, len: u64, at: Option<u64>, cause: core::num::TryFromIntError },
//!     Identifier { len: usize, cause: blaze_hex::DecodeError },                      // not 64 lowercase hex digits
//!     TlsRelocs { count: usize },                     // ELF TLS relocations in a Mach-O image
//!     Shape { what: &'static str, at: u64 },          // the image breaks a promise of image.rs
//!     HeaderRoom { need: u64, room: u64 },
//! }
//! pub const FLAT_LOOKUP: u16;   // 0xFFFE: every import's ordinal (BIND_SPECIAL_DYLIB_FLAT_LOOKUP)
//! pub const MIN_MACOS: u32;     // 0x000E_0000: macOS 14.0 in LC_BUILD_VERSION
//! pub fn write<'a>(image: &Image<'a>, identifier: &str, out: &mut Vec<u8>)
//!     -> Result<(), DylibError<'a>> using alloc: Alloc<'_>;
//! ```
//!
//! The file, in order (`<mach-o/loader.h>`, `<mach-o/fixup-chains.h>`, `<mach-o/nlist.h>`):
//!
//! | segment | sections | protection |
//! |---|---|---|
//! | `__TEXT` | `__text`, `__const`, `__eh_frame`, `__unwind_info` | r-x; the header and load commands in the image's first 0x4000 bytes |
//! | `__DATA_CONST` | `__got` | rw-, read-only once dyld has bound it (`SG_READ_ONLY`); absent when the Got is empty |
//! | `__DATA` | `__data` (the descriptor `__blaze_native_v1` first), `__blaze_words`, `__blaze_inits`, `__thread_vars`, `__thread_data`, `__thread_bss`, `__bss` | rw- |
//! | `__LINKEDIT` | none | r--: chained fixups, export trie, function starts (empty), symbols of the exports, the signature last |
//!
//! Load commands: the segments, `LC_ID_DYLIB` (the identifier), one `LC_LOAD_DYLIB` per distinct
//! install name (libSystem first, then the image's libraries in order), `LC_DYLD_CHAINED_FIXUPS`
//! (`DYLD_CHAINED_PTR_64_OFFSET` slots, `DYLD_CHAINED_IMPORT_ADDEND64` rows, every row's ordinal
//! `FLAT_LOOKUP`, its weak bit from `Import::weak`), `LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`,
//! `LC_DYSYMTAB`, `LC_UUID` (a digest of the content), `LC_BUILD_VERSION` (macOS 14.0, sdk 0),
//! `LC_FUNCTION_STARTS` (empty), `LC_CODE_SIGNATURE` ([`crate::sign::sign`], not a main binary).
//!
//! Decided here:
//! - No `__mod_init_func`: the members' initializers are `__blaze_inits`, which the launcher runs
//!   after it has filled the words (NATIVE.md 3.4); dlopen runs only the libraries' own.
//! - `__got` is `S_REGULAR`, not `S_NON_LAZY_SYMBOL_POINTERS`: its cells are imports, local
//!   rebases and Rust words alike, and chained fixups need no indirect symbol table.
//! - Imports with an addend get their own row (`DYLD_CHAINED_IMPORT_ADDEND64` holds it), appended
//!   after the image's imports in (import, addend) order; the slot's 8-bit inline addend stays 0.
//! - A `FixTo::Word` fixup (a C data word holding a Rust function's address) gets no dynamic
//!   fixup: the descriptor's pointer rows list its cell (BNL2, blaze-native descriptor.rs) and the
//!   launcher writes it with the function's one address, its slot's thunk.
//! - The chained-fixup encoder is macho.rs's (`chained_fixups`), shared with the executable
//!   writer; the unwind tables are already inside the image (W3 writes them with
//!   `blaze_native::unwind`, the writer P10 shares): this file writes no unwind table.
//!
//! Determinism (NATIVE.md 3.10): the bytes are a function of the image and the identifier: no
//! path but the install names, exports in the image's name order, imports in its order, the
//! UUID a digest of the content, the signature's identifier the record's hex id.

use blaze_hash::cap::Map;
use blaze_ids::Hasher;
use blaze_native::Platform;
use blaze_native::image::{FixTo, Image, Placed, Region};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::bytes;
use crate::par::usize_to_u64;
use crate::commands::{Command, Commands, CommandsError, Header, Section, Segment};
use crate::macho::{self, Chain, ChainError, ChainImport, ChainSeg, ImportRows, PAGE};
use crate::sign;

/// Why the image could not be written as a dylib; each names the thing and the rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DylibError<'a> {
    /// The image is not for arm64 macOS (NATIVE.md 3.1: Mach-O on macOS; Linux is W5's).
    NotMac,
    /// A library of the image resolved for another platform than macOS: its install name is
    /// no Mach-O load command's (NATIVE.md 3.5).
    Library { name: &'a str },
    /// A value does not fit the format's field `what` (chained fixups' widths, 32-bit offsets,
    /// the header room of `Layout::header_reserve`).
    TooLarge { what: &'static str, len: u64 },
    /// The chained slot at image address `at` holds `value`, which the slot's field `what`
    /// cannot (rule 19: the place, which the layout's fixup list names).
    Slot { what: &'static str, value: u64, at: u64 },
    /// The output's room could not be reserved.
    Alloc(blaze_own::AllocFailure),
    /// Chained fixup computation failed or did not produce all requested rows.
    Runner { what: &'static str, error: crate::RunnerError },
    IncompleteWorker { what: &'static str },
    /// Integer conversion for a Mach-O field, with its image address when known.
    Integer { what: &'static str, len: u64, at: Option<u64>, cause: core::num::TryFromIntError },
    /// The identifier is not a record id's 64 lowercase hex digits (NATIVE.md 3.10).
    Identifier { len: usize, cause: blaze_hex::DecodeError },
    /// The image carries ELF TLS relocations, which Mach-O has no form for (NATIVE.md 3.6).
    TlsRelocs { count: usize },
    /// The image breaks a promise image.rs makes (`what`), at image address `at`.
    Shape { what: &'static str, at: u64 },
    /// The header and load commands need `need` bytes and the image keeps `room` before its
    /// first region (`Layout::header_reserve`): many or long install names.
    HeaderRoom { need: u64, room: u64 },
}

fn commands_error<'a>(e: CommandsError) -> DylibError<'a> {
    match e {
        CommandsError::Room { need, room } => DylibError::HeaderRoom { need, room },
        CommandsError::Field { what, value } => DylibError::TooLarge { what, len: value },
        CommandsError::Integer { what, value, cause } => DylibError::Integer { what, len: value, at: None, cause },
    }
}

pub use crate::macho_format::FLAT_LOOKUP;
use crate::macho_format::{DYLIB_VERSION, EXPORT_KIND_REGULAR, EXPORT_KIND_THREAD_LOCAL, LC_DYLD_EXPORTS_TRIE, LC_ID_DYLIB, MH_DYLDLINK, MH_DYLIB, MH_NO_REEXPORTED_DYLIBS, MH_TWOLEVEL, N_SECT_EXT, TrieError, encode_export_trie};
/// macOS 14.0, the native image minimum in `LC_BUILD_VERSION`.
pub const MIN_MACOS: u32 = 0x000E_0000;
const MH_HAS_TLV_DESCRIPTORS: u32 = 0x80_0000;
const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const UUID_DOMAIN: &str = "blaze-export native dylib uuid 1";

fn shape<'a>(what: &'static str, at: u64) -> DylibError<'a> {
    DylibError::Shape { what, at }
}

/// A section as its load command and the symbol table see it.
#[derive(Clone, Copy)]
struct Sect {
    name: &'static str,
    seg: &'static str,
    at: u64,
    len: u64,
    align: u32,
    flags: u32,
    zero: bool,
}

/// A segment: image addresses (the dylib's `__TEXT` is at address 0), its sections
/// `sects[first..end]`.
#[derive(Clone, Copy)]
struct Seg {
    name: &'static str,
    vm: u64,
    vm_size: u64,
    file: u64,
    file_size: u64,
    prot: u32,
    flags: u32,
    first: usize,
    end: usize,
    fixups: bool,
}

fn add(sects: &mut Vec<Sect>, name: &'static str, seg: &'static str, p: &Placed, flags: u32, keep_empty: bool) using alloc: Alloc<'_> {
    if p.len == 0 && !keep_empty {
        return;
    }
    let zero = flags == macho::S_ZEROFILL || flags == S_THREAD_LOCAL_ZEROFILL;
    sects.push(Sect { name, seg, at: p.at, len: p.len, align: u32::from(p.align_log2), flags, zero });
}

/// Writes `image` as an MH_DYLIB for arm64 macOS whose install name and code-signing identifier
/// are `identifier` (the record's 64-hex id), into `out` (its contents replaced). The libraries
/// are `image.libraries`, loaded by flat lookup.
pub fn write<'a>(image: &Image<'a>, identifier: &str, out: &mut Vec<u8>) -> Result<(), DylibError<'a>> using alloc: Alloc<'_> {
    if image.platform != Platform::MacosArm64 {
        return Err(DylibError::NotMac);
    }
    blaze_hex::decode_lower_array::<32>(identifier.as_bytes())
        .map_err(|cause| DylibError::Identifier { len: identifier.len(), cause })?;
    if !image.tls.is_empty() {
        return Err(DylibError::TlsRelocs { count: image.tls.len() });
    }
    if image.file_start != PAGE {
        return Err(shape("the image's header room is not macOS's 0x4000 (Layout::MACOS_ARM64)", image.file_start));
    }
    let region = |r: Region| image.region(r).ok_or(DylibError::Shape { what: "a region the image does not list", at: 0 });
    let text = region(Region::Text)?;
    let unwind = region(Region::UnwindInfo)?;
    let got = region(Region::Got)?;
    let data = region(Region::Data)?;
    let words = region(Region::Words)?;
    let inits = region(Region::Inits)?;
    let thread_vars = region(Region::ThreadVars)?;
    if text.at < image.file_start {
        return Err(shape("Text starts inside the header room", text.at));
    }

    // The segments' bounds (image.rs: the writable segment starts on a new page).
    let page_end = |at: u64| crate::error::aligned(at, PAGE).ok_or(shape("page rounding overflows", at));
    let init_end = image.file_start.checked_add(usize_to_u64(image.bytes.len())).ok_or(shape("file bytes overflow", image.file_start))?;
    crate::native_merge::check_native_tables(image, data, words, inits, init_end, shape)?;
    let text_size = page_end(unwind.at.checked_add(unwind.len).ok_or(shape("UnwindInfo end overflows", unwind.at))?)?;
    if got.at != text_size {
        return Err(shape("the Got does not start the page after UnwindInfo", got.at));
    }
    let has_got = got.len > 0;
    let data_at = page_end(got.at.checked_add(got.len).ok_or(shape("Got end overflows", got.at))?)?;
    // Keep the segment page adjacent even when layout::lay inserts padding
    // before a more strongly aligned Data section.
    let data_align = 1u64.checked_shl(u32::from(data.align_log2)).ok_or(shape("invalid Data alignment", data.at))?;
    if crate::error::aligned(data_at, data_align) != Some(data.at) {
        return Err(shape("Data does not start at the aligned address after the Got", data.at));
    }
    if init_end <= data.at || image.end < init_end {
        return Err(shape("the image's file bytes end outside its writable regions", init_end));
    }
    let file_end = page_end(init_end)?;
    let data_file = file_end.checked_sub(data_at).ok_or(shape("file ends before Data", file_end))?;
    let vm_end = page_end(image.end)?;
    let data_vm = vm_end.checked_sub(data_at).ok_or(shape("image ends before Data", vm_end))?;

    let mut sects = LinearGuard::new(Vec::<Sect>::new(), move |v| v.drop_with(alloc));
    let mut segs = LinearGuard::new(Vec::<Seg>::new(), move |v| v.drop_with(alloc));
    let rx = macho::VM_PROT_READ | macho::VM_PROT_EXECUTE;
    let rw = macho::VM_PROT_READ | macho::VM_PROT_WRITE;
    add(&mut sects, "__text", "__TEXT", text, macho::S_CODE, true);
    add(&mut sects, "__const", "__TEXT", region(Region::Const)?, macho::S_REGULAR, false);
    add(&mut sects, "__eh_frame", "__TEXT", region(Region::EhFrame)?, macho::S_EH_FRAME, false);
    add(&mut sects, "__unwind_info", "__TEXT", unwind, macho::S_REGULAR, false);
    segs.push(Seg { name: "__TEXT", vm: 0, vm_size: text_size, file: 0, file_size: text_size, prot: rx, flags: 0, first: 0, end: sects.len(), fixups: false });
    if has_got {
        let first = sects.len();
        add(&mut sects, "__got", "__DATA_CONST", got, macho::S_REGULAR, false);
        let size = data_at.checked_sub(got.at).ok_or(shape("Data precedes Got", data_at))?;
        segs.push(Seg { name: "__DATA_CONST", vm: got.at, vm_size: size, file: got.at, file_size: size, prot: rw, flags: macho::SG_READ_ONLY, first, end: sects.len(), fixups: true });
    }
    let first = sects.len();
    add(&mut sects, "__data", "__DATA", data, macho::S_REGULAR, true);
    add(&mut sects, "__blaze_words", "__DATA", words, macho::S_REGULAR, false);
    add(&mut sects, "__blaze_inits", "__DATA", inits, macho::S_REGULAR, false);
    add(&mut sects, "__thread_vars", "__DATA", thread_vars, S_THREAD_LOCAL_VARIABLES, false);
    add(&mut sects, "__thread_data", "__DATA", region(Region::ThreadData)?, S_THREAD_LOCAL_REGULAR, false);
    add(&mut sects, "__thread_bss", "__DATA", region(Region::ThreadZero)?, S_THREAD_LOCAL_ZEROFILL, false);
    add(&mut sects, "__bss", "__DATA", region(Region::Zero)?, macho::S_ZEROFILL, false);
    segs.push(Seg { name: "__DATA", vm: data_at, vm_size: data_vm, file: data_at, file_size: data_file, prot: rw, flags: 0, first, end: sects.len(), fixups: true });
    for seg in segs.iter() {
        for s in sects.get(seg.first..seg.end).ok_or(shape("segment section range", seg.vm))? {
            let end = s.at.checked_add(s.len).ok_or(shape("section end overflows", s.at))?;
            let (start, limit) = if s.zero { (init_end, image.end) } else { (image.file_start, init_end) };
            if s.at < seg.vm.max(start) || end > limit || end - seg.vm > seg.vm_size {
                return Err(shape("section outside its segment", s.at));
            }
        }
    }

    // The fixups as chained slots; imports with an addend get a row of their own.
    let n_imports = image.imports.len();
    let mut extra = LinearGuard::new(Vec::<(u32, i64)>::new(), move |v| v.drop_with(alloc));
    let mut last: Option<u64> = None;
    for f in image.fixups.iter() {
        if last.map_or(false, |l| f.at <= l) {
            return Err(shape("fixups not sorted by address, or two at one address", f.at));
        }
        last = Some(f.at);
        if f.at % 8 != 0 || f.at < got.at || f.at.checked_add(8).map_or(true, |end| end > init_end) {
            return Err(shape("a fixup outside the writable file bytes, or not 8-aligned", f.at));
        }
        if f.at.checked_sub(words.at).is_some_and(|offset| offset < words.len) {
            return Err(shape("a fixup overlaps the launcher's word table", f.at));
        }
        match f.to {
            FixTo::Rebase { .. } | FixTo::DsoHandle => {}
            FixTo::Import { index, addend } => {
                let idx = usize::try_from(index).map_err(|cause| DylibError::Integer {
                    what: "a native import index", len: u64::from(index), at: Some(f.at), cause,
                })?;
                if idx >= n_imports {
                    return Err(shape("a fixup's import index past the image's imports", f.at));
                }
                if addend != 0 {
                    extra.try_push((index, addend)).map_err(|e| DylibError::Alloc(e.why))?;
                }
            }
            // The launcher's cell (the descriptor's pointer rows): no dynamic fixup.
            FixTo::Word { index } => {
                let word = usize::try_from(index).map_err(|cause| DylibError::Integer {
                    what: "a native word index", len: u64::from(index), at: Some(f.at), cause,
                })?;
                if word >= image.words.len() {
                    return Err(shape("a fixup's word index past the image's words", f.at));
                }
            }
        }
    }
    extra.sort_unstable();
    crate::layout::dedup_by(&mut extra, |a, b| a == b);
    let mut chains = LinearGuard::new(Vec::<(u64, Chain)>::try_with_capacity(image.fixups.len()).map_err(DylibError::Alloc)?, move |v| v.drop_with(alloc));
    for f in image.fixups.iter() {
        let to = match f.to {
            FixTo::Rebase { address, high8 } => {
                // The tag rides in `high8`; the address must fit the chain's 36 bits, refused
                // naming the slot and the pointer as the program holds it (rule 19).
                let too_far = DylibError::Slot { what: macho::REBASE_TOO_FAR, value: address.tagged(high8), at: f.at };
                Chain::Rebase { target: macho::Target36::new(address.get()).ok_or(too_far)?, high8 }
            }
            FixTo::DsoHandle => Chain::Rebase { target: macho::Target36::ZERO, high8: 0 },
            FixTo::Import { index, addend: 0 } => Chain::Bind { import: index },
            FixTo::Import { index, addend } => match extra.binary_search(&(index, addend)) {
                Ok(k) => {
                    let row = n_imports.checked_add(k).ok_or(shape("import row overflows", f.at))?;
                    let import = u32::try_from(row).map_err(|cause| DylibError::Integer {
                        what: "a chained import index", len: usize_to_u64(row), at: Some(f.at), cause,
                    })?;
                    Chain::Bind { import }
                }
                Err(_) => return Err(shape("an import addend the first pass did not list", f.at)),
            },
            // The launcher's cell: left out of every chain, so dyld never writes it.
            FixTo::Word { .. } => continue,
        };
        chains.push((f.at, to));
    }
    let chain_count = segs.len().checked_add(1).ok_or(shape("chain segment count overflows", vm_end))?;
    let mut chain_segs = LinearGuard::new(Vec::<ChainSeg>::try_with_capacity(chain_count).map_err(DylibError::Alloc)?, move |v| v.drop_with(alloc));
    for s in segs.iter() {
        chain_segs.push(ChainSeg { vm: s.vm, vm_size: s.vm_size, fixups: s.fixups });
    }
    chain_segs.push(ChainSeg { vm: vm_end, vm_size: 0, fixups: false }); // __LINKEDIT
    let import_count = n_imports.checked_add(extra.len()).ok_or(DylibError::TooLarge { what: "chained import count", len: usize_to_u64(n_imports) })?;
    let mut all_imports = LinearGuard::new(Vec::<ChainImport<'a>>::try_with_capacity(import_count).map_err(DylibError::Alloc)?, move |v| v.drop_with(alloc));
    for row in image.imports.iter() {
        all_imports.push(ChainImport { lead: b"", name: row.name, ordinal: FLAT_LOOKUP, weak: row.weak, addend: 0 });
    }
    for &(index, addend) in extra.iter() {
        let k = usize::try_from(index).map_err(|cause| DylibError::Integer {
            what: "a native import index", len: u64::from(index), at: None, cause,
        })?;
        let Some(row) = image.imports.get(k) else {
            return Err(DylibError::TooLarge { what: "a native import index", len: u64::from(index) });
        };
        all_imports.push(ChainImport { lead: b"", name: row.name, ordinal: FLAT_LOOKUP, weak: row.weak, addend });
    }
    let (blob, slots) = macho::chained_fixups(&chains, |c: &(u64, Chain)| *c, &chain_segs, ImportRows::Addend64, &all_imports)
        .map_err(|error| match error {
            ChainError::Allocation { cause, .. } => DylibError::Alloc(cause),
            ChainError::Runner { what, error } => DylibError::Runner { what, error },
            ChainError::Incomplete { what } => DylibError::IncompleteWorker { what },
            ChainError::Format(e) => match (e.cause, e.at) {
                (Some(cause), at) => DylibError::Integer { what: e.what, len: e.len, at, cause },
                (None, Some(at)) => DylibError::Slot { what: e.what, value: e.len, at },
                (None, None) => DylibError::TooLarge { what: e.what, len: e.len },
            },
        })?;

    // The exports: the trie dyld and dlsym search, and the symbol table tools read.
    let blob = LinearGuard::new(blob, move |v| v.drop_with(alloc));
    let slots = LinearGuard::new(slots, move |v| v.drop_with(alloc));
    let trie = LinearGuard::new(export_trie(image, thread_vars)?, move |v| v.drop_with(alloc));
    let mut nsect = LinearGuard::new(Vec::<u8>::try_with_capacity(image.exports.len()).map_err(DylibError::Alloc)?, move |v| v.drop_with(alloc));
    for &(_, at) in image.exports.iter() {
        let inside = sects.iter().position(|s| at.checked_sub(s.at).map_or(false, |off| off < s.len));
        let k = inside.or_else(|| sects.iter().position(|s| at.checked_sub(s.at) == Some(s.len))).ok_or(shape("an export outside every section", at))?;
        let ordinal = k.checked_add(1).ok_or(shape("section ordinal overflows", at))?;
        nsect.push(u8::try_from(ordinal).map_err(|cause| DylibError::Integer {
            what: "an export in a section past n_sect's 255", len: usize_to_u64(ordinal), at: Some(at), cause,
        })?);
    }

    // The libraries: libSystem first, then each distinct install name in the image's order.
    let mut paths = LinearGuard::new(Vec::<&str>::from_slice(&[macho::LIB_SYSTEM]), move |v| v.drop_with(alloc));
    let mut seen = LinearGuard::new(Map::<&str, ()>::new(), |m| m.free());
    for library in image.libraries.iter() {
        if library.platform() != Platform::MacosArm64 {
            return Err(DylibError::Library { name: library.library().name });
        }
        let install = library.install();
        if install != macho::LIB_SYSTEM && seen.try_insert(install, ()).map_err(|e| DylibError::Alloc(e.why))?.is_none() {
            paths.try_push(install).map_err(|e| DylibError::Alloc(e.why))?;
        }
    }

    // Record absolute file offsets as each __LINKEDIT table starts.
    let mut link = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let link_at = |len: usize| file_end.checked_add(usize_to_u64(len)).ok_or(shape("__LINKEDIT file offset overflows", file_end));
    link.try_extend_from_slice(&blob).map_err(DylibError::Alloc)?;
    bytes::pad(&mut link, 8, shape("cannot pad __LINKEDIT", file_end),
        DylibError::Alloc)?;
    let trie_at = link_at(link.len())?;
    link.try_extend_from_slice(&trie).map_err(DylibError::Alloc)?;
    bytes::pad(&mut link, 8, shape("cannot pad __LINKEDIT", file_end),
        DylibError::Alloc)?;
    let starts_at = link_at(link.len())?;
    link.try_push(0).map_err(|e| DylibError::Alloc(e.why))?; // function starts: none (the terminating zero)
    bytes::pad(&mut link, 8, shape("cannot pad __LINKEDIT", file_end),
        DylibError::Alloc)?;
    let symtab_at = link_at(link.len())?;
    let starts_len = symtab_at.checked_sub(starts_at).ok_or(shape("function starts length underflows", starts_at))?;
    let sym_bytes = image.exports.len().checked_mul(16)
        .ok_or(shape("symbol table length overflows", symtab_at))?;
    link.try_reserve(sym_bytes).map_err(DylibError::Alloc)?;
    let mut strx = 2u64;
    for (&(name, at), &section) in image.exports.iter().zip(nsect.iter()) {
        let offset = u32::try_from(strx).map_err(|cause| DylibError::Integer {
            what: "an export name's 32-bit string offset", len: strx, at: Some(at), cause,
        })?;
        // `nlist_64`: n_strx, n_type, n_sect, n_desc, n_value.
        bytes::u32(&mut link, offset);
        bytes::u8(&mut link, N_SECT_EXT);
        bytes::u8(&mut link, section);
        bytes::u16(&mut link, 0);
        bytes::u64(&mut link, at);
        strx = strx.checked_add(usize_to_u64(name.len())).and_then(|end| end.checked_add(1))
            .ok_or(shape("export string offset overflows", at))?;
    }
    let strtab_at = link_at(link.len())?;
    let string_bytes = usize::try_from(strx).map_err(|cause| DylibError::Integer {
        what: "string table length", len: strx, at: Some(strtab_at), cause,
    })?;
    if strtab_at.checked_add(strx).map_or(true, |end| end > u64::from(u32::MAX)) {
        return Err(DylibError::TooLarge { what: "string table end", len: strx });
    }
    link.try_reserve(string_bytes).map_err(DylibError::Alloc)?;
    link.extend_from_slice(b" \0");
    for &(name, _) in image.exports.iter() {
        link.extend_from_slice(name);
        link.try_push(0).map_err(|e| DylibError::Alloc(e.why))?;
    }
    bytes::pad(&mut link, 8, shape("cannot pad __LINKEDIT", file_end),
        DylibError::Alloc)?;
    let strtab_len = link_at(link.len())?.checked_sub(strtab_at).ok_or(shape("string table length underflows", strtab_at))?;
    bytes::pad(&mut link, sign::ALIGNMENT, shape("cannot pad __LINKEDIT", file_end),
        DylibError::Alloc)?;
    let code_limit = link_at(link.len())?;
    let sig_len = sign::len(identifier, code_limit);
    let file_size = code_limit.checked_add(sig_len).ok_or(shape("signed file size overflows", code_limit))?;
    if file_size > u64::from(u32::MAX) {
        return Err(DylibError::TooLarge { what: "the file past 32-bit load command offsets", len: file_size });
    }
    let link_len = file_size.checked_sub(file_end).ok_or(shape("__LINKEDIT length underflows", file_end))?;
    let link_vm = page_end(link_len)?;
    vm_end.checked_add(link_vm).ok_or(shape("__LINKEDIT VM end overflows", vm_end))?;
    segs.push(Seg { name: "__LINKEDIT", vm: vm_end, vm_size: link_vm, file: file_end, file_size: link_len, prot: macho::VM_PROT_READ, flags: 0, first: sects.len(), end: sects.len(), fixups: false });

    // The load commands, built first as a list (commands.rs): `ncmds` and `sizeofcmds` are the
    // list's, never a hand count (one short once left LC_CODE_SIGNATURE unread: every image
    // refused at `dlopen` as "missing code signature"), and the room the image keeps before
    // `Text` (`Layout::header_reserve`) is checked against the list in every build.
    let file_index = |len: u64| usize::try_from(len).map_err(|cause| DylibError::Integer {
        what: "native file offset", len, at: None, cause,
    });
    let mut cmds = LinearGuard::new(Commands::new(), |cmds| cmds.free());
    for seg in segs.iter() {
        let segment = Segment { name: seg.name, vmaddr: seg.vm, vm_size: seg.vm_size, file: seg.file, file_size: seg.file_size, prot: seg.prot, flags: seg.flags };
        let sections = sects.get(seg.first..seg.end).ok_or(shape("segment section range", seg.vm))?.iter().map(|s| Section {
            name: s.name,
            seg: s.seg,
            addr: s.at,
            size: s.len,
            offset: if s.zero { 0 } else { s.at },
            align: s.align,
            flags: s.flags,
            reserved1: 0,
        });
        cmds.segment(segment, sections);
    }
    cmds.push(Command::Dylib { cmd: LC_ID_DYLIB, name: identifier, timestamp: 1, current: DYLIB_VERSION, compat: DYLIB_VERSION });
    for (k, path) in paths.iter().enumerate() {
        let (current, compat) = if k == 0 { (macho::LIB_SYSTEM_CURRENT, macho::LIB_SYSTEM_COMPAT) } else { (DYLIB_VERSION, DYLIB_VERSION) };
        cmds.push(Command::Dylib { cmd: macho::LC_LOAD_DYLIB, name: path, timestamp: 2, current, compat });
    }
    cmds.push(Command::LinkeditData { cmd: macho::LC_DYLD_CHAINED_FIXUPS, off: file_end, size: usize_to_u64(blob.len()) });
    cmds.push(Command::LinkeditData { cmd: LC_DYLD_EXPORTS_TRIE, off: trie_at, size: usize_to_u64(trie.len()) });
    let n = usize_to_u64(image.exports.len());
    cmds.push(Command::Symtab { symoff: symtab_at, nsyms: n, stroff: strtab_at, strsize: strtab_len });
    // Every symbol an external definition, sorted by name: iextdefsym 0, nextdefsym n.
    cmds.push(Command::Dysymtab { fields: [0, 0, 0, n, n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
    cmds.push(Command::Uuid);
    cmds.push(Command::BuildVersion { platform: macho::PLATFORM_MACOS, minos: MIN_MACOS, sdk: 0 });
    cmds.push(Command::LinkeditData { cmd: macho::LC_FUNCTION_STARTS, off: starts_at, size: starts_len });
    cmds.push(Command::LinkeditData { cmd: macho::LC_CODE_SIGNATURE, off: code_limit, size: sig_len });
    let mut flags = MH_DYLDLINK | MH_TWOLEVEL | MH_NO_REEXPORTED_DYLIBS;
    if thread_vars.len > 0 {
        flags |= MH_HAS_TLV_DESCRIPTORS;
    }
    let mut header = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let written = cmds.write(&mut header, Header { filetype: MH_DYLIB, flags }, image.file_start);
    LinearGuard::dismiss(cmds).free();
    let uuid_at = written.map_err(commands_error)?.uuid_at;
    out.clear();
    out.try_reserve(file_index(file_size)?).map_err(DylibError::Alloc)?;
    out.extend_from_slice(&header);

    // The image's bytes at their addresses, the chained slots in them, then `__LINKEDIT`.
    out.resize(file_index(image.file_start)?, 0);
    out.extend_from_slice(&image.bytes);
    out.resize(file_index(file_end)?, 0);
    for &(at, value) in slots.iter() {
        let slot = out.get_mut(file_index(at)?..).and_then(|tail| tail.get_mut(..8))
            .ok_or(shape("chained slot outside file", at))?;
        slot.copy_from_slice(&value.to_le_bytes());
    }
    out.extend_from_slice(&link);

    // The identity of the content, then the signature over every byte before it.
    let mut hasher = Hasher::new(UUID_DOMAIN);
    hasher.update(out.as_slice());
    let digest = hasher.finish().0;
    let uuid = out.get_mut(uuid_at..).and_then(|tail| tail.get_mut(..16)).ok_or(shape("UUID outside file", usize_to_u64(uuid_at)))?;
    uuid.copy_from_slice(digest.get(..16).ok_or(shape("short UUID digest", usize_to_u64(uuid_at)))?);
    if !sign::sign(out, identifier, text_size, false) {
        return Err(shape("unrepresentable code signature", code_limit));
    }
    Ok(())
}

fn export_trie<'a>(image: &Image<'a>, thread_vars: &Placed) -> Result<Vec<u8>, DylibError<'a>> using alloc: Alloc<'_> {
    let tlv_end = thread_vars.at.checked_add(thread_vars.len).ok_or(shape("ThreadVars end overflows", thread_vars.at))?;
    let mut entries = Vec::<(&'a [u8], u64, u64)>::try_with_capacity(image.exports.len()).map_err(DylibError::Alloc)?;
    for &(name, at) in image.exports.iter() {
        let in_tlv = at >= thread_vars.at && at < tlv_end;
        let flags = if in_tlv { EXPORT_KIND_THREAD_LOCAL } else { EXPORT_KIND_REGULAR };
        entries.push((name, flags, at));
    }
    let result = encode_export_trie(&entries);
    entries.free();
    result.map_err(|e| match e {
        TrieError::Shape { what, at } => shape(what, at),
        TrieError::TooLarge { what, len } => DylibError::TooLarge { what, len },
        TrieError::Integer { what, len, cause } => DylibError::Integer { what, len, at: None, cause },
        TrieError::Alloc(cause) => DylibError::Alloc(cause),
    })
}
