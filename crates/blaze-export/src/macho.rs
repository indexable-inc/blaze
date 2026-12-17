//! The Mach-O writer: a laid-out program as one arm64 macOS executable (`MH_EXECUTE`, `MH_PIE`),
//! bound by dyld through chained fixups and signed ad hoc. Every structure is
//! `<mach-o/loader.h>`'s (`mach_header_64`, `segment_command_64`, `section_64`,
//! `linkedit_data_command`, `symtab_command`, `dysymtab_command`, `dylinker_command`,
//! `uuid_command`, `build_version_command`, `entry_point_command`, `dylib_command`), the
//! fixups' `<mach-o/fixup-chains.h>`'s (`dyld_chained_fixups_header`,
//! `dyld_chained_starts_in_image`, `dyld_chained_starts_in_segment`, `dyld_chained_import`,
//! `dyld_chained_ptr_64_rebase`, `dyld_chained_ptr_64_bind`), the symbols' `<mach-o/nlist.h>`'s
//! (`nlist_64`), the signature's [`sign`].
//!
//! The file, in order:
//!
//! | segment | sections | protection | why |
//! |---|---|---|---|
//! | `__PAGEZERO` | none | none | the first 4 GiB unmapped, so a null pointer faults |
//! | `__TEXT` | `__text` | r-x | the header and load commands, then the code |
//! | `__DATA_CONST` | `__got`, `__const` | rw-, then r-- (`SG_READ_ONLY`) | C names' words, relro parts, read-only data |
//! | `__DATA` | `__data`, `__bss` | rw- | writable and zeroed statics |
//! | `__DWARF` (optional) | `__debug_line` | --- | DWARF line tables |
//! | `__LINKEDIT` | none | r-- | the chained fixups, function starts, symbols, the signature last |
//!
//! Facts marked "to verify" are believed from the headers' documentation and are checked only
//! by the run test (`examples/export_smoke.rs`): that dyld accepts an executable with no
//! `LC_DYLD_EXPORTS_TRIE` and no `__mh_execute_header` symbol; that `DYLD_CHAINED_PTR_64_OFFSET`
//! with a minimum macOS of 12.0 is bound by every dyld that runs arm64 executables of that
//! minimum; that each `dyld_chained_starts_in_segment` may sit 8-aligned.

#![forbid(unsafe_code)]

use blaze_code::record::Symbol;
use blaze_hash::cap::Map;
use blaze_ids::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{String, Vec as CapVec};

use super::bytes::{self, eq_name16, rd_u32, rd_u64};
use super::commands::{self, Command, Commands, CommandsError, Header, Section, Segment, segment_size};
use super::eh_out::EhSections;
use super::error::{ExportError, RunnerError, aligned, u64_of, up, usize_of};
use super::input::{DEFAULT_PRODUCER, Platform};
pub use super::layout::{DeltaPlan, PatchOutcome, PatchSkipReason, PatchedSlot, SlotEntry, SlotTable};
use super::layout::{FixTo, Laid, Member, Plan, TextEmitPlan, dedup_by};
use super::macho_format::{
    DYLIB_VERSION, EXPORT_KIND_REGULAR, FLAT_LOOKUP, LC_DYLD_EXPORTS_TRIE, LC_ID_DYLIB,
    MH_DYLDLINK, MH_DYLIB, MH_NO_REEXPORTED_DYLIBS, MH_TWOLEVEL, N_SECT_EXT, TrieError,
    encode_export_trie,
};
#[cfg(feature = "native")]
use super::native_merge::{self, Merged, NATIVE_DATA, NATIVE_TEXT, Sect};
#[cfg(not(feature = "native"))]
use super::input::NoNative as Merged;
use super::par::{
    ContiguousSink, EmitError, EmitImage, EmitSink, ExportLinkTimes, ExportRunner, SequentialExportRunner, VecImageSink,
    resize_zero, usize_to_u64,
};
use super::plant::{NoPlant, Plant, Planted};
use super::{sign, synthetic};

/// `__TEXT`'s address in an unslid image: past `__PAGEZERO`'s 4 GiB, as ld64 places it.
pub const BASE: u64 = 0x1_0000_0000;
pub const PAGE: u64 = 0x4000;

pub(crate) const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub(crate) const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const MH_EXECUTE: u32 = 2;
const MH_NOUNDEFS: u32 = 0x1;
/// `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`.
const MH_FLAGS: u32 = MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | 0x20_0000;
/// `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_NO_REEXPORTED_DYLIBS`.
const MH_DYLIB_FLAGS: u32 = MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_NO_REEXPORTED_DYLIBS;
/// Section name in `__TEXT` holding the null-terminated compiler provenance stamp.
pub(crate) const BLAZE_VER_SECTION: &str = "__blaze_ver";

pub(crate) const LC_SEGMENT_64: u32 = 0x19;
pub(crate) const LC_SYMTAB: u32 = 0x2;
pub(crate) const LC_DYSYMTAB: u32 = 0xB;
pub(crate) const LC_LOAD_DYLIB: u32 = 0xC;
pub(crate) const LC_LOAD_DYLINKER: u32 = 0xE;
pub(crate) const LC_UUID: u32 = 0x1B;
pub(crate) const LC_CODE_SIGNATURE: u32 = 0x1D;
pub(crate) const LC_FUNCTION_STARTS: u32 = 0x26;
pub(crate) const LC_BUILD_VERSION: u32 = 0x32;
pub(crate) const LC_MAIN: u32 = 0x8000_0028;
pub(crate) const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

pub(crate) const VM_PROT_READ: u32 = 1;
pub(crate) const VM_PROT_WRITE: u32 = 2;
pub(crate) const VM_PROT_EXECUTE: u32 = 4;
/// `SG_READ_ONLY`: dyld makes the segment read-only once its fixups are done.
pub(crate) const SG_READ_ONLY: u32 = 0x10;

/// `S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS`.
pub(crate) const S_CODE: u32 = 0x8000_0000 | 0x400;
pub(crate) const S_REGULAR: u32 = 0;
/// ld64's `__eh_frame` flags: `S_COALESCED | S_ATTR_NO_TOC | S_ATTR_STRIP_STATIC_SYMS |
/// S_ATTR_LIVE_SUPPORT`.
pub(crate) const S_EH_FRAME: u32 = 0x6800_000B;
pub(crate) const S_ZEROFILL: u32 = 0x1;
const S_ATTR_DEBUG: u32 = 0x0200_0000;
const S_NON_LAZY_SYMBOL_POINTERS: u32 = 0x6;
const S_MOD_INIT_FUNC_POINTERS: u32 = 0x9;

pub(crate) const PLATFORM_MACOS: u32 = 1;
/// macOS 12.0 (`xxxx.yy.zz` in nibbles): the first whose dyld binds every executable through
/// chained fixups of `DYLD_CHAINED_PTR_64_OFFSET`.
const MIN_MACOS: u32 = 0x000C_0000;

const DYLD: &str = "/usr/lib/dyld";
pub(crate) const LIB_SYSTEM: &str = "/usr/lib/libSystem.B.dylib";
/// libSystem's versions as a `dylib_command` names them: current 1311.0.0, compatibility 1.0.0.
pub(crate) const LIB_SYSTEM_CURRENT: u32 = 1311 << 16;
pub(crate) const LIB_SYSTEM_COMPAT: u32 = 1 << 16;

/// `DYLD_CHAINED_PTR_64_OFFSET`: a rebase's target is an image offset.
const DYLD_CHAINED_PTR_64_OFFSET: u16 = 6;
/// `DYLD_CHAINED_IMPORT`.
const DYLD_CHAINED_IMPORT: u32 = 1;
const DYLD_CHAINED_PTR_START_NONE: u16 = 0xFFFF;
/// A chain's `next` counts 4-byte strides.
const STRIDE: u64 = 4;

/// `N_SECT`: a local symbol defined in section `n_sect` (`1` = `__TEXT,__text`, `t` in `nm`).
const N_SECT: u8 = 0x0e;
/// `N_EXT` with `N_UNDF`: an undefined external symbol.
const N_UNDEF_EXT: u8 = 0x01;
/// `SET_LIBRARY_ORDINAL(n_desc, 1)`: libSystem, the first `LC_LOAD_DYLIB`.
const LIBSYSTEM_ORDINAL: u16 = 1 << 8;
/// `SET_LIBRARY_ORDINAL(n_desc, DYNAMIC_LOOKUP_ORDINAL)` (`<mach-o/nlist.h>`): flat lookup across
/// all loaded dylibs when the image loads libraries beyond libSystem (`#[link]` dylibs/frameworks).
const DYNAMIC_LOOKUP_ORDINAL: u16 = 0xFE << 8;
/// `N_WEAK_REF` (`<mach-o/nlist.h>`): undefined weak reference (`#[linkage = "extern_weak"]`).
const N_WEAK_REF: u16 = 0x0040;
/// `INDIRECT_SYMBOL_LOCAL` (`<mach-o/loader.h>`): GOT slot resolved locally (rebased, not imported).
const INDIRECT_SYMBOL_LOCAL: u32 = 0x8000_0000;

/// `__TEXT`'s sections, each always written (an empty one has size 0): `__text`, `__eh_frame`,
/// `__gcc_except_tab`, `__unwind_info`, `__blaze_ver`.
const TEXT_SECTIONS: usize = 5;
/// `__DATA_CONST`'s sections at most: `__got`, `__mod_init_func`, `__const`.
const DATA_CONST_SECTIONS: usize = 3;
/// `__DATA`'s sections at most: `__data`, `__bss`.
const DATA_SECTIONS: usize = 2;

const UUID_DOMAIN: &str = "blaze-export macho uuid 1";

/// The layout plan a Mach-O file with no native image needs.
pub fn plan() -> Plan {
    plan_for(None)
}

/// The layout plan: the code starts past [`command_room`], 16-aligned. The room is fixed before
/// the layout from the native image's libraries alone (`native_merge::libraries`), so the code's
/// place depends on them, never on which optional segments the program has.
pub fn plan_for(native_libraries: Option<&[String]>) -> Plan {
    plan_for_with_sections(native_libraries, 0, 0)
}

/// [`plan_for`] reserving header room for `extra_const_sections` custom `section_64` headers in
/// `__DATA_CONST` and `extra_data_sections` in `__DATA`.
pub fn plan_for_with_sections(native_libraries: Option<&[String]>, extra_const_sections: usize, extra_data_sections: usize) -> Plan {
    Plan { page: PAGE, text_at: aligned(command_room_with_sections(native_libraries, extra_const_sections, extra_data_sections), 16).unwrap_or(u64::MAX), const_head: 0 }
}

/// Reserve the additional segment and section commands before assigning function addresses.
pub(crate) fn plan_for_with_debug_lines(
    native_libraries: Option<&[String]>,
    extra_const_sections: usize,
    extra_data_sections: usize,
) -> Plan {
    let room = command_room_with_sections(native_libraries, extra_const_sections, extra_data_sections);
    Plan { page: PAGE, text_at: aligned(room.saturating_add(segment_size(1)), 16).unwrap_or(u64::MAX), const_head: 0 }
}

/// The layout plan for a Mach-O `MH_DYLIB` whose `LC_ID_DYLIB` carries `install_name`.
pub fn plan_for_dylib(install_name: &str, native_libraries: Option<&[String]>) -> Plan {
    plan_for_dylib_with_sections(install_name, native_libraries, 0, 0)
}

/// [`plan_for_dylib`] reserving header room for custom `section_64` headers.
pub fn plan_for_dylib_with_sections(
    install_name: &str,
    native_libraries: Option<&[String]>,
    extra_const_sections: usize,
    extra_data_sections: usize,
) -> Plan {
    Plan {
        page: PAGE,
        text_at: aligned(command_room_dylib_with_sections(install_name, native_libraries, extra_const_sections, extra_data_sections), 16).unwrap_or(u64::MAX),
        const_head: 0,
    }
}

/// The executable's header and load commands at their largest, in bytes: the list
/// [`write_native`] builds, with every optional segment present at its most sections and the
/// same commands after them ([`tail`], with zeros: no size depends on a value), sized by the same
/// `Command::size` and `segment_size` the writer's bytes follow. `write_native` checks the list
/// it builds against the room this kept, as a typed error in every build
/// (`ExportError::HeaderRoom`).
pub fn command_room(native_libraries: Option<&[String]>) -> u64 {
    command_room_with_sections(native_libraries, 0, 0)
}

pub fn command_room_with_sections(native_libraries: Option<&[String]>, extra_const_sections: usize, extra_data_sections: usize) -> u64 {
    command_room_for(None, native_libraries, extra_const_sections, extra_data_sections)
}

/// The dylib's header and load commands at their largest, in bytes (no `__PAGEZERO`, no
/// `LC_LOAD_DYLINKER`, no `LC_MAIN`; adds `LC_ID_DYLIB` and `LC_DYLD_EXPORTS_TRIE`).
pub fn command_room_dylib(install_name: &str, native_libraries: Option<&[String]>) -> u64 {
    command_room_dylib_with_sections(install_name, native_libraries, 0, 0)
}

pub fn command_room_dylib_with_sections(
    install_name: &str,
    native_libraries: Option<&[String]>,
    extra_const_sections: usize,
    extra_data_sections: usize,
) -> u64 {
    command_room_for(Some(install_name), native_libraries, extra_const_sections, extra_data_sections)
}

fn command_room_for(
    install_name: Option<&str>,
    native_libraries: Option<&[String]>,
    extra_const_sections: usize,
    extra_data_sections: usize,
) -> u64 {
    let mut room = commands::HEADER + segment_size(usize_to_u64(TEXT_SECTIONS)) + segment_size(0);
    if install_name.is_none() {
        room += segment_size(0); // __PAGEZERO
    }
    #[cfg(feature = "native")]
    if native_libraries.is_some() {
        room += segment_size(u64::try_from(native_merge::CODE_SECTIONS).unwrap_or(u64::MAX))
            + segment_size(u64::try_from(native_merge::DATA_SECTIONS).unwrap_or(u64::MAX));
    }
    tail(&Tail::default(), install_name, native_libraries.unwrap_or(&[]).iter().map(String::as_str), |command| {
        room = room.saturating_add(command.size());
    });
    // This infallible sizing API need only distinguish representable offsets
    // from those beyond section_64.offset. Keep the latter safe to align.
    room.saturating_add(segment_size(usize_to_u64(DATA_CONST_SECTIONS.saturating_add(extra_const_sections))))
        .saturating_add(segment_size(usize_to_u64(DATA_SECTIONS.saturating_add(extra_data_sections))))
        .min(u64::from(u32::MAX) + 1)
}

/// What the Mach-O commands after segments say: `__LINKEDIT`'s pieces as file offsets and sizes,
/// the symbol counts (local symbols, external defined symbols, undefined imports), and entry.
#[derive(Clone, Copy, Default)]
struct Tail {
    fixups: (u64, u64),
    trie: (u64, u64),
    /// `symoff`, local function symbol count (`nlocalsym`), external defined count (`nextdefsym`),
    /// undefined external import count (`nundefsym`), and indirect GOT entry count (`nindirectsyms`).
    symtab_at: u64,
    n_local: u64,
    n_extdef: u64,
    n_undef: u64,
    n_indirect: u64,
    strtab: (u64, u64),
    indirect_at: u64,
    entry: u64,
    starts: (u64, u64),
    signature: (u64, u64),
}

/// The shared suffix after the segments. Measure with a zeroed Tail and write
/// with the final offsets, keeping the two command lists in lockstep.
fn tail<'n>(
    t: &Tail,
    install_name: Option<&'n str>,
    libraries: impl IntoIterator<Item = &'n str>,
    mut push: impl FnMut(Command<'n>),
) {
    if let Some(name) = install_name {
        push(Command::Dylib { cmd: LC_ID_DYLIB, name, timestamp: 1, current: DYLIB_VERSION, compat: DYLIB_VERSION });
    }
    push(Command::LinkeditData { cmd: LC_DYLD_CHAINED_FIXUPS, off: t.fixups.0, size: t.fixups.1 });
    if install_name.is_some() {
        push(Command::LinkeditData { cmd: LC_DYLD_EXPORTS_TRIE, off: t.trie.0, size: t.trie.1 });
    }
    push(Command::Symtab {
        symoff: t.symtab_at,
        nsyms: t.n_local + t.n_extdef + t.n_undef,
        stroff: t.strtab.0,
        strsize: t.strtab.1,
    });
    push(Command::Dysymtab {
        fields: [
            0, t.n_local,
            t.n_local, t.n_extdef,
            t.n_local + t.n_extdef, t.n_undef,
            0, 0,
            0, 0,
            0, 0,
            t.indirect_at, t.n_indirect,
            0, 0,
            0, 0,
        ],
    });
    if install_name.is_none() {
        push(Command::Dylinker { name: DYLD });
    }
    push(Command::Uuid);
    push(Command::BuildVersion { platform: PLATFORM_MACOS, minos: MIN_MACOS, sdk: MIN_MACOS });
    if install_name.is_none() {
        push(Command::Main { entry: t.entry, stack: 0 });
    }
    // libSystem first (LIBSYSTEM_ORDINAL), then the native image's libraries (flat lookup binds
    // among all of them); timestamp 2, as ld64 writes it.
    push(Command::Dylib { cmd: LC_LOAD_DYLIB, name: LIB_SYSTEM, timestamp: 2, current: LIB_SYSTEM_CURRENT, compat: LIB_SYSTEM_COMPAT });
    for path in libraries {
        push(Command::Dylib { cmd: LC_LOAD_DYLIB, name: path, timestamp: 2, current: DYLIB_VERSION, compat: DYLIB_VERSION });
    }
    push(Command::LinkeditData { cmd: LC_FUNCTION_STARTS, off: t.starts.0, size: t.starts.1 });
    push(Command::LinkeditData { cmd: LC_CODE_SIGNATURE, off: t.signature.0, size: t.signature.1 });
}

/// A segment as the load commands and the chained fixups see it.
#[derive(Clone, Copy)]
struct Seg {
    name: &'static str,
    /// Image offset (distance from `__TEXT`); `__PAGEZERO`'s is below the image.
    vm: u64,
    vm_size: u64,
    file: u64,
    file_size: u64,
    prot: u32,
    flags: u32,
    /// The fixups of `[vm, vm + vm_size)`.
    fixups: bool,
}

/// A chained rebase's target: an image offset that `dyld_chained_ptr_64_rebase.target`'s 36
/// bits hold, by construction ([`Target36::new`] refuses one at or above 2^36 where the value is
/// made, so the encoder only places fields).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Target36(u64);

impl Target36 {
    pub(crate) const ZERO: Target36 = Target36(0);

    /// `offset`, or `None` when its 36-bit field cannot hold it.
    pub(crate) const fn new(offset: u64) -> Option<Target36> {
        if offset >> 36 == 0 { Some(Target36(offset)) } else { None }
    }

    pub(crate) const fn get(self) -> u64 {
        self.0
    }
}

/// What a chained slot becomes, in neither writer's own terms: the executable's [`FixTo`] and
/// the native dylib's (`native_dylib.rs`, `blaze_native::image::FixTo`) both map to it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Chain {
    /// dyld writes `header + (high8 << 56 | target)`: the image's runtime address plus `target`,
    /// with `high8` the top byte the program keeps in the pointer (arm64 non-unique RTTI's bit
    /// 63 on a typeinfo's name; 0 for every other pointer).
    Rebase { target: Target36, high8: u8 },
    /// The address import row `import` names.
    Bind { import: u32 },
}

impl Chain {
    /// The untagged rebase to image offset `offset`, or `None` past the 36-bit field.
    pub(crate) const fn untagged(offset: u64) -> Option<Chain> {
        match Target36::new(offset) {
            Some(target) => Some(Chain::Rebase { target, high8: 0 }),
            None => None,
        }
    }
}

/// What a chained rebase's target past 36 bits is refused as (each writer names the slot).
pub(crate) const REBASE_TOO_FAR: &str = "a chained rebase's 36-bit target (below its top byte, the tag)";

/// A segment as `dyld_chained_starts_in_image` counts it: every segment in load-command order,
/// `fixups` set on those whose `[vm, vm + vm_size)` (image offsets) holds chained slots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ChainSeg {
    pub vm: u64,
    pub vm_size: u64,
    pub fixups: bool,
}

/// The import table's row form (`dyld_chained_fixups_header::imports_format`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ImportRows {
    /// `DYLD_CHAINED_IMPORT`: 32-bit rows, an 8-bit ordinal, a weak bit, a 23-bit name offset.
    Plain,
    /// `DYLD_CHAINED_IMPORT_ADDEND64`: 16-byte rows, a 16-bit ordinal, a weak bit, a 32-bit name
    /// offset, a 64-bit addend.
    #[cfg(feature = "native")]
    Addend64,
}

/// `DYLD_CHAINED_IMPORT_ADDEND64`.
#[cfg(feature = "native")]
const DYLD_CHAINED_IMPORT_ADDEND64: u32 = 3;

/// One import row; its symbol name in the pool is `lead` then `name`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ChainImport<'n> {
    pub lead: &'static [u8],
    pub name: &'n [u8],
    pub ordinal: u16,
    pub weak: bool,
    pub addend: i64,
}

/// A value too wide for the chained form's field `what`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ChainTooLarge {
    pub cause: Option<core::num::TryFromIntError>,
    pub what: &'static str,
    pub len: u64,
    /// The slot's image offset, when the value is a slot's (a table's field has none).
    pub at: Option<u64>,
}

#[derive(Debug)]
pub(crate) enum ChainError {
    Allocation { what: &'static str, cause: blaze_own::AllocFailure },
    Format(ChainTooLarge),
    Runner { what: &'static str, error: RunnerError },
    Incomplete { what: &'static str },
}

impl From<ChainTooLarge> for ChainError {
    fn from(error: ChainTooLarge) -> Self {
        Self::Format(error)
    }
}

/// The chained fixups blob (`dyld_chained_fixups_header`, the starts, the import rows, the
/// symbol pool), and each slot's encoded `DYLD_CHAINED_PTR_64_OFFSET` value by file offset.
/// `fixups` are sorted by address, `slot` reads one as (image offset, what it becomes); `imports`
/// holds each import row in order. Shared by the executable ([`write`]) and the native dylib
/// (`native_dylib.rs`): one encoder of the format.
#[cfg(any(feature = "native", test))]
pub(crate) fn chained_fixups<'n, F: Sync>(
    fixups: &[F],
    slot: impl Fn(&F) -> (u64, Chain) + Sync,
    segs: &[ChainSeg],
    rows: ImportRows,
    imports: &[ChainImport<'n>],
) -> Result<(CapVec<u8>, CapVec<(u64, u64)>), ChainError> using alloc: Alloc<'_> {
    chained_fixups_par(fixups, slot, segs, rows, imports, &SequentialExportRunner)
}

/// Parallel `chained_fixups`: encodes chained pointer values in parallel across `fixups` and
/// fills each fixup segment's `dyld_chained_starts_in_segment` page-start table in parallel via
/// `runner`. Output bytes are bit-for-bit identical to `chained_fixups` (Rule 25).
fn chained_fixups_par<'n, F: Sync, R: ExportRunner>(
    fixups: &[F],
    slot: impl Fn(&F) -> (u64, Chain) + Sync,
    segs: &[ChainSeg],
    rows: ImportRows,
    imports: &[ChainImport<'n>],
    runner: &R,
) -> Result<(CapVec<u8>, CapVec<(u64, u64)>), ChainError> using alloc: Alloc<'_> {
    let slot_ref = &slot;
    let imports_len = usize_to_u64(imports.len());
    let mut encoded = LinearGuard::new(CapVec::try_from_elem(None, fixups.len())
        .map_err(|cause| ChainError::Allocation { what: "chained pointers", cause })?, move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(encoded.as_mut_slice(), 512, |start, chunk| {
        for (i, out_slot) in chunk.iter_mut().enumerate() {
            let k = start + i;
            let Some(item) = fixups.get(k) else { continue };
            let (at, to) = slot_ref(item);
            if at % STRIDE != 0 {
                *out_slot = Some(Err(ChainTooLarge { cause: None, what: "a misaligned chained pointer", len: STRIDE, at: Some(at) }));
                continue;
            }
            let next = match fixups.get(k + 1).map(slot_ref) {
                Some((n, _)) if n < at.saturating_add(8) => {
                    *out_slot = Some(Err(ChainTooLarge { cause: None, what: "a chained pointer step", len: n, at: Some(at) }));
                    continue;
                }
                Some((n, _)) if n / PAGE == at / PAGE => (n - at) / STRIDE,
                Some(_) | None => 0,
            };
            if at % PAGE > PAGE - 8 {
                *out_slot = Some(Err(ChainTooLarge { cause: None, what: "a chained pointer crossing a page", len: 8, at: Some(at) }));
                continue;
            }
            *out_slot = Some(match to {
                // `dyld_chained_ptr_64_rebase`: target (36 bits), high8 (8), reserved (7), next (12),
                // bind (1). Each field is its own typed value ([`Target36`], `u8`), so nothing here
                // can overlap another: a target past 36 bits was refused where the chain was made.
                Chain::Rebase { target, high8 } => Ok((at, target.get() | (u64::from(high8) << 36) | (next << 51))),
                Chain::Bind { import } => {
                    if import >= 1 << 24 {
                        Err(ChainTooLarge { cause: None, what: "a chained bind's 24-bit ordinal", len: u64::from(import), at: Some(at) })
                    } else if u64::from(import) >= imports_len {
                        Err(ChainTooLarge { cause: None, what: "a chained bind's import index", len: u64::from(import), at: Some(at) })
                    } else {
                        Ok((at, u64::from(import) | (next << 51) | (1 << 63)))
                    }
                }
            });
        }
    }).map_err(|error| ChainError::Runner { what: "Mach-O chained pointers", error })?;
    let mut slots = LinearGuard::new(CapVec::try_with_capacity(fixups.len())
        .map_err(|cause| ChainError::Allocation { what: "chained slots", cause })?, move |v| v.drop_with(alloc));
    for &entry in encoded.iter() {
        slots.push(entry.ok_or(ChainError::Incomplete { what: "Mach-O chained pointers" })??);
    }
    LinearGuard::dismiss(encoded).free();

    let alignment = ChainTooLarge { cause: None, what: "chained fixups alignment", len: u64::MAX, at: None };
    let mut blob = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    // `dyld_chained_fixups_header`, its offsets filled below.
    for _ in 0..7 {
        bytes::u32(&mut blob, 0);
    }
    bytes::pad(&mut blob, 8, ChainError::Format(alignment),
        |cause| ChainError::Allocation { what: "chained fixups padding", cause })?;
    let starts_at = blob.len();
    let segs_len = u32::try_from(segs.len()).map_err(|cause| ChainTooLarge { cause: Some(cause), what: "chained segment count", len: usize_to_u64(segs.len()), at: None })?;
    bytes::u32(&mut blob, segs_len);
    let infos_at = blob.len();
    for _ in segs {
        bytes::u32(&mut blob, 0);
    }

    // Plan each fixup segment's exact byte range in `blob` and binary-search its sorted fixup slice.
    struct SegPlan {
        seg_vm: u64,
        pages: usize,
        pad_lead: usize,
        fixup_lo: usize,
        fixup_hi: usize,
    }
    let segs_region_start = blob.len();
    let mut seg_plans = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut seg_splits = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    seg_splits.push(0);
    let mut cursor = segs_region_start;
    let mut covered = 0;
    for (s, seg) in segs.iter().enumerate() {
        if !seg.fixups {
            continue;
        }
        let end = seg.vm.checked_add(seg.vm_size)
            .ok_or(ChainTooLarge { cause: None, what: "a chained segment end", len: seg.vm_size, at: Some(seg.vm) })?;
        if seg.vm % PAGE != 0 {
            return Err(ChainTooLarge { cause: None, what: "a misaligned chained segment", len: seg.vm_size, at: Some(seg.vm) }.into());
        }
        let fixup_lo = slots.partition_point(|&(at, _)| at < seg.vm);
        let fixup_hi = slots.partition_point(|&(at, _)| at < end);
        let outside = ChainTooLarge { cause: None, what: "a chained slot outside its segment", len: seg.vm_size, at: Some(seg.vm) };
        let last = slots.get(fixup_lo..fixup_hi).ok_or(outside)?.last();
        if fixup_lo != covered || last.map_or(false, |&(at, _)| end - at < 8) {
            return Err(outside.into());
        }
        covered = fixup_hi;
        // page_count describes the starts array. Preserve ordinary tables, but
        // a large zero-fill tail needs no entries after the last chained page.
        let mut page_count = seg.vm_size / PAGE + u64::from(seg.vm_size % PAGE != 0);
        if page_count > u64::from(u16::MAX) {
            if fixup_hi == fixup_lo {
                continue; // Leave seg_info_offset zero for an entirely empty chain.
            }
            page_count = (last.ok_or(outside)?.0 - seg.vm) / PAGE + 1;
        }
        let pages = usize::try_from(page_count)
            .map_err(|cause| ChainTooLarge { cause: Some(cause), what: "a segment's 16-bit page count", len: seg.vm_size, at: None })?;
        if pages > usize::from(u16::MAX) {
            return Err(ChainTooLarge { cause: None, what: "a segment's 16-bit page count", len: seg.vm_size, at: None }.into());
        }
        let aligned = cursor.checked_add(7).ok_or(alignment)? & !7;
        let pad_lead = aligned - cursor;
        let rel = u32::try_from(aligned - starts_at)
            .map_err(|cause| ChainTooLarge { cause: Some(cause), what: "a chained segment info offset", len: usize_to_u64(aligned - starts_at), at: None })?;
        bytes::put32(&mut blob, infos_at + 4 * s, rel).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?;
        let seg_bytes = 22usize
            .checked_add(2usize.checked_mul(pages).ok_or(ChainTooLarge { cause: None, what: "a segment's page table", len: seg.vm_size, at: None })?)
            .ok_or(ChainTooLarge { cause: None, what: "a segment's page table", len: seg.vm_size, at: None })?;
        let seg_end = aligned.checked_add(seg_bytes).ok_or(ChainTooLarge { cause: None, what: "a segment's page table", len: seg.vm_size, at: None })?;
        seg_plans.push(SegPlan { seg_vm: seg.vm, pages, pad_lead, fixup_lo, fixup_hi });
        seg_splits.push(seg_end - segs_region_start);
        cursor = seg_end;
    }

    if covered != slots.len() {
        return Err(ChainTooLarge { cause: None, what: "a chained slot outside every fixup segment", len: 8, at: slots.get(covered).map(|slot| slot.0) }.into());
    }
    // Fill every fixup segment's `dyld_chained_starts_in_segment` header & page starts in parallel.
    if usize_to_u64(cursor) > u64::from(u32::MAX) {
        return Err(ChainTooLarge { what: "chained starts size", len: usize_to_u64(cursor), ..alignment }.into());
    }
    blob.try_resize(cursor, 0)
        .map_err(|cause| ChainError::Allocation { what: "chained page starts", cause })?;
    if !seg_plans.is_empty() {
        let mut seg_done = LinearGuard::new(CapVec::from_elem(None, seg_plans.len()), move |v| v.drop_with(alloc));
        let seg_plans_slice = seg_plans.as_slice();
        let seg_splits_slice = seg_splits.as_slice();
        let slots_slice = slots.as_slice();
        if let Some(region) = blob.get_mut(segs_region_start..cursor) {
            runner.try_map_splits_mut(region, seg_splits_slice, seg_done.as_mut_slice(), |part_idx, slice| {
                let plan = seg_plans_slice.get(part_idx)?;
                let dst = slice.get_mut(plan.pad_lead..)?;
                let pages = u16::try_from(plan.pages).ok()?;
                let page_size = u16::try_from(PAGE).ok()?;
                let size = 22 + 2 * u32::from(pages);
                if usize::try_from(size).ok()? != dst.len() {
                    return None;
                }
                bytes::put32(dst, 0, size)?;
                dst.get_mut(4..6)?.copy_from_slice(&page_size.to_le_bytes());
                dst.get_mut(6..8)?.copy_from_slice(&DYLD_CHAINED_PTR_64_OFFSET.to_le_bytes());
                bytes::put64(dst, 8, plan.seg_vm)?;
                bytes::put32(dst, 16, 0)?;
                dst.get_mut(20..22)?.copy_from_slice(&pages.to_le_bytes());
                let starts = dst.get_mut(22..)?;
                for cell in starts.chunks_exact_mut(2) {
                    cell.copy_from_slice(&DYLD_CHAINED_PTR_START_NONE.to_le_bytes());
                }
                // Reverse order leaves the first fixup on each page.
                let seg_slots = slots_slice.get(plan.fixup_lo..plan.fixup_hi)?;
                for &(at, _) in seg_slots.iter().rev() {
                    let rel = at.checked_sub(plan.seg_vm)?;
                    let page = usize::try_from(rel / PAGE).ok()?;
                    let offset = u16::try_from(rel % PAGE).ok()?;
                    let off = page.checked_mul(2)?;
                    starts.get_mut(off..)?.get_mut(..2)?.copy_from_slice(&offset.to_le_bytes());
                }
                Some(())
            }).map_err(|error| ChainError::Runner { what: "Mach-O chained page starts", error })?;
        }
        if seg_done.iter().any(|&result| result != Some(Some(()))) {
            return Err(ChainError::Incomplete { what: "Mach-O chained page starts" });
        }
    }
    LinearGuard::dismiss(seg_plans).free();
    LinearGuard::dismiss(seg_splits).free();

    match rows {
        ImportRows::Plain => bytes::pad(&mut blob, 4, ChainError::Format(alignment),
            |cause| ChainError::Allocation { what: "chained fixups padding", cause })?,
        #[cfg(feature = "native")]
        ImportRows::Addend64 => bytes::pad(&mut blob, 8, ChainError::Format(alignment),
            |cause| ChainError::Allocation { what: "chained fixups padding", cause })?,
    }
    let imports_at = blob.len();
    let mut name_at = 0u64;
    for row in imports.iter() {
        match rows {
            ImportRows::Plain => {
                if name_at >= 1 << 23 {
                    return Err(ChainTooLarge { cause: None, what: "a chained import's 23-bit name offset", len: name_at, at: None }.into());
                }
                if row.ordinal > 0xFF {
                    return Err(ChainTooLarge { cause: None, what: "a DYLD_CHAINED_IMPORT row's 8-bit ordinal", len: u64::from(row.ordinal), at: None }.into());
                }
                if row.addend != 0 {
                    return Err(ChainTooLarge { cause: None, what: "an addend in a DYLD_CHAINED_IMPORT row, which holds none", len: u64::from_le_bytes(row.addend.to_le_bytes()), at: None }.into());
                }
                let name_u32 = u32::try_from(name_at).map_err(|cause| ChainTooLarge { cause: Some(cause), what: "a chained import's 23-bit name offset", len: name_at, at: None })?;
                // `dyld_chained_import`: lib_ordinal, weak_import, name_offset.
                bytes::u32(&mut blob, u32::from(row.ordinal) | (u32::from(row.weak) << 8) | (name_u32 << 9));
            }
            #[cfg(feature = "native")]
            ImportRows::Addend64 => {
                if name_at > u64::from(u32::MAX) {
                    return Err(ChainTooLarge { cause: None, what: "a chained import's 32-bit name offset", len: name_at, at: None }.into());
                }
                // `dyld_chained_import_addend64`: lib_ordinal, weak_import, reserved, name_offset; addend.
                bytes::u64(&mut blob, u64::from(row.ordinal) | (u64::from(row.weak) << 16) | (name_at << 32));
                bytes::u64(&mut blob, u64::from_le_bytes(row.addend.to_le_bytes()));
            }
        }
        name_at = name_at.checked_add(usize_to_u64(row.lead.len()))
            .and_then(|n| n.checked_add(usize_to_u64(row.name.len())))
            .and_then(|n| n.checked_add(1))
            .filter(|&n| n <= u64::from(u32::MAX))
            .ok_or(ChainTooLarge { cause: None, what: "the chained symbol pool", len: u64::MAX, at: None })?;
        if row.name.contains(&0) || row.lead.contains(&0) {
            return Err(ChainTooLarge { cause: None, what: "a chained import with an embedded NUL", len: name_at, at: None }.into());
        }
    }
    let symbols_at = blob.len();
    let pool_error = ChainTooLarge { cause: None, what: "chained symbol pool end", len: name_at, at: None };
    let pool_bytes = usize::try_from(name_at).map_err(|cause| ChainTooLarge { cause: Some(cause), ..pool_error })?;
    let pool_end = symbols_at.checked_add(pool_bytes).ok_or(pool_error)?;
    let padded_end = aligned(usize_to_u64(pool_end), 8)
        .filter(|&n| n <= u64::from(u32::MAX))
        .ok_or(pool_error)?;
    let padded_end = usize::try_from(padded_end).map_err(|cause| ChainTooLarge { cause: Some(cause), ..pool_error })?;
    blob.try_reserve_exact(padded_end - symbols_at)
        .map_err(|cause| ChainError::Allocation { what: "chained symbol pool", cause })?;
    for row in imports.iter() {
        blob.extend_from_slice(row.lead);
        blob.extend_from_slice(row.name);
        blob.push(0);
    }
    blob.resize(padded_end, 0);
    let imports_count = u32::try_from(imports.len())
        .map_err(|cause| ChainTooLarge { cause: Some(cause), what: "the chained import count", len: usize_to_u64(imports.len()), at: None })?;
    let starts_at_u32 = u32::try_from(starts_at).map_err(|cause| ChainTooLarge { cause: Some(cause), what: "chained fixups starts offset", len: usize_to_u64(starts_at), at: None })?;
    let imports_at_u32 = u32::try_from(imports_at).map_err(|cause| ChainTooLarge { cause: Some(cause), what: "chained fixups imports offset", len: usize_to_u64(imports_at), at: None })?;
    let symbols_at_u32 = u32::try_from(symbols_at).map_err(|cause| ChainTooLarge { cause: Some(cause), what: "chained fixups symbols offset", len: usize_to_u64(symbols_at), at: None })?;
    bytes::put32(&mut blob, 0, 0).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?; // fixups_version
    bytes::put32(&mut blob, 4, starts_at_u32).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?;
    bytes::put32(&mut blob, 8, imports_at_u32).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?;
    bytes::put32(&mut blob, 12, symbols_at_u32).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?;
    bytes::put32(&mut blob, 16, imports_count).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?;
    let format = match rows {
        ImportRows::Plain => DYLD_CHAINED_IMPORT,
        #[cfg(feature = "native")]
        ImportRows::Addend64 => DYLD_CHAINED_IMPORT_ADDEND64,
    };
    bytes::put32(&mut blob, 20, format).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?;
    bytes::put32(&mut blob, 24, 0).ok_or(ChainError::Incomplete { what: "Mach-O fixup header" })?; // symbols_format: not compressed
    Ok((LinearGuard::dismiss(blob), LinearGuard::dismiss(slots)))
}

/// Returns `(lead, name_bytes)` for a Mach-O symbol table / chained-import name: strips
/// `VERBATIM` (`\x01`) with no leading `_`, otherwise prepends `_`.
fn macho_sym_parts(name: &str) -> (&'static [u8], &[u8]) {
    match name.as_bytes().split_first() {
        Some((&synthetic::VERBATIM, rest)) => (b"", rest),
        Some(_) | None => (b"_", name.as_bytes()),
    }
}

/// Resolves program import `import` locally when defined by the merged native image (`native.direct`)
/// or when it names a Mach-O linker-synthesized symbol (`section$start$...`, `section$end$...`,
/// `segment$...`, `___dso_handle`, `__mh_*_header`).
fn resolve_direct_macho(laid: &Laid<'_, '_>, native: Option<&Merged<'_>>, is_dylib: bool, import: u32) -> Option<u64> {
    #[cfg(not(feature = "native"))]
    let _ = native;
    #[cfg(feature = "native")]
    if let Some(target) = native.and_then(|m| {
        m.direct
            .binary_search_by_key(&import, |&(row, _)| row)
            .ok()
            .and_then(|i| m.direct.get(i))
            .map(|&(_, target)| target)
    }) {
        return Some(target);
    }
    usize::try_from(import)
        .ok()
        .and_then(|idx| laid.imports.get(idx))
        .and_then(|imp| laid.resolve_synthetic(Platform::MacosArm64, is_dylib, imp.name))
}

/// Strips a single leading `_` (or `VERBATIM` `\x01` + `_`) from a Mach-O symbol name so C and
/// Rust import names can be matched uniformly against known pure-C dylib symbol namespaces.
#[cfg(feature = "native")]
fn strip_macho_sym_prefix(name: &[u8]) -> &[u8] {
    let name = name.strip_prefix(&[synthetic::VERBATIM]).unwrap_or(name);
    name.strip_prefix(b"_").unwrap_or(name)
}

/// Returns true if any undefined symbol in `kept` (program imports) or `native` (C object imports)
/// satisfies `pred` on its unprefixed C symbol name.
#[cfg(feature = "native")]
fn any_undef_symbol(
    laid: &Laid<'_, '_>,
    kept: &[u32],
    native: Option<&Merged<'_>>,
    mut pred: impl FnMut(&[u8]) -> bool,
) -> bool {
    for &k in kept {
        if let Ok(idx) = usize::try_from(k) {
            if let Some(imp) = laid.imports.get(idx) {
                if pred(strip_macho_sym_prefix(imp.name.as_bytes())) {
                    return true;
                }
            }
        }
    }
    #[cfg(feature = "native")]
    if let Some(m) = native {
        for imp in m.imports.iter() {
            if pred(strip_macho_sym_prefix(imp.name)) {
                return true;
            }
        }
    }
    false
}

/// Dead-strips provably unused `LC_LOAD_DYLIB` entries from `native.libraries` (analogous to
/// `ld64 -dead_strip_dylibs`). The shared `tail` always emits libSystem first.
/// - When the image has zero undefined external symbols at all (`kept.is_empty()` and
///   `native.imports.is_empty()`), no extra dylib can satisfy a bind, so all extra dylibs are
///   dropped.
/// - Pure-C system dylibs with closed symbol namespaces (`libiconv`, `libz`, `libresolv`) are
///   dropped unless at least one undefined symbol actually references that library's namespace
///   (eliminating the stray 0-symbol `/usr/lib/libiconv.2.dylib` pulled in by `libc`'s unused
///   `#[link(name = "iconv")]`).
/// - Objective-C dylibs, frameworks, and unknown third-party dylibs are preserved whenever the
///   image has undefined imports, since ObjC classes may be looked up dynamically at runtime.
#[cfg(feature = "native")]
fn dead_strip_libraries<'n>(
    laid: &Laid<'_, '_>,
    kept: &[u32],
    native: Option<&'n Merged<'_>>,
) -> CapVec<&'n str> using alloc: Alloc<'_> {
    let mut out = CapVec::new();
    let Some(m) = native else {
        return out;
    };
    if m.libraries.is_empty() {
        return out;
    }
    if kept.is_empty() && m.imports.is_empty() {
        return out;
    }
    for lib in m.libraries.iter() {
        let keep = match lib.as_str() {
            "/usr/lib/libiconv.2.dylib" | "/usr/lib/libiconv.dylib" => any_undef_symbol(laid, kept, native, |s| {
                s.starts_with(b"iconv") || s.starts_with(b"libiconv") || s.starts_with(b"_libiconv")
            }),
            "/usr/lib/libz.1.dylib" | "/usr/lib/libz.dylib" => any_undef_symbol(laid, kept, native, |s| {
                s.starts_with(b"deflate")
                    || s.starts_with(b"inflate")
                    || s.starts_with(b"adler32")
                    || s.starts_with(b"crc32")
                    || s.starts_with(b"compress")
                    || s.starts_with(b"uncompress")
                    || s.starts_with(b"gz")
                    || s.starts_with(b"zlib")
                    || s == b"zError"
                    || s == b"get_crc_table"
            }),
            "/usr/lib/libresolv.9.dylib" | "/usr/lib/libresolv.dylib" => any_undef_symbol(laid, kept, native, |s| {
                s.starts_with(b"res_")
                    || s.starts_with(b"dn_")
                    || s.starts_with(b"ns_")
                    || s.starts_with(b"__res_")
                    || s.starts_with(b"b64_")
                    || s.starts_with(b"p_")
                    || s.starts_with(b"sym_")
            }),
            _ => true,
        };
        if keep {
            out.push(lib.as_str());
        }
    }
    out
}

#[cfg(not(feature = "native"))]
fn dead_strip_libraries<'n>(
    _laid: &Laid<'_, '_>, _kept: &[u32], _native: Option<&'n Merged<'_>>,
) -> CapVec<&'n str> using alloc: Alloc<'_> { CapVec::new() }

/// The chained fixups blob, and each fixup slot's encoded value by image offset: the
/// program's imports are named with the platform's `_` and bind to libSystem (ordinal 1) when
/// libSystem is the sole dylib, or by flat lookup (`FLAT_LOOKUP`, `BIND_SPECIAL_DYLIB_FLAT_LOOKUP`)
/// across all `LC_LOAD_DYLIB`s when a merged native image brings additional live libraries (e.g.
/// `libobjc.A.dylib`, frameworks); a native image's own imports (native_merge.rs) follow, by flat
/// lookup (or ordinal 1 when all extra dylibs were dead-stripped), with their addends (`Addend64` rows then).
/// Populates `active_libraries` with the live non-libSystem `LC_LOAD_DYLIB` install names.
fn chained_par<'n, R: ExportRunner>(
    laid: &Laid<'_, '_>,
    native: Option<&'n Merged<'_>>,
    is_dylib: bool,
    segs: &[Seg],
    runner: &R,
) -> Result<(CapVec<u8>, CapVec<(u64, u64)>, CapVec<u32>, CapVec<Option<u32>>, CapVec<&'n str>), ExportError> using alloc: Alloc<'_> {
    let mut chain_segs = LinearGuard::new(CapVec::try_with_capacity(segs.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    for seg in segs {
        chain_segs.push(ChainSeg { vm: seg.vm, vm_size: seg.vm_size, fixups: seg.fixups });
    }
    // A program import defined by the native image or synthesized by the linker becomes a rebase;
    // the rows left keep their order (`kept`, and each import's new row in `row_of`).
    // Pre-resolve into a `Sync` slice (`direct_of`) so the parallel fixup pass captures no `!Sync`
    // `Laid` reference and resolves each fixup in O(1).
    let mut kept = LinearGuard::new(CapVec::try_with_capacity(laid.imports.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    let mut row_of = LinearGuard::new(CapVec::try_with_capacity(laid.imports.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    let mut direct_of = LinearGuard::new(CapVec::try_with_capacity(laid.imports.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    for k in 0..laid.imports.len() {
        let k_u32 = u32::try_from(k).map_err(|cause| ExportError::Integer { cause, what: "a program import index", len: usize_to_u64(k) })?;
        match resolve_direct_macho(laid, native, is_dylib, k_u32) {
            None => {
                let next_row = u32::try_from(kept.len()).map_err(|cause| ExportError::Integer { cause, what: "a program import index", len: usize_to_u64(kept.len()) })?;
                row_of.push(Some(next_row));
                direct_of.push(None);
                kept.push(k_u32);
            }
            Some(target) => {
                row_of.push(None);
                direct_of.push(Some(target));
            }
        }
    }
    // Resolve program fixups to `Chain` entries in parallel, then append native fixups (sorted).
    let prog_fixups = laid.fixups.as_slice();
    let const_at = laid.const_at;
    let data_at = laid.data_at;
    let const_len = usize_to_u64(laid.konst.len());
    let data_len = usize_to_u64(laid.data.len());
    let row_of_slice = row_of.as_slice();
    let direct_of_slice = direct_of.as_slice();
    let mut prog_chains = LinearGuard::new(
        CapVec::try_from_elem(Err(ExportError::IncompleteWorker { what: "Mach-O program fixups" }), prog_fixups.len())
            .map_err(|cause| ExportError::Allocation { what: "Mach-O program fixups", cause })?,
        move |v| v.drop_with(alloc),
    );
    runner.try_for_each_chunk_mut(prog_chains.as_mut_slice(), 512, |start, chunk| {
        let rebase = |target: u64| Chain::untagged(target).ok_or(ExportError::TooLarge { what: REBASE_TOO_FAR, len: target });
        for (i, slot) in chunk.iter_mut().enumerate() {
            let Some(&f) = prog_fixups.get(start + i) else { continue };
            let in_region = |at: u64, len: u64| len >= 8 && f.at >= at && f.at - at <= len - 8;
            if !in_region(const_at, const_len) && !in_region(data_at, data_len) {
                *slot = Err(ExportError::TooLarge { what: "a chained slot outside file-backed data", len: f.at });
                continue;
            }
            *slot = match f.to {
                FixTo::Rebase { target } => rebase(target).map(|to| (f.at, to)),
                FixTo::Bind { import } => usize_of(u64::from(import), "a program import index").and_then(|idx| {
                    match direct_of_slice.get(idx).copied().flatten() {
                        Some(target) => rebase(target).map(|to| (f.at, to)),
                        None => row_of_slice.get(idx).copied().flatten()
                            .ok_or(ExportError::TooLarge { what: "a program import index", len: u64::from(import) })
                            .map(|row| (f.at, Chain::Bind { import: row })),
                    }
                }),
            };
        }
    }).map_err(|error| ExportError::Runner { what: "Mach-O program fixups", error })?;
    LinearGuard::dismiss(direct_of).free();
    #[cfg(feature = "native")]
    let native_fixups = native.map_or(0, |m| m.fixups.len());
    #[cfg(not(feature = "native"))]
    let native_fixups = 0;
    let mut all = LinearGuard::new(
        CapVec::try_with_capacity(laid.fixups.len() + native_fixups).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?,
        move |v| v.drop_with(alloc),
    );
    for &entry in prog_chains.iter() {
        all.push(entry?);
    }
    LinearGuard::dismiss(prog_chains).free();
    #[cfg(feature = "native")]
    if let Some(m) = native {
        // Rebase native import ordinals when synthetic program imports left `kept` (so `m.fixups`'s
        // `first_row` counted `laid.imports.len() - m.direct.len()`, whereas `kept.len()` may be
        // smaller by the number of synthetically resolved program imports).
        let native_base_orig = laid.imports.len().saturating_sub(m.direct.len());
        let native_base_actual = kept.len();
        let shift_ord = u32::try_from(native_base_orig.saturating_sub(native_base_actual))
            .map_err(|cause| ExportError::Integer { cause, what: "a chained import base", len: usize_to_u64(native_base_orig.saturating_sub(native_base_actual)) })?;
        if shift_ord == 0 {
            all.extend_from_slice(&m.fixups);
        } else {
            for &(at, chain) in m.fixups.iter() {
                let adj = match chain {
                    Chain::Bind { import } => Chain::Bind {
                        import: import.checked_sub(shift_ord)
                            .ok_or(ExportError::TooLarge { what: "a native chained import shift", len: u64::from(import) })?,
                    },
                    Chain::Rebase { .. } => chain,
                };
                all.push((at, adj));
            }
        }
    }
    let active_libraries = LinearGuard::new(dead_strip_libraries(laid, &kept, native), move |v| v.drop_with(alloc));
    #[cfg(not(feature = "native"))]
    let (rows, count) = (ImportRows::Plain, kept.len());
    #[cfg(feature = "native")]
    let (rows, count) = match native {
        None => (ImportRows::Plain, kept.len()),
        Some(m) => (ImportRows::Addend64, kept.len() + m.imports.len()),
    };
    let program_ordinal = if !active_libraries.is_empty() {
        FLAT_LOOKUP
    } else {
        1
    };
    let mut all_imports = LinearGuard::new(CapVec::try_with_capacity(count).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    for &k in kept.iter() {
        let Some(imp) = laid.imports.get(usize_of(u64::from(k), "a program import index")?) else {
            return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(k) });
        };
        let (lead, name) = macho_sym_parts(imp.name);
        all_imports.push(ChainImport { lead, name, ordinal: program_ordinal, weak: imp.weak, addend: 0 });
    }
    #[cfg(feature = "native")]
    if let Some(m) = native {
        if active_libraries.is_empty() {
            for &imp in m.imports.iter() {
                all_imports.push(ChainImport { ordinal: 1, ..imp });
            }
        } else {
            all_imports.extend_from_slice(&m.imports);
        }
    }
    let (blob, slots) = chained_fixups_par(&all, |c: &(u64, Chain)| *c, &chain_segs, rows, &all_imports, runner)
        .map_err(|error| match error {
            ChainError::Allocation { what, cause } => ExportError::Allocation { what, cause },
            ChainError::Runner { what, error } => ExportError::Runner { what, error },
            ChainError::Incomplete { what } => ExportError::IncompleteWorker { what },
            ChainError::Format(e) => match e.cause {
                Some(cause) => ExportError::Integer { what: e.what, len: e.len, cause },
                None => ExportError::TooLarge { what: e.what, len: e.len },
            },
        })?;
    Ok((blob, slots, LinearGuard::dismiss(kept), LinearGuard::dismiss(row_of), LinearGuard::dismiss(active_libraries)))
}

/// One resolved symbol exported by a Mach-O `MH_DYLIB` (already prefixed with `_` for macOS C ABI,
/// sorted ascending and unique by `name`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DylibExport<'n> {
    pub name: &'n [u8],
    pub at: u64,
}

enum OutputKind<'e> {
    Executable,
    Dylib {
        install_name: &'e str,
        exports: &'e [DylibExport<'e>],
    },
}

/// A segment's command: at its image offset past `base` (`__PAGEZERO` is always at 0).
fn segment(seg: &Seg, base: u64) -> Segment<'static> {
    let vmaddr = if seg.name == "__PAGEZERO" { 0 } else { base + seg.vm };
    Segment { name: seg.name, vmaddr, vm_size: seg.vm_size, file: seg.file, file_size: seg.file_size, prot: seg.prot, flags: seg.flags }
}

/// `section_64`: `addr` an image offset, `offset` its file offset (0 for zero fill).
fn section<'s>(name: &'s str, seg: &'s str, base: u64, addr: u64, size: u64, offset: u64, align: u32, flags: u32) -> Section<'s> {
    Section { name, seg, addr: base + addr, size, offset, align, flags, reserved1: 0 }
}

/// Returns `(sanitized_len, has_nul)` in one pass over `name`'s bytes (for Mach-O `strtab`).
#[inline]
fn sanitized_info(name: &str) -> (usize, bool) {
    let bytes = name.as_bytes();
    if !bytes.contains(&0) {
        (bytes.len(), false)
    } else {
        (bytes.iter().filter(|&&b| b != 0).count(), true)
    }
}

/// Writes `laid` as a Mach-O executable into `out` (its contents replaced): the file, whole,
/// signed. `identifier` is the signature's; `seed` joins the content in the file's `LC_UUID`
/// (the profile's digest, or zeros). Returns the UUID.
pub fn write(laid: &Laid<'_, '_>, eh: &EhSections, identifier: &str, seed: &[u8; 32], out: &mut CapVec<u8>) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_native(laid, eh, None, &[], identifier, seed, out)
}

/// [`write`] with the program's native image merged (native_merge.rs) and optional local
/// `N_SECT` function symbol names (`symbol_names`): its two segments after the program's, its
/// libraries after libSystem, its fixups and import rows in the one chained blob,
/// `MH_HAS_TLV_DESCRIPTORS` when it has thread-locals. The layout's plan must be [`plan_for`]
/// of the image's libraries: a header past the room it kept is `ExportError::HeaderRoom`.
pub fn write_native(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    seed: &[u8; 32],
    out: &mut CapVec<u8>,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    let mut times = ExportLinkTimes::default();
    write_native_par(laid, eh, native, symbol_names, identifier, seed, out, &SequentialExportRunner, &mut times)
}

/// Parallel [`write_native`]: O(1) symbol name index, single exact reservation of `link` and `out`,
/// parallel `__text` copy, and parallel 4 KiB ad-hoc SHA-256 page signing (bit-for-bit identical
/// to [`write_native`], Rule 25).
pub fn write_native_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    seed: &[u8; 32],
    out: &mut CapVec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_native_with_producer_par(laid, eh, native, symbol_names, identifier, DEFAULT_PRODUCER, seed, out, runner, times)
}

/// Parallel [`write_native_par`] with an explicit compiler provenance string (`__TEXT,__blaze_ver`).
pub fn write_native_with_producer_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    producer: &str,
    seed: &[u8; 32],
    out: &mut CapVec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_image_par(laid, None, eh, native, symbol_names, identifier, producer, OutputKind::Executable, seed, out, runner, times)
}

pub(crate) fn write_native_with_producer_direct_par_into_sink<R: ExportRunner, S: EmitSink>(
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    eh: &EhSections,
    debug_line_bytes: &[u8],
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    producer: &str,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
    plant: impl Planted<Plant>,
) -> Result<Result<[u8; 16], ExportError>, S::Error> using alloc: Alloc<'_> {
    write_image_par_into_sink(
        laid, Some((members, text_plan)), eh, debug_line_bytes, native, symbol_names, identifier, producer,
        OutputKind::Executable, seed, sink, runner, times, plant,
    )
}

/// Parallel Mach-O `MH_DYLIB` writer: no `__PAGEZERO`, `__TEXT` at `vmaddr = 0`, `LC_ID_DYLIB`
/// with `install_name`, `LC_DYLD_EXPORTS_TRIE` & `LC_SYMTAB` external defined symbols for
/// `exports`, no `LC_MAIN` or `LC_LOAD_DYLINKER`, ad-hoc signed with `is_main = false`.
pub fn write_dylib_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections,
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    install_name: &str,
    exports: &[DylibExport<'_>],
    producer: &str,
    seed: &[u8; 32],
    out: &mut CapVec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_image_par(
        laid,
        None,
        eh,
        native,
        symbol_names,
        identifier,
        producer,
        OutputKind::Dylib { install_name, exports },
        seed,
        out,
        runner,
        times,
    )
}

/// Direct-write variant of [`write_dylib_par`] (`mold`-style).
pub(crate) fn write_dylib_direct_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    eh: &EhSections,
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    install_name: &str,
    exports: &[DylibExport<'_>],
    producer: &str,
    seed: &[u8; 32],
    out: &mut CapVec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    write_image_par(
        laid,
        Some((members, text_plan)),
        eh,
        native,
        symbol_names,
        identifier,
        producer,
        OutputKind::Dylib { install_name, exports },
        seed,
        out,
        runner,
        times,
    )
}

const STRTAB_CHUNK_SYMS: usize = 512;


fn write_image_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    text_emit: Option<(&[Member<'_>], &TextEmitPlan<'_>)>,
    eh: &EhSections,
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    producer: &str,
    kind: OutputKind<'_>,
    seed: &[u8; 32],
    out: &mut CapVec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> using alloc: Alloc<'_> {
    let mut sink = ContiguousSink(VecImageSink::new(out, alloc));
    match write_image_par_into_sink(laid, text_emit, eh, &[], native, symbol_names, identifier, producer, kind, seed, &mut sink, runner, times, NoPlant) {
        Ok(image) => image,
        Err(never) => match never {},
    }
}

fn write_image_par_into_sink<R: ExportRunner, S: EmitSink>(
    laid: &Laid<'_, '_>,
    text_emit: Option<(&[Member<'_>], &TextEmitPlan<'_>)>,
    eh: &EhSections,
    debug_line_bytes: &[u8],
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    producer: &str,
    kind: OutputKind<'_>,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
    plant: impl Planted<Plant>,
) -> Result<Result<[u8; 16], ExportError>, S::Error> using alloc: Alloc<'_> {
    match plan_and_write_image_par(laid, text_emit, eh, debug_line_bytes, native, symbol_names, identifier, producer, kind, seed, sink, runner, times, plant) {
        Ok(image) => image,
        Err(error) => Ok(Err(error)),
    }
}

fn plan_and_write_image_par<R: ExportRunner, S: EmitSink>(
    laid: &Laid<'_, '_>,
    text_emit: Option<(&[Member<'_>], &TextEmitPlan<'_>)>,
    eh: &EhSections,
    debug_line_bytes: &[u8],
    native: Option<&Merged<'_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    producer: &str,
    kind: OutputKind<'_>,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
    plant: impl Planted<Plant>,
) -> Result<Result<Result<[u8; 16], ExportError>, S::Error>, ExportError> using alloc: Alloc<'_> {
    let t_write = runner.now_ns();
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" });
    }
    if identifier.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "code signature identifier" });
    }
    // Laid is publicly mutable. Re-establish the image bound before adding
    // the slide, aligning file ends or forming section addresses.
    let outside = ExportError::TooLarge { what: "a range outside the Mach-O image", len: laid.end };
    let fits = |at: u64, len: u64| at <= laid.end && len <= laid.end - at;
    if laid.end > 1 << 32
        || !fits(laid.text_at, laid.text_len_bytes())
        || !fits(laid.const_at, usize_to_u64(laid.konst.len()))
        || !fits(laid.data_at, usize_to_u64(laid.data.len()))
        || !fits(laid.zero_at, laid.zero_len)
        || !fits(laid.got_at, usize_to_u64(laid.imports.len()).saturating_mul(8))
        || !fits(laid.fn_got_at, usize_to_u64(laid.fn_got_count).saturating_mul(8))
        || laid.inits.map_or(false, |(at, len)| !fits(at, len))
        || laid.placed_sections.iter().any(|s| !fits(s.at, s.len) || !s.align.is_power_of_two())
        || laid.placed.iter().any(|p| p.at > laid.end)
        || laid.regular_data_end > laid.end || laid.regular_const_end > laid.end
        || !fits(eh.eh_frame_at, usize_to_u64(eh.eh_frame.len()))
        || !fits(eh.except_tab_at, usize_to_u64(eh.except_tab.len()))
        || !fits(eh.unwind_info_at, usize_to_u64(eh.unwind_info.len()))
        || !fits(eh.eh_frame_hdr_at, usize_to_u64(eh.eh_frame_hdr.len()))
    {
        return Err(outside);
    }
    let is_dylib = matches!(kind, OutputKind::Dylib { .. });
    if !is_dylib && (laid.entry % 4 != 0 || laid.entry < laid.text_at
        || laid.text_end().checked_sub(laid.entry).map_or(true, |n| n < 4))
    {
        return Err(ExportError::TooLarge { what: "misaligned LC_MAIN or entry outside __text", len: laid.entry });
    }
    let base = if is_dylib { 0 } else { BASE };
    let has_const = !laid.konst.is_empty();
    let has_data = !laid.data.is_empty() || laid.zero_len > 0;
    // `__TEXT` holds the code, the unwind tables (eh_out.rs), and the null-terminated `__blaze_ver` stamp.
    let ver_at = eh.end();
    let ver_len = u64_of(producer.len().saturating_add(1), "__TEXT,__blaze_ver")?;
    let ver_end = ver_at.checked_add(ver_len).ok_or(ExportError::TooLarge { what: "__TEXT,__blaze_ver", len: u64::MAX })?;
    if has_const && ver_end > laid.const_at {
        return Err(ExportError::HeaderRoom { what: "__TEXT,__blaze_ver", need: ver_end, room: laid.const_at });
    }
    if !has_const && has_data && ver_end > laid.data_at {
        return Err(ExportError::HeaderRoom { what: "__TEXT,__blaze_ver", need: ver_end, room: laid.data_at });
    }
    if !has_const && !has_data && ver_end > laid.end {
        return Err(ExportError::HeaderRoom { what: "__TEXT,__blaze_ver", need: ver_end, room: laid.end });
    }
    let text_size = up(ver_end, PAGE)?;
    let const_size = up(u64_of(laid.konst.len(), "__DATA_CONST")?, PAGE)?;
    let data_file = up(u64_of(laid.data.len(), "__DATA")?, PAGE)?;
    let mut file_end = text_size;
    let mut segs = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    if !is_dylib {
        segs.push(Seg { name: "__PAGEZERO", vm: 0, vm_size: BASE, file: 0, file_size: 0, prot: 0, flags: 0, fixups: false });
    }
    segs.push(Seg { name: "__TEXT", vm: 0, vm_size: text_size, file: 0, file_size: text_size, prot: VM_PROT_READ | VM_PROT_EXECUTE, flags: 0, fixups: false });
    if has_const {
        segs.push(Seg {
            name: "__DATA_CONST",
            vm: laid.const_at,
            vm_size: const_size,
            file: laid.const_at,
            file_size: const_size,
            prot: VM_PROT_READ | VM_PROT_WRITE,
            flags: SG_READ_ONLY,
            fixups: true,
        });
        file_end = laid.const_at + const_size;
    }
    if has_data {
        let (file, file_size) = match laid.data.is_empty() {
            true => (0, 0),
            false => (laid.data_at, data_file),
        };
        segs.push(Seg {
            name: "__DATA",
            vm: laid.data_at,
            vm_size: laid.end - laid.data_at,
            file,
            file_size,
            prot: VM_PROT_READ | VM_PROT_WRITE,
            flags: 0,
            fixups: true,
        });
        if file_size > 0 {
            file_end = laid.data_at + data_file;
        }
    }
    // The native image: its code segment, then its data segment, after every region of the
    // program; in the file, on the page after the program's file bytes.
    let mut vm_end = laid.end;
    #[cfg(feature = "native")]
    let mut native_file = 0u64;
    #[cfg(feature = "native")]
    if let Some(m) = native {
        if m.text_at != laid.end || m.data_at < m.text_at || m.file_end < m.data_at
            || m.end.checked_add(base).is_none() || m.file_end > m.end || m.file_end - m.text_at != usize_to_u64(m.bytes.len())
            || m.file_end - m.text_at > u64::from(u32::MAX)
            || m.code.iter().any(|s| s.at < m.text_at || s.at > m.data_at || s.len > m.data_at - s.at)
            || m.data.iter().any(|s| s.at < m.data_at || s.at > m.end || s.len > m.end - s.at
                || (!s.zero && (s.at > m.file_end || s.len > m.file_end - s.at)))
        {
            return Err(ExportError::TooLarge { what: "a native Mach-O segment range", len: m.end });
        }
        native_file = up(file_end, PAGE)?;
        let code = m.data_at - m.text_at;
        segs.push(Seg {
            name: NATIVE_TEXT,
            vm: m.text_at,
            vm_size: code,
            file: native_file,
            file_size: code,
            prot: VM_PROT_READ | VM_PROT_EXECUTE,
            flags: 0,
            fixups: false,
        });
        let data_file = up(m.file_end.max(m.data_at) - m.data_at, PAGE)?;
        segs.push(Seg {
            name: NATIVE_DATA,
            vm: m.data_at,
            vm_size: m.end - m.data_at,
            file: native_file + code,
            file_size: data_file,
            prot: VM_PROT_READ | VM_PROT_WRITE,
            flags: 0,
            fixups: true,
        });
        file_end = native_file + code + data_file;
        vm_end = m.end;
    }

    // Both ends are page-aligned. Keep __LINKEDIT last in VM, on disk, and in the chained starts
    // segment list. The debug section is file-readable and has no runtime access or fixups.
    let debug_file = file_end;
    let debug_len = u64_of(debug_line_bytes.len(), "__DWARF,__debug_line")?;
    if debug_len != 0 {
        let overflow = ExportError::TooLarge { what: "__DWARF", len: u64::MAX };
        let size = debug_len.checked_add(PAGE - 1).ok_or(overflow)? & !(PAGE - 1);
        let next_file = file_end.checked_add(size).ok_or(overflow)?;
        let next_vm = vm_end.checked_add(size).ok_or(overflow)?;
        segs.push(Seg {
            name: "__DWARF",
            vm: vm_end,
            vm_size: size,
            file: debug_file,
            file_size: size,
            prot: 0,
            flags: 0,
            fixups: false,
        });
        file_end = next_file;
        vm_end = next_vm;
    }

    // Build all non-`__LINKEDIT` sections once so both `LC_SEGMENT_64` and `n_sect` lookup
    // for dylib external defined symbols agree by construction.
    let n = laid.imports.len();
    let got_size = 8 * u64_of(n, "GOT count")?;
    let text_sections: [Section<'_>; TEXT_SECTIONS] = [
        section("__text", "__TEXT", base, laid.text_at, laid.text_len_bytes(), laid.text_at, 4, S_CODE),
        section("__eh_frame", "__TEXT", base, eh.eh_frame_at, u64_of(eh.eh_frame.len(), "__eh_frame")?, eh.eh_frame_at, 3, S_EH_FRAME),
        section("__gcc_except_tab", "__TEXT", base, eh.except_tab_at, u64_of(eh.except_tab.len(), "__gcc_except_tab")?, eh.except_tab_at, 2, S_REGULAR),
        section("__unwind_info", "__TEXT", base, eh.unwind_info_at, u64_of(eh.unwind_info.len(), "__unwind_info")?, eh.unwind_info_at, 2, S_REGULAR),
        section(BLAZE_VER_SECTION, "__TEXT", base, ver_at, ver_len, ver_at, 0, S_REGULAR),
    ];
    let mut const_sections = LinearGuard::new(
        CapVec::try_with_capacity(DATA_CONST_SECTIONS + laid.placed_sections.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?,
        move |v| v.drop_with(alloc),
    );
    {
        let mut cursor = laid.got_at + got_size;
        if n > 0 {
            const_sections.push(section("__got", "__DATA_CONST", base, laid.got_at, got_size, laid.got_at, 3, S_NON_LAZY_SYMBOL_POINTERS));
        }
        if laid.fn_got_count > 0 {
            cursor = laid.fn_got_at + 8 * u64_of(laid.fn_got_count, "local function GOT count")?;
        }
        if let Some((at, len)) = laid.inits {
            cursor = at + len;
            const_sections.push(section("__mod_init_func", "__DATA_CONST", base, at, len, at, 3, S_MOD_INIT_FUNC_POINTERS));
        }
        let const_start = up(cursor, 16)?;
        let rest = laid.regular_const_end.saturating_sub(const_start);
        if rest > 0 {
            const_sections.push(section("__const", "__DATA_CONST", base, const_start, rest, const_start, 4, S_REGULAR));
        }
        for s in laid.placed_sections.iter() {
            if !s.writable {
                const_sections.push(section(s.section, "__DATA_CONST", base, s.at, s.len, s.at, s.align.trailing_zeros(), S_REGULAR));
            }
        }
    }
    let mut data_sections = LinearGuard::new(
        CapVec::try_with_capacity(DATA_SECTIONS + laid.placed_sections.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?,
        move |v| v.drop_with(alloc),
    );
    {
        let reg_data_len = laid.regular_data_end.saturating_sub(laid.data_at);
        if reg_data_len > 0 {
            data_sections.push(section("__data", "__DATA", base, laid.data_at, reg_data_len, laid.data_at, 4, S_REGULAR));
        }
        for s in laid.placed_sections.iter() {
            if s.writable {
                data_sections.push(section(s.section, "__DATA", base, s.at, s.len, s.at, s.align.trailing_zeros(), S_REGULAR));
            }
        }
        if laid.zero_len > 0 {
            data_sections.push(section("__bss", "__DATA", base, laid.zero_at, laid.zero_len, 0, 4, S_ZEROFILL));
        }
    }

    let dylib_exports: &[DylibExport<'_>] = match kind {
        OutputKind::Executable => &[],
        OutputKind::Dylib { exports, .. } => exports,
    };
    let mut extdef_nsect = LinearGuard::new(CapVec::try_with_capacity(dylib_exports.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    if !dylib_exports.is_empty() {
        let mut sect_ranges = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        for seg in segs.iter() {
            match seg.name {
                "__TEXT" => {
                    for s in text_sections.iter() {
                        sect_ranges.push((s.addr - base, s.size));
                    }
                }
                "__DATA_CONST" => {
                    for s in const_sections.iter() {
                        sect_ranges.push((s.addr - base, s.size));
                    }
                }
                "__DATA" => {
                    for s in data_sections.iter() {
                        sect_ranges.push((s.addr - base, s.size));
                    }
                }

                #[cfg(feature = "native")]
                NATIVE_TEXT | NATIVE_DATA => {
                    let sects: &[Sect] = match native {
                        Some(m) if seg.name == NATIVE_TEXT => &m.code,
                        Some(m) => &m.data,
                        None => &[],
                    };
                    for s in sects {
                        sect_ranges.push((s.at, s.len));
                    }
                }
                _ => {}
            }
        }
        // Keep the command index even when VM order differs. End labels prefer
        // the first command ending there, but only when no section contains them.
        let mut ranges = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let mut ends = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        for (index, &(start, size)) in sect_ranges.iter().enumerate() {
            let end = start.checked_add(size).ok_or(ExportError::TooLarge { what: "a dylib section end", len: start })?;
            if size != 0 {
                ranges.push((start, end, index));
            }
            ends.push((end, index));
        }
        ranges.sort_unstable();
        ends.sort_unstable();
        if ranges.iter().zip(ranges.iter().skip(1)).any(|(a, b)| a.1 > b.0) {
            return Err(ExportError::TooLarge { what: "overlapping dylib sections", len: usize_to_u64(ranges.len()) });
        }
        for exp in dylib_exports {
            let inside = ranges.partition_point(|&(_, end, _)| end <= exp.at);
            let sect_idx = ranges.get(inside).filter(|&&(start, _, _)| start <= exp.at).map(|&(_, _, index)| index)
                .or_else(|| {
                    let k = ends.partition_point(|&(end, _)| end < exp.at);
                    ends.get(k).filter(|&&(end, _)| end == exp.at).map(|&(_, index)| index)
                })
                .ok_or(ExportError::TooLarge { what: "a dylib export outside every section", len: exp.at })?;
            let n_sect = u8::try_from(sect_idx + 1).map_err(|cause| ExportError::Integer { cause,
                what: "a dylib export's section index past 255",
                len: u64::try_from(sect_idx + 1).unwrap_or(u64::MAX),
            })?;
            extdef_nsect.push(n_sect);
        }
    }

    // `__LINKEDIT`'s pieces, at offsets from its start.
    let chain_segments = LinearGuard::new(segs_with_linkedit(&segs, vm_end), move |v| v.drop_with(alloc));
    let (fixups_blob, slots, kept_imports, import_row_of, active_libraries) = chained_par(
        laid,
        native,
        is_dylib,
        &chain_segments,
        runner,
    )?;
    LinearGuard::dismiss(chain_segments).free();
    let fixups_blob = LinearGuard::new(fixups_blob, move |v| v.drop_with(alloc));
    let mut slots = LinearGuard::new(slots, move |v| v.drop_with(alloc));
    if plant.has(Plant::CorruptRelocAddend) {
        if let Some((_, word)) = slots.iter_mut().find(|(_, word)| *word >> 63 == 0) {
            let target_mask = (1 << 36) - 1;
            *word = (*word & !target_mask) | (word.wrapping_add(8) & target_mask);
        }
    }
    let kept_imports = LinearGuard::new(kept_imports, move |v| v.drop_with(alloc));
    let import_row_of = LinearGuard::new(import_row_of, move |v| v.drop_with(alloc));
    let active_libraries = LinearGuard::new(active_libraries, move |v| v.drop_with(alloc));
    let mut link = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let link_off = file_end;
    let fixups_at = u64_of(link.len(), "fixups offset")?;
    link.extend_from_slice(&fixups_blob);
    bytes::pad(&mut link, 8, ExportError::TooLarge { what: "__LINKEDIT alignment", len: u64::MAX },
        |cause| ExportError::Allocation { what: "__LINKEDIT padding", cause })?;
    let (trie_at, trie_len) = if is_dylib {
        let mut trie_entries = LinearGuard::new(CapVec::try_with_capacity(dylib_exports.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
        for exp in dylib_exports {
            trie_entries.push((exp.name, EXPORT_KIND_REGULAR, exp.at));
        }
        let trie = encode_export_trie(&trie_entries).map_err(|e| match e {
            TrieError::Shape { what, .. } => ExportError::InvalidExportName { what },
            TrieError::TooLarge { what, len } => ExportError::TooLarge { what, len },
            TrieError::Integer { what, len, cause } => ExportError::Integer { what, len, cause },
            TrieError::Alloc(cause) => ExportError::Allocation { what: "LC_DYLD_EXPORTS_TRIE", cause },
        })?;
        let trie = LinearGuard::new(trie, move |v| v.drop_with(alloc));
        let at = u64_of(link.len(), "exports trie offset")?;
        let len = u64_of(trie.len(), "exports trie length")?;
        link.extend_from_slice(&trie);
        bytes::pad(&mut link, 8, ExportError::TooLarge { what: "__LINKEDIT alignment", len: u64::MAX },
            |cause| ExportError::Allocation { what: "__LINKEDIT padding", cause })?;
        (at, len)
    } else {
        (0u64, 0u64)
    };
    let starts_at = u64_of(link.len(), "function starts offset")?;
    let mut homes = LinearGuard::new(CapVec::try_with_capacity(laid.placed.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    for p in laid.placed.iter() {
        homes.push(p.at);
    }
    homes.sort_unstable();
    dedup_by(&mut homes, |a, b| a == b);
    let mut last = 0u64;
    for &home in homes.iter() {
        bytes::uleb(&mut link, home - last);
        last = home;
    }
    link.push(0);
    bytes::pad(&mut link, 8, ExportError::TooLarge { what: "__LINKEDIT alignment", len: u64::MAX },
        |cause| ExportError::Allocation { what: "__LINKEDIT padding", cause })?;
    let starts_len = u64_of(link.len(), "function starts end")? - starts_at;
    let symtab_at = u64_of(link.len(), "the Mach-O symbol table offset")?;
    // Parallelize `sanitized_info` scans over `symbol_names`, then build a deterministic O(1)
    // index (keeping the lexicographically smallest name on duplicate `Symbol`, matching
    // `sort_unstable + dedup_by_key` byte-for-byte — Rule 25) and resolve in placement order.
    let mut local_syms = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    if !symbol_names.is_empty() {
        let sanitized = CapVec::try_from_elem(None, symbol_names.len())
            .map_err(|cause| ExportError::Allocation { what: "Mach-O symbol names", cause })?;
        let mut sanitized = LinearGuard::new(sanitized, move |v| v.drop_with(alloc));
        runner.try_for_each_chunk_mut(sanitized.as_mut_slice(), 512, |start, chunk| {
            for (i, slot) in chunk.iter_mut().enumerate() {
                if let Some(&(_, name)) = symbol_names.get(start + i) {
                    *slot = Some(sanitized_info(name));
                }
            }
        }).map_err(|error| ExportError::Runner { what: "Mach-O symbol names", error })?;
        if sanitized.iter().any(Option::is_none) {
            return Err(ExportError::IncompleteWorker { what: "Mach-O symbol names" });
        }
        let mut name_map: Map<Symbol, (&str, usize, bool)> = Map::new();
        for (&(sym, name), &(slen, has_nul)) in symbol_names.iter().zip(sanitized.iter().flatten()) {
            if slen == 0 {
                continue;
            }
            match name_map.get_mut(&sym) {
                Some(existing) => {
                    if name < existing.0 {
                        *existing = (name, slen, has_nul);
                    }
                }
                None => {
                    name_map.insert(sym, (name, slen, has_nul));
                }
            }
        }
        local_syms.reserve(laid.placed.len().min(name_map.len()));
        for p in laid.placed.iter() {
            if let Some(&(name, slen, has_nul)) = name_map.get(&p.symbol) {
                local_syms.push((name, slen, has_nul, base + p.at));
            }
        }
        name_map.free();
    }
    let n_local = local_syms.len();
    let n_extdef = dylib_exports.len();
    let n_undef = kept_imports.len();
    let mut local_strx = LinearGuard::new(CapVec::try_with_capacity(n_local).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    let mut extdef_strx = LinearGuard::new(CapVec::try_with_capacity(n_extdef).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    let mut import_strx = LinearGuard::new(CapVec::try_with_capacity(n_undef).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
    let next_strx = |at: u32, name_len: usize, extra: usize| {
        let what = "the Mach-O string table";
        let overflow = ExportError::TooLarge { what, len: u64::from(at) };
        let len = name_len.checked_add(extra).ok_or(overflow)?;
        let step = u32::try_from(len)
            .map_err(|cause| ExportError::Integer { cause, what, len: usize_to_u64(len) })?;
        at.checked_add(step).ok_or(overflow)
    };
    let mut strx = 2u32;
    for &(_name, slen, _has_nul, _value) in local_syms.iter() {
        local_strx.push(strx);
        strx = next_strx(strx, slen, 2)?;
    }
    for exp in dylib_exports {
        extdef_strx.push(strx);
        strx = next_strx(strx, exp.name.len(), 1)?;
    }
    for &k in kept_imports.iter() {
        let Some(import) = laid.imports.get(usize_of(u64::from(k), "a program import index")?) else {
            return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(k) });
        };
        let (lead, nb) = macho_sym_parts(import.name);
        import_strx.push(strx);
        strx = next_strx(strx, nb.len(), lead.len() + 1)?;
    }
    let strtab_raw_len = usize::try_from(strx)
        .map_err(|cause| ExportError::Integer { cause, what: "the Mach-O string table", len: u64::from(strx) })?;
    let total_syms = n_local.saturating_add(n_extdef).saturating_add(n_undef);

    // Write `nlist_64` entries in parallel directly into `link`.
    let nlist_start = link.len();
    let nlist_bytes = total_syms
        .checked_mul(16)
        .ok_or(ExportError::TooLarge { what: "the Mach-O symbol table", len: u64::MAX })?;
    let tail_len = n.checked_mul(4)
        .and_then(|size| size.checked_add(nlist_bytes))
        .and_then(|size| size.checked_add(strtab_raw_len))
        .ok_or(ExportError::TooLarge { what: "the Mach-O symbol tables", len: u64::MAX })?;
    let tables_end = link_off.saturating_add(symtab_at).saturating_add(usize_to_u64(tail_len));
    if tables_end > u64::from(u32::MAX) {
        return Err(ExportError::TooLarge { what: "the Mach-O symbol tables", len: tables_end });
    }
    link.try_reserve(tail_len).map_err(|cause| ExportError::Allocation { what: "the Mach-O symbol tables", cause })?;
    resize_zero(&mut link, nlist_start + nlist_bytes)?;
    if total_syms > 0 {
        let local_syms_slice = local_syms.as_slice();
        let local_strx_slice = local_strx.as_slice();
        let extdef_strx_slice = extdef_strx.as_slice();
        let extdef_nsect_slice = extdef_nsect.as_slice();
        let import_strx_slice = import_strx.as_slice();
        let kept_slice = kept_imports.as_slice();
        let imports_slice = laid.imports.as_slice();
        let extdef_end = n_local.saturating_add(n_extdef);
        let import_ordinal_desc = if !active_libraries.is_empty() {
            DYNAMIC_LOOKUP_ORDINAL
        } else {
            LIBSYSTEM_ORDINAL
        };
        {
            let nlist_region = link.get_mut(nlist_start..nlist_start + nlist_bytes)
                .ok_or(ExportError::IncompleteWorker { what: "Mach-O symbol table" })?;
            // Workers must split on whole nlist_64 rows, even for uneven partitions.
            let mut splits = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
            for row in (0..total_syms).step_by(512) {
                splits.push(row * 16);
            }
            let mut done = LinearGuard::new(CapVec::try_from_elem(None, splits.len()).map_err(|cause| ExportError::Allocation { what: "Mach-O worker results", cause })?, move |v| v.drop_with(alloc));
            splits.push(nlist_bytes);
            runner.try_map_splits_mut(nlist_region, splits.as_slice(), done.as_mut_slice(), |part, chunk| {
                for (i, slot) in chunk.chunks_exact_mut(16).enumerate() {
                    let Some(idx) = part.checked_mul(512).and_then(|n| n.checked_add(i)) else { return false };
                    if idx < n_local {
                        let Some(&s) = local_strx_slice.get(idx) else { return false };
                        let Some(&(_, _, _, val)) = local_syms_slice.get(idx) else { return false };
                        let [s0, s1, s2, s3] = s.to_le_bytes();
                        let [v0, v1, v2, v3, v4, v5, v6, v7] = val.to_le_bytes();
                        slot.copy_from_slice(&[
                            s0, s1, s2, s3,
                            N_SECT, 1, 0, 0,
                            v0, v1, v2, v3, v4, v5, v6, v7,
                        ]);
                    } else if idx < extdef_end {
                        let ext_idx = idx - n_local;
                        let Some(&s) = extdef_strx_slice.get(ext_idx) else { return false };
                        let Some(&sect) = extdef_nsect_slice.get(ext_idx) else { return false };
                        let Some(exp) = dylib_exports.get(ext_idx) else { return false };
                        let [s0, s1, s2, s3] = s.to_le_bytes();
                        let Some(value) = base.checked_add(exp.at) else { return false };
                        let [v0, v1, v2, v3, v4, v5, v6, v7] = value.to_le_bytes();
                        slot.copy_from_slice(&[
                            s0, s1, s2, s3,
                            N_SECT_EXT, sect, 0, 0,
                            v0, v1, v2, v3, v4, v5, v6, v7,
                        ]);
                    } else {
                        let undef_idx = idx - extdef_end;
                        let Some(&s) = import_strx_slice.get(undef_idx) else { return false };
                        let Some(&orig_idx) = kept_slice.get(undef_idx) else { return false };
                        let Ok(j) = usize::try_from(orig_idx) else { return false };
                        let Some(imp) = imports_slice.get(j) else { return false };
                        let desc = import_ordinal_desc | if imp.weak { N_WEAK_REF } else { 0 };
                        let [s0, s1, s2, s3] = s.to_le_bytes();
                        let [d0, d1] = desc.to_le_bytes();
                        slot.copy_from_slice(&[
                            s0, s1, s2, s3,
                            N_UNDEF_EXT, 0, d0, d1,
                            0, 0, 0, 0, 0, 0, 0, 0,
                        ]);
                    }
                }
                true
            }).map_err(|error| ExportError::Runner { what: "Mach-O symbol table", error })?;
            if done.iter().any(|&result| result != Some(true)) {
                return Err(ExportError::IncompleteWorker { what: "Mach-O symbol table" });
            }
        }
    }
    let indirect_at = u64_of(link.len(), "the indirect symbol table offset")?;
    let undef_base = n_local.saturating_add(n_extdef);
    for row in import_row_of.iter() {
        let entry = match *row {
            Some(r) => {
                let what = "the indirect symbol table index";
                let index = undef_base
                    .checked_add(usize_of(u64::from(r), what)?)
                    .ok_or(ExportError::TooLarge { what, len: u64::MAX })?;
                u32::try_from(index)
                    .map_err(|cause| ExportError::Integer { cause, what, len: usize_to_u64(index) })?
            }
            None => INDIRECT_SYMBOL_LOCAL,
        };
        bytes::u32(&mut link, entry);
    }
    let strtab_at = u64_of(link.len(), "the Mach-O string table offset")?;
    let strtab_start = link.len();
    resize_zero(&mut link, strtab_start + strtab_raw_len)?;
    let bad_table = ExportError::IncompleteWorker { what: "Mach-O string table" };
    link.get_mut(strtab_start..strtab_start + 2).ok_or(bad_table)?.copy_from_slice(b" \0");

    // Populate `strtab` in parallel chunks.
    let local_strtab_end = match extdef_strx.first().or_else(|| import_strx.first()) {
        Some(&v) => usize_of(u64::from(v), "Mach-O local string table end")?,
        None => strtab_raw_len,
    };
    if n_local > 0 {
        let num_chunks = 1 + (n_local - 1) / STRTAB_CHUNK_SYMS;
        let mut splits = LinearGuard::new(CapVec::try_with_capacity(num_chunks + 1).map_err(|cause| ExportError::Allocation { what: "Mach-O tables", cause })?, move |v| v.drop_with(alloc));
        splits.push(0);
        for c in 1..num_chunks {
            let sym_i = c * STRTAB_CHUNK_SYMS;
            let at = *local_strx.get(sym_i).ok_or(bad_table)?;
            let off = usize_of(u64::from(at), "Mach-O local string table offset")?
                .checked_sub(2)
                .ok_or(bad_table)?;
            splits.push(off);
        }
        splits.push(local_strtab_end.saturating_sub(2));
        let mut done = LinearGuard::new(CapVec::try_from_elem(None, num_chunks).map_err(|cause| ExportError::Allocation { what: "Mach-O worker results", cause })?, move |v| v.drop_with(alloc));
        let local_syms_slice = local_syms.as_slice();
        if let Some(region) = link.get_mut(strtab_start + 2..strtab_start + local_strtab_end) {
            runner.try_map_splits_mut(region, splits.as_slice(), done.as_mut_slice(), |part_idx, slice| {
                let lo = part_idx.checked_mul(STRTAB_CHUNK_SYMS)?;
                let hi = lo.saturating_add(STRTAB_CHUNK_SYMS).min(n_local);
                let mut pos = 0usize;
                for &(name, _slen, has_nul, _) in local_syms_slice.get(lo..hi)? {
                    *slice.get_mut(pos)? = b'_';
                    pos += 1;
                    if !has_nul {
                        let end = pos.checked_add(name.len())?;
                        slice.get_mut(pos..end)?.copy_from_slice(name.as_bytes());
                        pos = end;
                    } else {
                        for &b in name.as_bytes() {
                            if b != 0 {
                                *slice.get_mut(pos)? = b;
                                pos += 1;
                            }
                        }
                    }
                    *slice.get_mut(pos)? = 0;
                    pos += 1;
                }
                if pos == slice.len() { Some(()) } else { None }
            }).map_err(|error| ExportError::Runner { what: "Mach-O string table", error })?;
        }
        if done.iter().any(|&result| result != Some(Some(()))) {
            return Err(bad_table);
        }
    }
    let mut str_pos = strtab_start + local_strtab_end;
    let mut append = |part: &[u8]| -> Result<(), ExportError> {
        let end = str_pos.checked_add(part.len()).ok_or(bad_table)?;
        link.get_mut(str_pos..end).ok_or(bad_table)?.copy_from_slice(part);
        str_pos = end;
        Ok(())
    };
    for exp in dylib_exports {
        append(exp.name)?;
        append(&[0])?;
    }
    for &k in kept_imports.iter() {
        let Some(import) = laid.imports.get(usize_of(u64::from(k), "a program import index")?) else {
            return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(k) });
        };
        let (lead, nb) = macho_sym_parts(import.name);
        append(lead)?;
        append(nb)?;
        append(&[0])?;
    }
    if str_pos != link.len() {
        return Err(bad_table);
    }
    bytes::pad(&mut link, 8, ExportError::TooLarge { what: "__LINKEDIT alignment", len: u64::MAX },
        |cause| ExportError::Allocation { what: "__LINKEDIT padding", cause })?;
    let strtab_len = u64_of(link.len(), "the Mach-O string table size")? - strtab_at;
    bytes::pad(&mut link, sign::ALIGNMENT, ExportError::TooLarge { what: "__LINKEDIT alignment", len: u64::MAX },
        |cause| ExportError::Allocation { what: "__LINKEDIT padding", cause })?;
    let link_pre_sig = u64_of(link.len(), "__LINKEDIT")?;
    let code_limit = link_off.checked_add(link_pre_sig).ok_or(ExportError::TooLarge {
        what: "the Mach-O pre-signature size", len: u64::MAX,
    })?;
    if code_limit > u64::from(u32::MAX) {
        return Err(ExportError::TooLarge { what: "LC_CODE_SIGNATURE dataoff", len: code_limit });
    }
    let sig_len = sign::len(identifier, code_limit);
    if sig_len > u64::from(u32::MAX) {
        return Err(ExportError::TooLarge { what: "LC_CODE_SIGNATURE datasize", len: sig_len });
    }
    let link_len = link_pre_sig + sig_len;
    let link_seg = Seg {
        name: "__LINKEDIT",
        vm: vm_end,
        vm_size: up(link_len, PAGE)?,
        file: link_off,
        file_size: link_len,
        prot: VM_PROT_READ,
        flags: 0,
        fixups: false,
    };
    base.checked_add(vm_end).and_then(|n| n.checked_add(link_seg.vm_size))
        .ok_or(ExportError::TooLarge { what: "__LINKEDIT VM end", len: vm_end })?;
    segs.push(link_seg);

    // The header and load commands, built first as a list (commands.rs): `ncmds` and
    // `sizeofcmds` are the list's, and the room `plan_for` / `plan_for_dylib` kept before the
    // code (`text_at`) is checked against it in every build.
    let mut cmds = LinearGuard::new(Commands::new(), |cmds| cmds.free());
    for seg in segs.iter() {
        match seg.name {
            "__TEXT" => cmds.segment(segment(seg, base), text_sections),
            "__DATA_CONST" => cmds.segment(segment(seg, base), const_sections.iter().copied()),
            "__DATA" => cmds.segment(segment(seg, base), data_sections.iter().copied()),
            "__DWARF" => cmds.segment(segment(seg, base), [
                section("__debug_line", seg.name, base, seg.vm, debug_len, seg.file, 0, S_ATTR_DEBUG),
            ]),
            #[cfg(feature = "native")]
            NATIVE_TEXT | NATIVE_DATA => {
                let sects: &[Sect] = match native {
                    Some(m) if seg.name == NATIVE_TEXT => &m.code,
                    Some(m) => &m.data,
                    None => &[],
                };
                let sections = sects.iter().map(|s| {
                    let offset = if s.zero { 0 } else { s.at - seg.vm + seg.file };
                    section(s.name, seg.name, base, s.at, s.len, offset, s.align_log2, s.flags)
                });
                cmds.segment(segment(seg, base), sections);
            }
            _ => cmds.segment(segment(seg, base), []),
        }
    }
    let n_local_u64 = u64_of(n_local, "the Mach-O local symbol count")?;
    let n_extdef_u64 = u64_of(n_extdef, "the Mach-O exported symbol count")?;
    let n_undef_u64 = u64_of(n_undef, "the Mach-O undefined import symbol count")?;
    let n_indirect_u64 = u64_of(n, "the Mach-O indirect symbol count")?;
    let t = Tail {
        fixups: (link_off + fixups_at, u64_of(fixups_blob.len(), "fixups length")?),
        trie: (link_off + trie_at, trie_len),
        symtab_at: link_off + symtab_at,
        n_local: n_local_u64,
        n_extdef: n_extdef_u64,
        n_undef: n_undef_u64,
        n_indirect: n_indirect_u64,
        strtab: (link_off + strtab_at, strtab_len),
        indirect_at: link_off + indirect_at,
        entry: laid.entry,
        starts: (link_off + starts_at, starts_len),
        signature: (code_limit, sig_len),
    };
    let libraries = active_libraries.iter().copied();
    #[cfg(feature = "native")]
    let native_flags = native.map_or(0, |m| m.header_flags());
    #[cfg(not(feature = "native"))]
    let native_flags = 0;
    let (header, what_header) = match kind {
        OutputKind::Executable => {
            tail(&t, None, libraries, |command| cmds.push(command));
            (Header { filetype: MH_EXECUTE, flags: MH_FLAGS | native_flags }, "the executable")
        }
        OutputKind::Dylib { install_name, .. } => {
            tail(&t, Some(install_name), libraries, |command| cmds.push(command));
            (Header { filetype: MH_DYLIB, flags: MH_DYLIB_FLAGS | native_flags }, "the dylib")
        }
    };
    let final_file_len = usize_of(code_limit.checked_add(sig_len).ok_or(ExportError::TooLarge {
        what: "the Mach-O output size", len: u64::MAX,
    })?, "the Mach-O output size")?;
    let code_limit_usize = usize_of(code_limit, "the Mach-O pre-signature size")?;

    let mut header_bytes = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let written = cmds.write(&mut header_bytes, header, laid.text_at);
    LinearGuard::dismiss(cmds).free();
    let uuid_at = match written {
        Ok(written) => written.uuid_at,
        Err(CommandsError::Room { need, room }) => return Err(ExportError::HeaderRoom { what: what_header, need, room }),
        Err(CommandsError::Field { what, value }) => return Err(ExportError::TooLarge { what, len: value }),
        Err(CommandsError::Integer { what, value, cause }) => return Err(ExportError::Integer { what, len: value, cause }),
    };

    // The sink owns the complete file, including the space for the code signature.
    Ok(sink.emit(final_file_len, |out| {
        out.copy(0, &header_bytes, runner)?;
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
        out.copy(eh.eh_frame_at, &eh.eh_frame, runner)?;
        out.copy(eh.except_tab_at, &eh.except_tab, runner)?;
        out.copy(laid.const_at, &laid.konst, runner)?;
        out.copy(laid.data_at, &laid.data, runner)?;
        out.copy(eh.unwind_info_at, &eh.unwind_info, runner)?;
        out.copy(ver_at, producer.as_bytes(), runner)?;
        #[cfg(feature = "native")]
        if let Some(m) = native {
            out.copy(native_file, m.bytes, runner)?;
        }
        if debug_len != 0 {
            out.copy(debug_file, debug_line_bytes, runner)?;
        }
        out.copy(link_off, &link, runner)?;

        #[cfg(feature = "native")]
        let file_of = |at: u64| native.map_or(Ok(at), |m| m.file_of(at, native_file).map_err(ExportError::Native));
        #[cfg(not(feature = "native"))]
        let file_of = |at: u64| Ok::<u64, ExportError>(at);
        let late = plant.has(Plant::SignBeforeLastFixup) && !slots.is_empty();
        let written = if late { slots.len() - 1 } else { slots.len() };
        for &(at, value) in slots.iter().take(written) {
            out.copy(file_of(at)?, &value.to_le_bytes(), runner)?;
        }
        times.write_ns = runner.now_ns().saturating_sub(t_write).saturating_sub(direct_reloc_ns);

        let t_uuid = runner.now_ns();
        let digest = out.digest(UUID_DOMAIN, seed, code_limit_usize, runner)?;
        let uuid: [u8; 16] = digest.get(..16).and_then(|bytes| bytes.try_into().ok())
            .ok_or(ExportError::IncompleteWorker { what: "Mach-O UUID digest" })?;
        out.copy(usize_to_u64(uuid_at), &uuid, runner)?;
        times.uuid_ns = runner.now_ns().saturating_sub(t_uuid);

        let t_sign = runner.now_ns();
        out.sign(code_limit_usize, identifier, text_size, !is_dylib, runner)?;
        if late {
            if let Some(&(at, value)) = slots.last() {
                out.copy(file_of(at)?, &value.to_le_bytes(), runner)?;
            }
        }
        times.sign_ns = runner.now_ns().saturating_sub(t_sign);
        times.aot_full_relink_count = 1;
        Ok::<_, EmitError<S::Error>>(uuid)
    }))
}

/// The segments in load-command order with `__LINKEDIT` last, as the chained fixups count them.
fn segs_with_linkedit(segs: &[Seg], end: u64) -> CapVec<Seg> using alloc: Alloc<'_> {
    let mut all = CapVec::with_capacity(segs.len() + 1);
    all.extend_from_slice(segs);
    all.push(Seg { name: "__LINKEDIT", vm: end, vm_size: 0, file: 0, file_size: 0, prot: VM_PROT_READ, flags: 0, fixups: false });
    all
}

const MACHO_AUX_DIGEST_DOMAIN: &str = "blaze-export macho aux digest 1";

/// Computes the deterministic BLAKE3 digest of writer-owned non-text Mach-O metadata
/// (`EhSections`, deduplicated `symbol_names`, and code-signature `identifier`) for
/// [`SlotTable::from_laid`] and [`DeltaPlan::plan_from_laid`].
pub fn macho_aux_digest(
    eh: &EhSections,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    alloc: Alloc<'_>,
) -> [u8; 32] {
    let mut h = Hasher::new(MACHO_AUX_DIGEST_DOMAIN);
    h.update(&eh.eh_frame_at.to_le_bytes());
    h.update(&u64::try_from(eh.eh_frame.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(eh.eh_frame.as_slice());
    h.update(&eh.except_tab_at.to_le_bytes());
    h.update(&u64::try_from(eh.except_tab.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(eh.except_tab.as_slice());
    h.update(&eh.unwind_info_at.to_le_bytes());
    h.update(&u64::try_from(eh.unwind_info.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(eh.unwind_info.as_slice());
    h.update(&u64::try_from(identifier.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(identifier.as_bytes());

    with alloc = alloc {
        let mut canon = CapVec::new();
        for &(sym, name) in symbol_names {
            let (slen, _) = sanitized_info(name);
            if slen > 0 {
                canon.push((sym, name));
            }
        }
        canon.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
        dedup_by(&mut canon, |later, kept| later.0 == kept.0);
        h.update(&u64::try_from(canon.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(sym, name) in canon.iter() {
            h.update(&sym.0);
            h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
            h.update(name.as_bytes());
        }
        canon.free();
    }
    h.finish().0
}

#[inline]
fn mark_dirty_pages(start: usize, len: usize, page_bytes: usize, dirty_pages: &mut CapVec<usize>) using alloc: Alloc<'_> {
    if len == 0 || page_bytes == 0 {
        return;
    }
    let first = start / page_bytes;
    let last = start.saturating_add(len.saturating_sub(1)) / page_bytes;
    for p in first..=last {
        dirty_pages.push(p);
    }
}

pub(crate) struct ParsedMachoPatchLayout {
    text_sect_off: usize,
    text_sect_size: usize,
    pub(crate) uuid_off: Option<usize>,
    pub(crate) code_limit: usize,
    pub(crate) page_bytes: usize,
    pub(crate) n_code_slots: usize,
    pub(crate) hash_table_off: usize,
}

pub(crate) fn inspect_macho_for_patch(
    image: &[u8],
    text_at: u64,
    text_len: u64,
) -> Result<ParsedMachoPatchLayout, PatchSkipReason> {
    if image.is_empty() {
        return Err(PatchSkipReason::MissingExistingImage);
    }
    let magic = rd_u32(image, 0).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
    let cputype = rd_u32(image, 4).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
    let filetype = rd_u32(image, 12).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
    let ncmds = rd_u32(image, 16).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
    let sizeofcmds_u32 = rd_u32(image, 20).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
    if magic != MH_MAGIC_64 || cputype != CPU_TYPE_ARM64 || rd_u32(image, 8) != Some(0) || filetype != MH_EXECUTE {
        return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
    }
    let sizeofcmds = usize::try_from(sizeofcmds_u32)
        .map_err(|cause| PatchSkipReason::Integer { what: "load command bytes", cause })?;
    let cmds_end = 32usize
        .checked_add(sizeofcmds)
        .ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
    if cmds_end > image.len() {
        return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
    }

    let mut text_seg_filesize: Option<u64> = None;
    let mut text_sect: Option<(u64, u64)> = None;
    let mut uuid_off: Option<usize> = None;
    let mut sig_cmd: Option<(usize, usize)> = None;
    let mut linkedit_start = None;
    let mut ends = commands::SegmentEnds::default();
    let mut tables_start = u64::MAX;
    let mut tables_end = 0u64;

    let mut at = 32usize;
    for _ in 0..ncmds {
        let cmd = rd_u32(image, at).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
        let cmdsize_u32 = rd_u32(image, at.saturating_add(4))
            .ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
        let cmdsize = usize::try_from(cmdsize_u32)
            .map_err(|cause| PatchSkipReason::Integer { what: "load command size", cause })?;
        let next = at
            .checked_add(cmdsize)
            .ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
        if cmdsize < 8 || cmdsize % 8 != 0 || next > cmds_end {
            return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
        }

        let command = image.get(at..next).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
        let span = commands::table_span(command).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
        tables_start = tables_start.min(span.start);
        tables_end = tables_end.max(span.end);
        match cmd {
            LC_SEGMENT_64 => {
                if linkedit_start.is_some() {
                    return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
                }
                let sections = ends.accept(command, usize_to_u64(cmds_end))
                    .map_err(PatchSkipReason::Segment)?;
                let name = command.get(8..24).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                let fileoff = rd_u64(command, 40).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                let filesize = rd_u64(command, 48).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                if eq_name16(name, b"__LINKEDIT") {
                    linkedit_start = Some(fileoff);
                    if !sections.is_empty()
                        || fileoff.checked_add(filesize) != Some(usize_to_u64(image.len()))
                    {
                        return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
                    }
                } else if eq_name16(name, b"__TEXT") {
                    if fileoff != 0 || text_seg_filesize.replace(filesize).is_some()
                        || rd_u64(command, 24) != Some(BASE)
                        || rd_u64(command, 32) != Some(filesize)
                        || rd_u32(command, 60) != Some(VM_PROT_READ | VM_PROT_EXECUTE)
                    {
                        return Err(PatchSkipReason::TextOffsetMismatch);
                    }
                    for section in sections.chunks_exact(80) {
                        if eq_name16(section.get(..16).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?, b"__text") {
                            let size = rd_u64(section, 40).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                            let offset = u64::from(rd_u32(section, 48).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?);
                            if text_sect.replace((offset, size)).is_some()
                                || rd_u32(section, 64).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)? != S_CODE
                                || offset % 4 != 0
                                || !eq_name16(section.get(16..32).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?, b"__TEXT")
                                || rd_u64(section, 32) != Some(BASE + offset)
                            {
                                return Err(PatchSkipReason::TextOffsetMismatch);
                            }
                        }
                    }
                }
            }
            // Only accept the inline path layout produced by Commands::write.
            // LC_RPATH and LC_LOAD_WEAK_DYLIB have the same respective layouts.
            LC_LOAD_DYLINKER | 0x8000_001c | LC_LOAD_DYLIB | LC_ID_DYLIB | 0x8000_0018 => {
                let expected = if matches!(cmd, LC_LOAD_DYLINKER | 0x8000_001c) {
                    commands::DYLINKER_NAME_AT
                } else {
                    commands::DYLIB_NAME_AT
                };
                let offset = rd_u32(command, 8).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                if u64::from(offset) != expected {
                    return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
                }
                let start = usize::try_from(offset)
                    .map_err(|cause| PatchSkipReason::Integer { what: "load command path offset", cause })?;
                let path = command.get(start..).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                let nul = path.iter().position(|&b| b == 0).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                if nul == 0 || path.get(nul..).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?.iter().any(|&b| b != 0) {
                    return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
                }
            }
            LC_DYSYMTAB => {
                // This writer emits only the indirect symbol table.
                let unused = command.get(32..56).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                let tail = command.get(64..).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?;
                if cmdsize != 80 || unused.iter().chain(tail.iter()).any(|&b| b != 0) {
                    return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
                }
            }
            LC_UUID => {
                if cmdsize != 24 || uuid_off.replace(at + 8).is_some() {
                    return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
                }
            }
            LC_CODE_SIGNATURE => {
                if cmdsize != 16 || sig_cmd.is_some() {
                    return Err(PatchSkipReason::SignatureMissing);
                }
                let dataoff = usize::try_from(rd_u32(command, 8).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?).map_err(|cause| PatchSkipReason::Integer { what: "signature offset", cause })?;
                let datasize = usize::try_from(rd_u32(command, 12).ok_or(PatchSkipReason::HeaderOrLoadCommandMismatch)?).map_err(|cause| PatchSkipReason::Integer { what: "signature size", cause })?;
                sig_cmd = Some((dataoff, datasize));
            }
            _ => {}
        }
        at = next;
    }

    if at != cmds_end {
        return Err(PatchSkipReason::HeaderOrLoadCommandMismatch);
    }
    let text_seg_len = text_seg_filesize.ok_or(PatchSkipReason::TextOffsetMismatch)?;
    let (sect_off_u64, sect_size_u64) = text_sect.ok_or(PatchSkipReason::TextOffsetMismatch)?;
    if sect_off_u64 != text_at || sect_size_u64 != text_len {
        return Err(PatchSkipReason::TextOffsetMismatch);
    }
    let text_sect_off = usize::try_from(sect_off_u64).map_err(|cause| PatchSkipReason::Integer { what: "text offset", cause })?;
    let text_sect_size = usize::try_from(sect_size_u64).map_err(|cause| PatchSkipReason::Integer { what: "text size", cause })?;
    let text_sect_end = text_sect_off
        .checked_add(text_sect_size)
        .ok_or(PatchSkipReason::TextOffsetMismatch)?;
    if text_sect_off < cmds_end || usize_to_u64(text_sect_end) > text_seg_len {
        return Err(PatchSkipReason::TextOffsetMismatch);
    }

    // Validate `LC_CODE_SIGNATURE` (`CS_SuperBlob` + `CS_CodeDirectory` SHA-256 slot table).
    let (sig_off, sig_size) = sig_cmd.ok_or(PatchSkipReason::SignatureMissing)?;
    let sig_end = sig_off.checked_add(sig_size).ok_or(PatchSkipReason::SignatureMissing)?;
    if sig_off % sign::ALIGNMENT != 0 || sig_end != image.len()
        || tables_end > usize_to_u64(sig_off)
        || linkedit_start.map_or(true, |start| start < text_seg_len || start > usize_to_u64(sig_off) || start > tables_start)
    {
        return Err(PatchSkipReason::SignatureMissing);
    }
    let sig_blob = image.get(sig_off..sig_end).ok_or(PatchSkipReason::SignatureMissing)?;
    let hashes = sign::hash_offset(sig_blob, sig_off, text_seg_len, true)
        .ok_or(PatchSkipReason::SignatureMissing)?;

    Ok(ParsedMachoPatchLayout {
        text_sect_off,
        text_sect_size,
        uuid_off,
        code_limit: sig_off,
        page_bytes: sign::PAGE,
        n_code_slots: sig_off / sign::PAGE + usize::from(sig_off % sign::PAGE != 0),
        hash_table_off: sig_off.checked_add(hashes).ok_or(PatchSkipReason::SignatureMissing)?,
    })
}

/// Attempts an in-place Mach-O delta patch-link over `existing_image` using `plan`:
///
/// 1. Validates the Mach-O header, `__TEXT,__text` file offset/size, and `LC_CODE_SIGNATURE`
///    `CS_CodeDirectory` (`CSMAGIC_CODEDIRECTORY`, `pageSize`, `nCodeSlots`, `hashOffset`,
///    `hashType == SHA-256`, `execSegLimit`).
/// 2. Pre-validates every patch slot in `plan` before mutating any byte (all-or-nothing, Rule 3).
/// 3. Overwrites ONLY the changed function bytes inside `__TEXT,__text`.
/// 4. When `uuid_seed` is `Some(seed)` and at least one function changed, recomputes `LC_UUID`
///    identically to [`write_native_par`] and marks the UUID page(s) dirty.
/// 5. Recomputes ONLY the deduplicated sorted set of touched `1 << pageSize` (4 KiB) SHA-256
///    page hashes directly into the `CodeDirectory` slot table.
///
/// Never silently falls back (Rule 3): returns [`PatchOutcome::NeedFullLink`] with a typed
/// [`PatchSkipReason`] whenever an in-place patch cannot safely apply.
pub fn try_patch_macho_in_place(
    existing_image: &mut [u8],
    plan: &DeltaPlan<'_>,
    uuid_seed: Option<&[u8; 32]>,
    alloc: Alloc<'_>,
) -> Result<PatchOutcome, ExportError> {
    try_patch_macho_observed(existing_image, plan, uuid_seed, &mut |_| {}, alloc)
}

/// Events name completed phases and the exact byte ranges written by the patcher.
pub(crate) enum PatchEvent {
    Validated,
    Written { offset: usize, len: usize },
    SlotsPatched,
    UuidUpdated,
    Signed,
}

pub(crate) fn try_patch_macho_observed(
    existing_image: &mut [u8],
    plan: &DeltaPlan<'_>,
    uuid_seed: Option<&[u8; 32]>,
    observe: &mut impl FnMut(PatchEvent),
    alloc: Alloc<'_>,
) -> Result<PatchOutcome, ExportError> {
    with alloc = alloc {
        patch_macho_in_place(existing_image, plan, uuid_seed, observe)
    }
}

fn patch_macho_in_place(
    existing_image: &mut [u8],
    plan: &DeltaPlan<'_>,
    uuid_seed: Option<&[u8; 32]>,
    observe: &mut impl FnMut(PatchEvent),
) -> Result<PatchOutcome, ExportError> using alloc: Alloc<'_> {
    let parsed = match inspect_macho_for_patch(existing_image, plan.text_at, plan.text_len) {
        Ok(p) => p,
        Err(reason) => return Ok(PatchOutcome::NeedFullLink { reason }),
    };

    let text_end = parsed
        .text_sect_off
        .saturating_add(parsed.text_sect_size);
    if uuid_seed.is_some() && !plan.is_empty() && parsed.uuid_off.is_none() {
        return Ok(PatchOutcome::NeedFullLink {
            reason: PatchSkipReason::HeaderOrLoadCommandMismatch,
        });
    }

    // Pre-validate EVERY patch slot before mutating `existing_image` (atomic all-or-nothing).
    for idx in 0..plan.patches_len() {
        let Some((slot, bytes)) = plan.patch(idx) else {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::RelocLayoutChanged,
            });
        };
        let (Ok(off), Ok(cap)) = (usize::try_from(slot.file_offset), usize::try_from(slot.slot_cap)) else {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::TextOffsetMismatch,
            });
        };
        let Some(end) = off.checked_add(bytes.len()) else {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::TextOffsetMismatch,
            });
        };
        let Some(cap_end) = off.checked_add(cap) else {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::TextOffsetMismatch,
            });
        };
        if bytes.len() > cap || off < parsed.text_sect_off || end > text_end || cap_end > text_end {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::TextOffsetMismatch,
            });
        }
    }

    observe(PatchEvent::Validated);
    if plan.is_empty() {
        return Ok(PatchOutcome::Patched { patched_fns: 0, rehashed_pages: 0 });
    }

    let mut dirty_pages = LinearGuard::new(
        CapVec::try_with_capacity(plan.patches_len().saturating_mul(2).min(parsed.n_code_slots))
            .map_err(|cause| ExportError::Allocation { what: "Mach-O dirty pages", cause })?,
        move |v| v.drop_with(alloc),
    );

    // Overwrite ONLY the changed function slots inside `__TEXT,__text`.
    for idx in 0..plan.patches_len() {
        let Some((slot, bytes)) = plan.patch(idx) else {
            continue;
        };
        let Ok(off) = usize::try_from(slot.file_offset) else {
            continue;
        };
        let Some(end) = off.checked_add(bytes.len()) else {
            continue;
        };
        if let Some(dst) = existing_image.get_mut(off..end) {
            dst.copy_from_slice(bytes);
            observe(PatchEvent::Written { offset: off, len: bytes.len() });
            mark_dirty_pages(off, bytes.len(), parsed.page_bytes, &mut dirty_pages);
        }
    }

    observe(PatchEvent::SlotsPatched);
    // Optionally refresh `LC_UUID` identically to `write_native_par` and mark its page(s) dirty.
    if let (Some(seed), Some(uoff)) = (uuid_seed, parsed.uuid_off) {
        let Some(uend) = uoff.checked_add(16) else {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::HeaderOrLoadCommandMismatch,
            });
        };
        if let Some(uuid_slot) = existing_image.get_mut(uoff..uend) {
            uuid_slot.fill(0);
        }
        if let Some(payload) = existing_image.get(..parsed.code_limit) {
            let mut hasher = Hasher::new(UUID_DOMAIN);
            hasher.update(seed);
            hasher.update(payload);
            let digest = hasher.finish().0;
            if let Some(uuid_slot) = existing_image.get_mut(uoff..uend) {
                if let Some(first16) = digest.get(..16) {
                    uuid_slot.copy_from_slice(first16);
                    observe(PatchEvent::Written { offset: uoff, len: 16 });
                    mark_dirty_pages(uoff, 16, parsed.page_bytes, &mut dirty_pages);
                }
            }
        }
    }

    observe(PatchEvent::UuidUpdated);
    // Deduplicate & sort touched 4 KiB page indices, then re-hash ONLY those `k` pages into the
    // `CS_CodeDirectory` SHA-256 slot table!
    dirty_pages.sort_unstable();
    dedup_by(&mut dirty_pages, |a, b| a == b);

    for &page in dirty_pages.iter() {
        if page >= parsed.n_code_slots {
            return Ok(PatchOutcome::NeedFullLink {
                reason: PatchSkipReason::SignatureMissing,
            });
        }
        let Some(written) = sign::refresh_page(existing_image, parsed.code_limit, parsed.hash_table_off, page, parsed.page_bytes) else {
            return Ok(PatchOutcome::NeedFullLink { reason: PatchSkipReason::SignatureMissing });
        };
        observe(PatchEvent::Written { offset: written.start, len: written.len() });
    }
    observe(PatchEvent::Signed);

    Ok(PatchOutcome::Patched {
        patched_fns: plan.patches_len(),
        rehashed_pages: dirty_pages.len(),
    })
}

#[cfg(test)]
mod par_tests {
    use core::fmt::Write as _;

    use super::{
        Alloc, CapVec, Chain, ChainError, ChainSeg, DYLD_CHAINED_PTR_START_NONE, DeltaPlan,
        DropWith, ImportRows, LC_FUNCTION_STARTS, LC_LOAD_DYLIB, Laid, LinearGuard, PAGE,
        PatchOutcome, PatchSkipReason, SequentialExportRunner, SlotTable, Symbol, Target36,
        bytes, chained_fixups, inspect_macho_for_patch, macho_aux_digest, plan, sign,
        try_patch_macho_in_place, write_native,
    };
    use blaze_code::record::{Space, Target};
    use blaze_code::unwind::{Action, Frame, Row as UnwindRow};
    use blaze_tier::record::{
        Declare, DeclaredKind, Declares, Emitted, Reloc, RelocKind, declare, encoded,
        read as read_v2, seal,
    };
    use super::super::input::{
        Data, DataPlace, DataWord, Entry, Panic, Platform, RecordFunction, RecordsProgramIn, Tier,
    };
    use super::super::tests::ThreadExportRunner;
    use blaze_own::FixedString;
    use super::super::{check, export::export_records_par_vec, input::ElfLinkMode};

    struct MachoTestDeclares;
    impl Declares for MachoTestDeclares {
        fn declared(&self, t: Target) -> Option<Declare<'_>> {
            match t.space {
                Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"fn" }),
                Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 1, name: b"" }),
                Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 1, name: b"vt" }),
                Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 1, name: b"" }),
                Space::Outside | Space::WeakOutside => None,
            }
        }
    }

    fn encode_test_record(record: Emitted<'_>) -> CapVec<u8> using alloc: Alloc<'_> {
        encoded(&seal(record).unwrap(), alloc).into_vec()
    }

    fn test_name(args: core::fmt::Arguments<'_>) -> FixedString<64> {
        let mut name = FixedString::new();
        name.write_fmt(args).unwrap();
        name
    }

    #[test]
    fn chained_starts_can_omit_a_large_bss_tail_but_not_a_used_page() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let large = (u64::from(u16::MAX) + 1) * PAGE;
            let segs = [
                ChainSeg { vm: PAGE, vm_size: large, fixups: true },
                ChainSeg { vm: PAGE + large, vm_size: large, fixups: true },
            ];
            let slot = |at: &u64| (*at, Chain::Rebase { target: Target36::ZERO, high8: 0 });
            let offsets = [PAGE + 8, PAGE + 20, 3 * PAGE];
            let (blob, words) = chained_fixups(&offsets, slot, &segs, ImportRows::Plain, &[]).unwrap();
            let starts = usize::try_from(bytes::get32(&blob, 4)).unwrap();
            let info = starts + usize::try_from(bytes::get32(&blob, starts + 4)).unwrap();
            assert_eq!(bytes::get32(&blob, starts + 8), 0);
            assert_eq!(bytes::get16(&blob, info + 20), 3);
            assert_eq!(bytes::get16(&blob, info + 22), 8);
            assert_eq!(bytes::get16(&blob, info + 24), DYLD_CHAINED_PTR_START_NONE);
            assert_eq!(bytes::get16(&blob, info + 26), 0);
            assert_eq!(words[0].1 >> 51, 3);
            assert_eq!(words[1].1 >> 51, 0);
            words.free();
            blob.free();
            match chained_fixups(&[large], slot, &segs, ImportRows::Plain, &[]) {
                Err(ChainError::Format(error)) => assert_eq!(error.what, "a segment's 16-bit page count"),
                Err(error) => panic!("unexpected chained fixup failure: {error:?}"),
                Ok((blob, words)) => {
                    words.free();
                    blob.free();
                    panic!("page index 65535 needs 65536 starts");
                }
            }
        }
    }

    #[test]
    fn macho_write_native_par_is_byte_identical_across_worker_counts_with_fixups_eh_and_symtab() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            assert_macho_parallel_determinism();
        }
    }

    fn assert_macho_parallel_determinism() using alloc: Alloc<'_> {
        let main_sym = Symbol::of_name("main");
        let pers_sym = Symbol::of_name("personality");
        let ro_sym = Symbol::of_name("ro_table");
        let rw_sym = Symbol::of_name("rw_table");

        let mut records = CapVec::new();
        let mut owned_names = CapVec::new();

        // Personality (no frame)
        {
            let mut r = Emitted::new_in(alloc);
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            records.push((pers_sym, encode_test_record(r)));
            owned_names.push((pers_sym, test_name(format_args!("rust_eh_personality"))));
        }

        // 700 functions (> STRTAB_CHUNK_SYMS = 512) with C imports, landing pads, NUL-containing
        // and duplicate symbol names to exercise every parallel path in `eh_out` and `macho`.
        let num_fns = 700usize;
        for idx in 0..num_fns {
            let sym = if idx == 0 {
                main_sym
            } else {
                Symbol::of_name(test_name(format_args!("m_fn_{idx}")).as_str())
            };
            let mut r = Emitted::new_in(alloc);
            r.code.extend_from_slice(&0xA9BF_7BFDu32.to_le_bytes());
            r.code.extend_from_slice(&0x9100_03FDu32.to_le_bytes());
            let ext = r.outside(if idx % 2 == 0 { "puts" } else { "exit" });
            r.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
            r.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
            r.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes());
            r.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: ext, addend: 0 });
            r.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: ext, addend: 0 });
            let imm = u32::try_from(idx & 0xFFFF).unwrap();
            r.code.extend_from_slice(&(0x5280_0000u32 | (imm << 5)).to_le_bytes());
            for _ in 0..6 {
                r.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
            }
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            if idx % 3 == 0 {
                r.unwind_frame = Some(Frame { x_pairs: 0b00101, d_pairs: 0b0001 });
                r.unwind.push(UnwindRow { start: 24, len: 12, landing: 52, action: Action::Cleanup });
            } else {
                r.unwind_frame = Some(Frame::PLAIN);
            }
            declare(&mut r, &MachoTestDeclares).unwrap();
            records.push((sym, encode_test_record(r)));
            let owned = if idx % 17 == 0 {
                test_name(format_args!("crate::mod\0_fn_{idx}"))
            } else {
                test_name(format_args!("crate::mod_fn_{idx}"))
            };
            owned_names.push((sym, owned));
            if idx == 5 {
                // Duplicate symbol with lexicographically smaller name to verify deterministic dedup.
                owned_names.push((sym, test_name(format_args!("aaa_canonical_name"))));
            }
        }

        // Data items in BOTH `__DATA_CONST` (ReadOnly) and `__DATA` (Writable) with pointer fixups
        // across multiple 16 KiB pages so per-segment chained fixups run across multiple segments.
        let ro_bytes = CapVec::from_elem(0u8, 32 * 1024);
        let rw_bytes = CapVec::from_elem(0u8, 32 * 1024);
        let ro_words: [DataWord; 4] = core::array::from_fn(|p| DataWord {
            at: u32::try_from(p * 8192).unwrap(),
            target: Some(Target { space: Space::Func, symbol: main_sym }),
            addend: 0,
        });
        let rw_words: [DataWord; 4] = core::array::from_fn(|p| DataWord {
            at: u32::try_from(p * 8192).unwrap(),
            target: Some(Target { space: Space::Static, symbol: ro_sym }),
            addend: 0,
        });
        let data_items = [
            Data {
                target: Target { space: Space::Static, symbol: ro_sym },
                bytes: ro_bytes.as_slice(),
                align: 8,
                words: &ro_words,
                outside: &[],
                place: DataPlace::ReadOnly,
            },
            Data {
                target: Target { space: Space::Static, symbol: rw_sym },
                bytes: rw_bytes.as_slice(),
                align: 8,
                words: &rw_words,
                outside: &[],
                place: DataPlace::Writable,
            },
        ];

        let mut funcs = CapVec::with_capacity(records.len());
        for (s, b) in records.iter() {
            funcs.push(RecordFunction { symbol: *s, record: read_v2(b.as_slice()).unwrap(), tier: Tier::Fast });
        }
        let mut sym_names = CapVec::with_capacity(owned_names.len());
        for (s, n) in owned_names.iter() {
            sym_names.push((*s, n.as_str()));
        }

        let prog = RecordsProgramIn {
            name: "macho_par_det",
            functions: &funcs,
            data: &data_items,
            entry: Entry::CMain { main: main_sym },
            panic: Panic::Unwind,
            personality: Some(pers_sym),
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &sym_names,
            producer: None,
        };

        let mut seq_out = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let (seq_exp, _, _) = export_records_par_vec(
            &prog, &[], None, Platform::MacosArm64, ElfLinkMode::DynamicGlibc, &mut seq_out, None, &SequentialExportRunner,
        ).expect("sequential Mach-O export");
        check::macho(&seq_out).expect("sequential Mach-O validates");

        for workers in [2usize, 4, 8] {
            let mut par_out = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
            let runner = ThreadExportRunner::new_forced(workers);
            let (par_exp, _, _) = export_records_par_vec(
                &prog, &[], None, Platform::MacosArm64, ElfLinkMode::DynamicGlibc, &mut par_out, None, &runner,
            ).expect("parallel Mach-O export");
            assert_eq!(par_exp, seq_exp, "Mach-O Exported metadata mismatch at {workers} workers");
            assert_eq!(
                par_out.as_slice(),
                seq_out.as_slice(),
                "Mach-O bytes differ between sequential and {workers}-worker parallel write_native_par + eh_sections_with_par (Rule 25)"
            );
            check::macho(&par_out).expect("parallel Mach-O validates");
        }
        funcs.free();
        sym_names.free();
        owned_names.free();
        records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
        ro_bytes.free();
        rw_bytes.free();
    }

    #[test]
    fn macho_delta_patch_link_matches_full_rebuild_bit_for_bit_and_rejects_every_skip_reason() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            assert_macho_delta_matches_rebuild();
        }
    }

    fn assert_macho_delta_matches_rebuild() using alloc: Alloc<'_> {
        use super::super::eh_out::{eh_room, eh_sections};
        use super::super::layout::{Member, lay_out};

        fn make_fn_record(imm: u16, extra_nops: usize, call_target: Option<Symbol>) -> CapVec<u8> using alloc: Alloc<'_> {
            let mut r = Emitted::new_in(alloc);
            r.code.extend_from_slice(&0xA9BF_7BFDu32.to_le_bytes()); // stp fp, lr, [sp, #-16]!
            r.code.extend_from_slice(&0x9100_03FDu32.to_le_bytes()); // mov fp, sp
            r.code.extend_from_slice(&(0x5280_0000u32 | (u32::from(imm) << 5)).to_le_bytes()); // mov w0, #imm
            if let Some(target_sym) = call_target {
                let at = u32::try_from(r.code.len()).unwrap();
                r.code.extend_from_slice(&0x9000_0010u32.to_le_bytes()); // adrp x16
                r.code.extend_from_slice(&0xF940_0210u32.to_le_bytes()); // ldr x16
                r.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes()); // blr x16
                let t = u32::try_from(r.targets.len()).unwrap();
                r.targets.push(Target { space: Space::Func, symbol: target_sym });
                r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
                r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
            }
            for _ in 0..extra_nops {
                r.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes()); // nop
            }
            r.code.extend_from_slice(&0xA8C1_7BFDu32.to_le_bytes()); // ldp fp, lr, [sp], #16
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
            r.unwind_frame = Some(Frame::PLAIN);
            declare(&mut r, &MachoTestDeclares).unwrap();
            encode_test_record(r)
        }

        fn build_full<'a, 'r>(
            syms: &[Symbol],
            recs: &'r [CapVec<u8>],
            data_items: &'r [Data<'r>],
            main_sym: Symbol,
            names: &[(Symbol, &str)],
            seed: &[u8; 32],
        ) -> (Laid<'a, 'r>, [u8; 32], CapVec<u8>) using alloc: Alloc<'a> {
            let mut members = CapVec::with_capacity(recs.len());
            for (s, b) in syms.iter().zip(recs.iter()) {
                members.push(Member {
                    symbol: *s,
                    record: read_v2(b.as_slice()).unwrap(),
                    tier: Some(Tier::Fast),
                });
            }
            let tail = eh_room(&members, None, Platform::MacosArm64).unwrap();
            let laid = lay_out(&members, data_items, main_sym, None, plan(), tail, alloc).unwrap();
            let eh = eh_sections(&laid, &members, None, Platform::MacosArm64).unwrap();
            let aux = macho_aux_digest(&eh, names, "delta_test", alloc);
            let mut img = CapVec::new();
            write_native(&laid, &eh, None, names, "delta_test", seed, &mut img).unwrap();
            eh.free();
            members.free();
            (laid, aux, img)
        }

        let main_sym = Symbol::of_name("delta_main");
        let callee_sym = Symbol::of_name("delta_callee_target");
        let ro_sym = Symbol::of_name("delta_ro");

        // 200 distinct functions (~200+ KiB binary -> > 50 4 KiB CodeDirectory pages).
        let num_fns = 200usize;
        let target_idx = 100usize;
        let mut syms = CapVec::with_capacity(num_fns);
        let mut base_recs = CapVec::with_capacity(num_fns);
        let mut owned_names = CapVec::with_capacity(num_fns);

        for idx in 0..num_fns {
            let sym = if idx == 0 {
                main_sym
            } else if idx == 1 {
                callee_sym
            } else {
                Symbol::of_name(test_name(format_args!("delta_fn_{idx}")).as_str())
            };
            syms.push(sym);
            // Each function ~160 bytes (32 NOPs + prologue/call/epilogue) so image spans 50+ 4 KiB pages.
            let call = if idx == 0 || idx == target_idx { Some(callee_sym) } else { None };
            base_recs.push(make_fn_record(u16::try_from(idx + 1).unwrap(), 32, call));
            owned_names.push((sym, test_name(format_args!("pkg::delta_fn_{idx}"))));
        }

        let ro_bytes = [0u8; 64];
        let ro_words = [DataWord {
            at: 0,
            target: Some(Target { space: Space::Func, symbol: main_sym }),
            addend: 0,
        }];
        let data_items = [Data {
            target: Target { space: Space::Static, symbol: ro_sym },
            bytes: &ro_bytes,
            align: 8,
            words: &ro_words,
            outside: &[],
            place: DataPlace::ReadOnly,
        }];
        let mut sym_names = CapVec::with_capacity(owned_names.len());
        for (s, n) in owned_names.iter() {
            sym_names.push((*s, n.as_str()));
        }

        let seed = [0x3Cu8; 32];
        let (base_laid, base_aux, base_img) = build_full(&syms, &base_recs, &data_items, main_sym, &sym_names, &seed);
        let base_facts = check::macho(&base_img).expect("baseline Mach-O valid");
        assert!(base_facts.pages >= 10, "expected >= 10 4 KiB code-signature pages (got {})", base_facts.pages);

        // Repoint the function-starts table into the signature. A patch must
        // refuse this image even though the CodeDirectory itself is unchanged.
        let mut overlap = CapVec::from_slice(base_img.as_slice());
        let parsed = inspect_macho_for_patch(&overlap, base_laid.text_at, base_laid.text_len_bytes()).unwrap();
        let mut dylib = 32usize;
        for _ in 0..bytes::get32(&overlap, 16) {
            if bytes::get32(&overlap, dylib) == LC_LOAD_DYLIB {
                break;
            }
            dylib += usize::try_from(bytes::get32(&overlap, dylib + 4)).unwrap();
        }
        assert_eq!(bytes::get32(&overlap, dylib), LC_LOAD_DYLIB);
        let end = dylib + usize::try_from(bytes::get32(&overlap, dylib + 4)).unwrap();
        overlap[end - 1] = 1;
        assert!(matches!(
            inspect_macho_for_patch(&overlap, base_laid.text_at, base_laid.text_len_bytes()),
            Err(PatchSkipReason::HeaderOrLoadCommandMismatch)
        ));
        overlap[end - 1] = 0;
        let mut command = 32usize;
        for _ in 0..bytes::get32(&overlap, 16) {
            if bytes::get32(&overlap, command) == LC_FUNCTION_STARTS {
                break;
            }
            command += usize::try_from(bytes::get32(&overlap, command + 4)).unwrap();
        }
        assert_eq!(bytes::get32(&overlap, command), LC_FUNCTION_STARTS);
        bytes::set32(&mut overlap, command + 8, u32::try_from(parsed.code_limit).unwrap());
        assert!(matches!(
            inspect_macho_for_patch(&overlap, base_laid.text_at, base_laid.text_len_bytes()),
            Err(PatchSkipReason::SignatureMissing)
        ));
        overlap.free();

        let prev_slots = SlotTable::from_laid(&base_laid, base_aux, alloc).expect("baseline SlotTable");
        base_laid.free();

        // 1. Edit ONE function (`target_idx`, same size, different immediate): full rebuild vs delta patch!
        let mut edited_recs = CapVec::with_capacity(base_recs.len());
        for (i, b) in base_recs.iter().enumerate() {
            if i == target_idx {
                edited_recs.push(make_fn_record(0xBEEF, 32, Some(callee_sym)));
            } else {
                edited_recs.push(CapVec::from_slice(b.as_slice()));
            }
        }
        let (edited_laid, edited_aux, full_rebuild_img) = build_full(&syms, &edited_recs, &data_items, main_sym, &sym_names, &seed);
        assert_ne!(base_img.as_slice(), full_rebuild_img.as_slice());

        let delta_plan = DeltaPlan::plan_from_laid(&prev_slots, &edited_laid, edited_aux, alloc)
            .expect("1-fn edit must produce a valid DeltaPlan");
        assert_eq!(delta_plan.patches_len(), 1, "only the 1 edited function should be patched");

        let mut patched_img = CapVec::from_slice(base_img.as_slice());
        let outcome = try_patch_macho_in_place(patched_img.as_mut_slice(), &delta_plan, Some(&seed), alloc)
            .expect("delta patch should not error");
        match outcome {
            PatchOutcome::Patched { patched_fns, rehashed_pages } => {
                assert_eq!(patched_fns, 1);
                assert!(
                    rehashed_pages >= 1 && rehashed_pages <= 3,
                    "must rehash only touched __text page(s) + UUID page (got {rehashed_pages} of {})",
                    base_facts.pages
                );
            }
            PatchOutcome::NeedFullLink { reason } => panic!("unexpected full link: {reason}"),
        }
        check::macho(&patched_img).expect("patched Mach-O must pass full signature + structure check");
        assert_eq!(
            patched_img.as_slice(),
            full_rebuild_img.as_slice(),
            "in-place Mach-O delta patch must be BIT-FOR-BIT IDENTICAL to full rebuild (including __text, LC_UUID, and entire SHA-256 CodeDirectory slot table!)"
        );

        // 2. Direct `plan_changed_members` (zero full relayout) with a SHRUNK function body:
        //    pads trailing bytes in slot with ARM64 NOP (0xD503_201F) and rehashes ONLY touched pages!
        let shrunk_rec = make_fn_record(0xCAFE, 20, Some(callee_sym));
        let shrunk_member = [Member {
            symbol: syms[target_idx],
            record: read_v2(shrunk_rec.as_slice()).unwrap(),
            tier: Some(Tier::Fast),
        }];
        let shrunk_plan = DeltaPlan::plan_changed_members(
            &prev_slots,
            &shrunk_member,
            |_| None,
            |_| None,
            |_| None,
            alloc,
        )
        .expect("shrunk member must fit in existing slot");
        assert_eq!(shrunk_plan.patches_len(), 1);
        let (pslot, pbytes) = shrunk_plan.patch(0).unwrap();
        let orig_slot = prev_slots.slot_of(syms[target_idx]).unwrap();
        assert!(pslot.code_len < orig_slot.code_len);
        assert_eq!(u64::try_from(pbytes.len()).unwrap(), orig_slot.code_len);
        // Trailing bytes past `pslot.code_len` must be ARM64 `NOP` (`0xD503_201F`).
        for chunk in pbytes[usize::try_from(pslot.code_len).unwrap()..].chunks_exact(4) {
            assert_eq!(chunk, &0xD503_201Fu32.to_le_bytes());
        }
        let mut shrunk_img = CapVec::from_slice(base_img.as_slice());
        let shrunk_outcome = try_patch_macho_in_place(shrunk_img.as_mut_slice(), &shrunk_plan, None, alloc)
            .expect("shrunk delta patch");
        match shrunk_outcome {
            PatchOutcome::Patched { patched_fns, rehashed_pages } => {
                assert_eq!(patched_fns, 1);
                assert!(rehashed_pages >= 1 && rehashed_pages <= 2);
            }
            PatchOutcome::NeedFullLink { reason } => panic!("unexpected full link on shrunk fn: {reason}"),
        }
        check::macho(&shrunk_img).expect("shrunk patched Mach-O must pass SHA-256 CodeDirectory verification");

        // 3. Explicit negative controls (`PatchSkipReason` — Rule 3, zero silent fallbacks!).
        // 3a. Empty image -> MissingExistingImage
        assert_eq!(
            try_patch_macho_in_place(&mut [], &delta_plan, None, alloc).unwrap(),
            PatchOutcome::NeedFullLink { reason: PatchSkipReason::MissingExistingImage }
        );
        // 3b. Bad magic -> HeaderOrLoadCommandMismatch
        let mut bad_hdr = CapVec::from_slice(base_img.as_slice());
        bad_hdr[0] ^= 0xFF;
        assert_eq!(
            try_patch_macho_in_place(bad_hdr.as_mut_slice(), &delta_plan, None, alloc).unwrap(),
            PatchOutcome::NeedFullLink { reason: PatchSkipReason::HeaderOrLoadCommandMismatch }
        );
        // 3c. Function grew past its aligned slot -> FunctionGrewPastSlot
        let grown_rec = make_fn_record(0xDEAD, 80, Some(callee_sym));
        let grown_member = [Member {
            symbol: syms[target_idx],
            record: read_v2(grown_rec.as_slice()).unwrap(),
            tier: Some(Tier::Fast),
        }];
        let grown_err = expect_patch_skip(DeltaPlan::plan_changed_members(&prev_slots, &grown_member, |_| None, |_| None, |_| None, alloc));
        assert!(matches!(
            grown_err,
            PatchSkipReason::FunctionGrewPastSlot { symbol, need, have }
                if symbol == syms[target_idx] && need > have
        ));
        // 3d. Unknown function -> FunctionSetChanged
        let unknown_member = [Member {
            symbol: Symbol::of_name("brand_new_fn"),
            record: read_v2(shrunk_rec.as_slice()).unwrap(),
            tier: Some(Tier::Fast),
        }];
        assert_eq!(
            expect_patch_skip(DeltaPlan::plan_changed_members(&prev_slots, &unknown_member, |_| None, |_| None, |_| None, alloc)),
            PatchSkipReason::FunctionSetChanged
        );
        // 3e. Aux/symtab digest changed -> DataOrSymtabChanged
        let mut diff_aux = edited_aux;
        diff_aux[0] ^= 0x01;
        assert_eq!(
            expect_patch_skip(DeltaPlan::plan_from_laid(&prev_slots, &edited_laid, diff_aux, alloc)),
            PatchSkipReason::DataOrSymtabChanged
        );
        // 3f. Corrupted CodeDirectory magic -> SignatureMissing
        let mut bad_sig = CapVec::from_slice(base_img.as_slice());
        // Locate SuperBlob magic `0xFADE_0CC0` at the tail and corrupt it.
        let sb_magic = sign::SUPER_BLOB.to_be_bytes();
        let sb_pos = bad_sig
            .windows(4)
            .rposition(|w| w == sb_magic)
            .expect("SuperBlob magic present");
        bad_sig[sb_pos] ^= 0xFF;
        assert_eq!(
            try_patch_macho_in_place(bad_sig.as_mut_slice(), &delta_plan, None, alloc).unwrap(),
            PatchOutcome::NeedFullLink { reason: PatchSkipReason::SignatureMissing }
        );
        delta_plan.free();
        shrunk_plan.free();
        edited_laid.free();
        edited_recs.drop_with_alloc_elems(alloc);
        base_recs.drop_with_alloc_elems(alloc);
        grown_rec.free();
        shrunk_rec.free();
        bad_sig.free();
        bad_hdr.free();
        shrunk_img.free();
        patched_img.free();
        full_rebuild_img.free();
        base_img.free();
        sym_names.free();
        owned_names.free();
        syms.free();
    }

    fn expect_patch_skip(result: Result<DeltaPlan<'_>, PatchSkipReason>) -> PatchSkipReason using alloc: Alloc<'_> {
        match result {
            Err(reason) => reason,
            Ok(plan) => {
                plan.free();
                panic!("unexpected delta plan");
            }
        }
    }
}
