//! The Mach-O writer: a laid-out program as one arm64 macOS executable (`MH_EXECUTE`, `MH_PIE`),
//! bound by dyld through chained fixups and signed ad hoc. Every structure is
//! `<mach-o/loader.h>`'s (`mach_header_64`, `segment_command_64`, `section_64`,
//! `linkedit_data_command`, `symtab_command`, `dysymtab_command`, `dylinker_command`,
//! `uuid_command`, `build_version_command`, `entry_point_command`, `dylib_command`), the
//! fixups' `<mach-o/fixup-chains.h>`'s (`dyld_chained_fixups_header`,
//! `dyld_chained_starts_in_image`, `dyld_chained_starts_in_segment`, `dyld_chained_import`,
//! `dyld_chained_ptr_64_rebase`, `dyld_chained_ptr_64_bind`), the symbols' `<mach-o/nlist.h>`'s
//! (`nlist_64`), the signature's [`crate::sign`].
//!
//! The file, in order (file offset = image offset for every region but `__LINKEDIT`):
//!
//! | segment | sections | protection | why |
//! |---|---|---|---|
//! | `__PAGEZERO` | none | none | the first 4 GiB unmapped, so a null pointer faults |
//! | `__TEXT` | `__text` | r-x | the header and load commands, then the code |
//! | `__DATA_CONST` | `__got`, `__const` | rw-, then r-- (`SG_READ_ONLY`) | C names' words, relro parts, read-only data |
//! | `__DATA` | `__data`, `__bss` | rw- | writable and zeroed statics |
//! | `__LINKEDIT` | none | r-- | the chained fixups, function starts, symbols, the signature last |
//!
//! Facts marked "to verify" are believed from the headers' documentation and are checked only
//! by the run test (`examples/export_smoke.rs`): that dyld accepts an executable with no
//! `LC_DYLD_EXPORTS_TRIE` and no `__mh_execute_header` symbol; that `DYLD_CHAINED_PTR_64_OFFSET`
//! with a minimum macOS of 12.0 is bound by every dyld that runs arm64 executables of that
//! minimum; that each `dyld_chained_starts_in_segment` may sit 8-aligned.

use blaze_code::record::Symbol;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::Hasher;
use blaze_own::{AString, AVec, Alloc, Vec};

use crate::bytes;
use crate::commands::{self, Command, Commands, CommandsError, Header, Section, Segment, segment_size};
use crate::eh_out::EhSections;
use crate::error::ExportError;
use crate::layout::{FixTo, Laid, Plan};
use crate::native_dylib::DYLIB_VERSION;
use crate::native_merge::{self, Merged, NATIVE_DATA, NATIVE_TEXT, Sect};
use crate::par::{ExportLinkTimes, ExportRunner, SequentialExportRunner};
use crate::plant::{self, Plant};
use crate::sign;

/// `__TEXT`'s address in an unslid image: past `__PAGEZERO`'s 4 GiB, as ld64 places it.
pub const BASE: u64 = 0x1_0000_0000;
pub const PAGE: u64 = 0x4000;

pub(crate) const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub(crate) const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const MH_EXECUTE: u32 = 2;
/// `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`.
const MH_FLAGS: u32 = 0x1 | 0x4 | 0x80 | 0x20_0000;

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
/// `N_WEAK_REF` (`<mach-o/nlist.h>`): undefined weak reference (`#[linkage = "extern_weak"]`).
const N_WEAK_REF: u16 = 0x0040;

/// `__TEXT`'s sections, each always written (an empty one has size 0): `__text`, `__eh_frame`,
/// `__gcc_except_tab`, `__unwind_info`.
const TEXT_SECTIONS: usize = 4;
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
pub fn plan_for(native_libraries: Option<&[AString<'_>]>) -> Plan {
    Plan { page: PAGE, text_at: up(command_room(native_libraries), 16), const_head: 0 }
}

/// The executable's header and load commands at their largest, in bytes: the list
/// [`write_native`] builds, with every optional segment present at its most sections and the
/// same commands after them ([`tail`], with zeros: no size depends on a value), sized by the same
/// `Command::size` and `segment_size` the writer's bytes follow. `write_native` checks the list
/// it builds against the room this kept, as a typed error in every build
/// (`ExportError::HeaderRoom`).
pub fn command_room(native_libraries: Option<&[AString<'_>]>) -> u64 {
    // __PAGEZERO, __TEXT, __DATA_CONST, __DATA and __LINKEDIT; the native image's two.
    let mut room = commands::HEADER
        + segment_size(0)
        + segment_size(TEXT_SECTIONS as u64)
        + segment_size(DATA_CONST_SECTIONS as u64)
        + segment_size(DATA_SECTIONS as u64)
        + segment_size(0);
    if native_libraries.is_some() {
        room += segment_size(native_merge::CODE_SECTIONS as u64) + segment_size(native_merge::DATA_SECTIONS as u64);
    }
    tail(&Tail::default(), native_libraries.unwrap_or(&[]), |command| room += command.size());
    room
}

/// What the executable's commands after its segments say: `__LINKEDIT`'s pieces as file
/// offsets and sizes, the symbol counts (local function symbols then undefined imports), the entry.
#[derive(Clone, Copy, Default)]
struct Tail {
    fixups: (u64, u64),
    /// `symoff`, local function symbol count (`nlocalsym`), and undefined import count (`nundefsym`,
    /// also `nindirectsyms`).
    symtab_at: u64,
    n_local: u64,
    n_imports: u64,
    strtab: (u64, u64),
    indirect_at: u64,
    entry: u64,
    starts: (u64, u64),
    signature: (u64, u64),
}

/// The executable's commands after its segments, in order: [`write_native`] builds them with
/// the file's values and [`command_room`] with zeros, so the room is this list's size.
fn tail<'n>(t: &Tail, libraries: &'n [AString<'_>], mut push: impl FnMut(Command<'n>)) {
    push(Command::LinkeditData { cmd: LC_DYLD_CHAINED_FIXUPS, off: t.fixups.0, size: t.fixups.1 });
    push(Command::Symtab { symoff: t.symtab_at, nsyms: t.n_local + t.n_imports, stroff: t.strtab.0, strsize: t.strtab.1 });
    // Local function symbols first (0..n_local), then undefined imports (n_local..n_local + n_imports),
    // one indirect row per GOT cell pointing at its undefined symbol index.
    push(Command::Dysymtab {
        fields: [
            0, t.n_local,
            t.n_local, 0,
            t.n_local, t.n_imports,
            0, 0,
            0, 0,
            0, 0,
            t.indirect_at, t.n_imports,
            0, 0,
            0, 0,
        ],
    });
    push(Command::Dylinker { name: DYLD });
    push(Command::Uuid);
    push(Command::BuildVersion { platform: PLATFORM_MACOS, minos: MIN_MACOS, sdk: MIN_MACOS });
    push(Command::Main { entry: t.entry, stack: 0 }); // stacksize 0: the default
    // libSystem first (LIBSYSTEM_ORDINAL), then the native image's libraries (flat lookup binds
    // among all of them); timestamp 2, as ld64 writes it.
    push(Command::Dylib { cmd: LC_LOAD_DYLIB, name: LIB_SYSTEM, timestamp: 2, current: LIB_SYSTEM_CURRENT, compat: LIB_SYSTEM_COMPAT });
    for path in libraries {
        push(Command::Dylib { cmd: LC_LOAD_DYLIB, name: path.as_str(), timestamp: 2, current: DYLIB_VERSION, compat: DYLIB_VERSION });
    }
    push(Command::LinkeditData { cmd: LC_FUNCTION_STARTS, off: t.starts.0, size: t.starts.1 });
    push(Command::LinkeditData { cmd: LC_CODE_SIGNATURE, off: t.signature.0, size: t.signature.1 });
}

fn up(n: u64, to: u64) -> u64 {
    (n + to - 1) & !(to - 1)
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
    Addend64,
}

/// `DYLD_CHAINED_IMPORT_ADDEND64`.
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
    pub what: &'static str,
    pub len: u64,
    /// The slot's image offset, when the value is a slot's (a table's field has none).
    pub at: Option<u64>,
}

/// The chained fixups blob (`dyld_chained_fixups_header`, the starts, the import rows, the
/// symbol pool), and each slot's encoded `DYLD_CHAINED_PTR_64_OFFSET` value by file offset.
/// `fixups` are sorted by address, `slot` reads one as (image offset, what it becomes); `imports`
/// holds each import row in order. Shared by the executable ([`write`]) and the native dylib
/// (`native_dylib.rs`): one encoder of the format.
pub(crate) fn chained_fixups<'a, 'n, F: Sync>(
    fixups: &[F],
    slot: impl Fn(&F) -> (u64, Chain) + Sync,
    segs: &[ChainSeg],
    rows: ImportRows,
    imports: &[ChainImport<'n>],
    alloc: Alloc<'a>,
) -> Result<(AVec<'a, u8>, AVec<'a, (u64, u64)>), ChainTooLarge> {
    chained_fixups_par(fixups, slot, segs, rows, imports, alloc, &SequentialExportRunner)
}

/// Parallel [`chained_fixups`]: encodes chained pointer values in parallel across `fixups` and
/// fills each fixup segment's `dyld_chained_starts_in_segment` page-start table in parallel via
/// `runner`. Output bytes are bit-for-bit identical to [`chained_fixups`] (Rule 25).
pub(crate) fn chained_fixups_par<'a, 'n, F: Sync, R: ExportRunner>(
    fixups: &[F],
    slot: impl Fn(&F) -> (u64, Chain) + Sync,
    segs: &[ChainSeg],
    rows: ImportRows,
    imports: &[ChainImport<'n>],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(AVec<'a, u8>, AVec<'a, (u64, u64)>), ChainTooLarge> {
    let slot_ref = &slot;
    let imports_len = imports.len();
    let mut encoded: AVec<'_, Result<(u64, u64), ChainTooLarge>> = Vec::with_capacity_in(fixups.len(), alloc);
    encoded.resize(fixups.len(), Ok((0, 0)));
    runner.for_each_chunk_mut(encoded.as_mut_slice(), 512, |start, chunk| {
        for (i, out_slot) in chunk.iter_mut().enumerate() {
            let k = start + i;
            let Some(item) = fixups.get(k) else { continue };
            let (at, to) = slot_ref(item);
            let next = match fixups.get(k + 1).map(slot_ref) {
                Some((n, _)) if n / PAGE == at / PAGE => (n - at) / STRIDE,
                _ => 0,
            };
            *out_slot = match to {
                // `dyld_chained_ptr_64_rebase`: target (36 bits), high8 (8), reserved (7), next (12),
                // bind (1). Each field is its own typed value ([`Target36`], `u8`), so nothing here
                // can overlap another: a target past 36 bits was refused where the chain was made.
                Chain::Rebase { target, high8 } => Ok((at, target.get() | (u64::from(high8) << 36) | (next << 51))),
                Chain::Bind { import } => {
                    if import >= 1 << 24 {
                        Err(ChainTooLarge { what: "a chained bind's 24-bit ordinal", len: u64::from(import), at: Some(at) })
                    } else if usize::try_from(import).ok().is_none_or(|idx| idx >= imports_len) {
                        Err(ChainTooLarge { what: "a chained bind's import index", len: u64::from(import), at: Some(at) })
                    } else {
                        Ok((at, u64::from(import) | (next << 51) | (1 << 63)))
                    }
                }
            };
        }
    });
    let mut slots: AVec<'a, (u64, u64)> = Vec::with_capacity_in(fixups.len(), alloc);
    for entry in encoded {
        slots.push(entry?);
    }

    let mut blob: AVec<'a, u8> = Vec::new_in(alloc);
    // `dyld_chained_fixups_header`, its offsets filled below.
    for _ in 0..7 {
        bytes::u32(&mut blob, 0);
    }
    bytes::pad(&mut blob, 8);
    let starts_at = blob.len();
    let segs_len = u32::try_from(segs.len()).map_err(|_| ChainTooLarge { what: "chained segment count", len: u64::MAX, at: None })?;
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
    let mut seg_plans: AVec<'_, SegPlan> = Vec::new_in(alloc);
    let mut seg_splits: AVec<'_, usize> = Vec::new_in(alloc);
    seg_splits.push(0);
    let mut cursor = segs_region_start;
    for (s, seg) in segs.iter().enumerate() {
        if !seg.fixups {
            continue;
        }
        let aligned = (cursor + 7) & !7;
        let pad_lead = aligned - cursor;
        let rel = u32::try_from(aligned - starts_at)
            .map_err(|_| ChainTooLarge { what: "a chained segment info offset", len: u64::MAX, at: None })?;
        bytes::set32(&mut blob, infos_at + 4 * s, rel);
        let pages = usize::try_from(seg.vm_size / PAGE)
            .map_err(|_| ChainTooLarge { what: "a segment's 16-bit page count", len: seg.vm_size, at: None })?;
        if pages > usize::from(u16::MAX) {
            return Err(ChainTooLarge { what: "a segment's 16-bit page count", len: seg.vm_size, at: None });
        }
        let seg_bytes = 22usize
            .checked_add(2usize.checked_mul(pages).ok_or(ChainTooLarge { what: "a segment's page table", len: seg.vm_size, at: None })?)
            .ok_or(ChainTooLarge { what: "a segment's page table", len: seg.vm_size, at: None })?;
        let seg_end = aligned.checked_add(seg_bytes).ok_or(ChainTooLarge { what: "a segment's page table", len: seg.vm_size, at: None })?;
        let fixup_lo = slots.partition_point(|&(at, _)| at < seg.vm);
        let fixup_hi = slots.partition_point(|&(at, _)| at < seg.vm.saturating_add(seg.vm_size));
        seg_plans.push(SegPlan { seg_vm: seg.vm, pages, pad_lead, fixup_lo, fixup_hi });
        seg_splits.push(seg_end - segs_region_start);
        cursor = seg_end;
    }

    // Fill every fixup segment's `dyld_chained_starts_in_segment` header & page starts in parallel.
    blob.resize(cursor, 0);
    if !seg_plans.is_empty() {
        let mut seg_done: AVec<'_, Option<()>> = Vec::with_capacity_in(seg_plans.len(), alloc);
        seg_done.resize(seg_plans.len(), None);
        let seg_plans_slice = seg_plans.as_slice();
        let seg_splits_slice = seg_splits.as_slice();
        let slots_slice = slots.as_slice();
        if let Some(region) = blob.get_mut(segs_region_start..cursor) {
            runner.map_splits_mut(region, seg_splits_slice, seg_done.as_mut_slice(), |part_idx, slice| {
                let Some(plan) = seg_plans_slice.get(part_idx) else { return };
                let Some(dst) = slice.get_mut(plan.pad_lead..) else { return };
                let size_u32 = u32::try_from(22 + 2 * plan.pages).unwrap_or(u32::MAX);
                let page_u16 = u16::try_from(PAGE).unwrap_or(0);
                let pages_u16 = u16::try_from(plan.pages).unwrap_or(0);
                if let Some(hdr) = dst.get_mut(..22) {
                    hdr.split_at_mut(4).0.copy_from_slice(&size_u32.to_le_bytes());
                }
                if let Some(d) = dst.get_mut(4..6) { d.copy_from_slice(&page_u16.to_le_bytes()); }
                if let Some(d) = dst.get_mut(6..8) { d.copy_from_slice(&DYLD_CHAINED_PTR_64_OFFSET.to_le_bytes()); }
                if let Some(d) = dst.get_mut(8..16) { d.copy_from_slice(&plan.seg_vm.to_le_bytes()); }
                if let Some(d) = dst.get_mut(16..20) { d.copy_from_slice(&0u32.to_le_bytes()); }
                if let Some(d) = dst.get_mut(20..22) { d.copy_from_slice(&pages_u16.to_le_bytes()); }
                let none_le = DYLD_CHAINED_PTR_START_NONE.to_le_bytes();
                for p in 0..plan.pages {
                    let off = 22 + 2 * p;
                    if let Some(cell) = dst.get_mut(off..off + 2) {
                        cell.copy_from_slice(&none_le);
                    }
                }
                // Each page's first fixup (`slots_slice` is sorted by address).
                if let Some(seg_slots) = slots_slice.get(plan.fixup_lo..plan.fixup_hi) {
                    for &(at, _) in seg_slots.iter().rev() {
                        let rel = at - plan.seg_vm;
                        if let (Ok(page), Ok(offset)) = (usize::try_from(rel / PAGE), u16::try_from(rel % PAGE)) {
                            let off = 22 + 2 * page;
                            if let Some(cell) = dst.get_mut(off..off + 2) {
                                cell.copy_from_slice(&offset.to_le_bytes());
                            }
                        }
                    }
                }
            });
        }
    }

    match rows {
        ImportRows::Plain => bytes::pad(&mut blob, 4),
        ImportRows::Addend64 => bytes::pad(&mut blob, 8),
    }
    let imports_at = blob.len();
    let mut name_at = 0u64;
    for row in imports.iter() {
        match rows {
            ImportRows::Plain => {
                if name_at >= 1 << 23 {
                    return Err(ChainTooLarge { what: "a chained import's 23-bit name offset", len: name_at, at: None });
                }
                if row.ordinal > 0xFF {
                    return Err(ChainTooLarge { what: "a DYLD_CHAINED_IMPORT row's 8-bit ordinal", len: u64::from(row.ordinal), at: None });
                }
                if row.addend != 0 {
                    return Err(ChainTooLarge { what: "an addend in a DYLD_CHAINED_IMPORT row, which holds none", len: u64::from_le_bytes(row.addend.to_le_bytes()), at: None });
                }
                let name_u32 = u32::try_from(name_at).map_err(|_| ChainTooLarge { what: "a chained import's 23-bit name offset", len: name_at, at: None })?;
                // `dyld_chained_import`: lib_ordinal, weak_import, name_offset.
                bytes::u32(&mut blob, u32::from(row.ordinal) | (u32::from(row.weak) << 8) | (name_u32 << 9));
            }
            ImportRows::Addend64 => {
                if name_at > u64::from(u32::MAX) {
                    return Err(ChainTooLarge { what: "a chained import's 32-bit name offset", len: name_at, at: None });
                }
                // `dyld_chained_import_addend64`: lib_ordinal, weak_import, reserved, name_offset; addend.
                bytes::u64(&mut blob, u64::from(row.ordinal) | (u64::from(row.weak) << 16) | (name_at << 32));
                bytes::u64(&mut blob, u64::from_le_bytes(row.addend.to_le_bytes()));
            }
        }
        name_at += u64::try_from(row.lead.len() + row.name.len() + 1).unwrap_or(u64::MAX);
    }
    let symbols_at = blob.len();
    for row in imports.iter() {
        blob.extend_from_slice(row.lead);
        blob.extend_from_slice(row.name);
        blob.push(0);
    }
    bytes::pad(&mut blob, 8);
    let imports_count = u32::try_from(imports.len())
        .map_err(|_| ChainTooLarge { what: "the chained import count", len: u64::try_from(imports.len()).unwrap_or(u64::MAX), at: None })?;
    let starts_at_u32 = u32::try_from(starts_at).map_err(|_| ChainTooLarge { what: "chained fixups starts offset", len: u64::MAX, at: None })?;
    let imports_at_u32 = u32::try_from(imports_at).map_err(|_| ChainTooLarge { what: "chained fixups imports offset", len: u64::MAX, at: None })?;
    let symbols_at_u32 = u32::try_from(symbols_at).map_err(|_| ChainTooLarge { what: "chained fixups symbols offset", len: u64::MAX, at: None })?;
    bytes::set32(&mut blob, 0, 0); // fixups_version
    bytes::set32(&mut blob, 4, starts_at_u32);
    bytes::set32(&mut blob, 8, imports_at_u32);
    bytes::set32(&mut blob, 12, symbols_at_u32);
    bytes::set32(&mut blob, 16, imports_count);
    let format = match rows {
        ImportRows::Plain => DYLD_CHAINED_IMPORT,
        ImportRows::Addend64 => DYLD_CHAINED_IMPORT_ADDEND64,
    };
    bytes::set32(&mut blob, 20, format);
    bytes::set32(&mut blob, 24, 0); // symbols_format: not compressed
    Ok((blob, slots))
}

/// The chained fixups blob, and each fixup slot's encoded value by image offset: the
/// program's imports are libSystem's (ordinal 1), named with the platform's `_`; a native
/// image's (native_merge.rs) follow, by flat lookup, with their addends (`Addend64` rows then).
fn chained_par<'a, R: ExportRunner>(
    laid: &Laid<'_, '_>,
    native: Option<&Merged<'_, '_>>,
    segs: &[Seg],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(AVec<'a, u8>, AVec<'a, (u64, u64)>), ExportError> {
    let mut chain_segs: AVec<'a, ChainSeg> = Vec::with_capacity_in(segs.len(), alloc);
    for seg in segs {
        chain_segs.push(ChainSeg { vm: seg.vm, vm_size: seg.vm_size, fixups: seg.fixups });
    }
    // A program import the image defines is a rebase to it (`Merged::direct`); the rows left
    // keep their order (`kept`, and each import's new row in `row_of`).
    let direct_slice: &[(u32, u64)] = native.map_or(&[], |m| m.direct.as_slice());
    let direct = |import: u32| {
        direct_slice
            .binary_search_by_key(&import, |&(row, _)| row)
            .ok()
            .and_then(|i| direct_slice.get(i))
            .map(|&(_, target)| target)
    };
    let mut kept: AVec<'a, u32> = Vec::with_capacity_in(laid.imports.len(), alloc);
    let mut row_of: AVec<'a, u32> = Vec::with_capacity_in(laid.imports.len(), alloc);
    for k in 0..laid.imports.len() {
        let k_u32 = u32::try_from(k).map_err(|_| ExportError::TooLarge { what: "a program import index", len: u64::MAX })?;
        let next_row = u32::try_from(kept.len()).map_err(|_| ExportError::TooLarge { what: "a program import index", len: u64::MAX })?;
        row_of.push(next_row);
        if direct(k_u32).is_none() {
            kept.push(k_u32);
        }
    }
    // Resolve program fixups to `Chain` entries in parallel, then append native fixups (sorted).
    let prog_fixups = laid.fixups.as_slice();
    let row_of_slice = row_of.as_slice();
    let mut prog_chains: AVec<'_, Result<(u64, Chain), ExportError>> = Vec::with_capacity_in(prog_fixups.len(), alloc);
    prog_chains.resize(prog_fixups.len(), Ok((0, Chain::Bind { import: 0 })));
    runner.for_each_chunk_mut(prog_chains.as_mut_slice(), 512, |start, chunk| {
        let rebase = |target: u64| Chain::untagged(target).ok_or(ExportError::TooLarge { what: REBASE_TOO_FAR, len: target });
        for (i, slot) in chunk.iter_mut().enumerate() {
            let Some(&f) = prog_fixups.get(start + i) else { continue };
            *slot = match f.to {
                FixTo::Rebase { target } => rebase(target).map(|to| (f.at, to)),
                FixTo::Bind { import } => match direct(import) {
                    Some(target) => rebase(target).map(|to| (f.at, to)),
                    None => usize::try_from(import)
                        .ok()
                        .and_then(|idx| row_of_slice.get(idx))
                        .copied()
                        .ok_or(ExportError::TooLarge { what: "a program import index", len: u64::from(import) })
                        .map(|row| (f.at, Chain::Bind { import: row })),
                },
            };
        }
    });
    let mut all: AVec<'a, (u64, Chain)> = Vec::with_capacity_in(laid.fixups.len() + native.map_or(0, |m| m.fixups.len()), alloc);
    for entry in prog_chains {
        all.push(entry?);
    }
    if let Some(m) = native {
        all.extend_from_slice(&m.fixups);
    }
    let (rows, count) = match native {
        None => (ImportRows::Plain, kept.len()),
        Some(m) => (ImportRows::Addend64, kept.len() + m.imports.len()),
    };
    let mut all_imports: AVec<'a, ChainImport<'_>> = Vec::with_capacity_in(count, alloc);
    for &k in kept.iter() {
        let Some(imp) = usize::try_from(k).ok().and_then(|idx| laid.imports.get(idx)) else {
            return Err(ExportError::TooLarge { what: "a program import index", len: u64::from(k) });
        };
        all_imports.push(ChainImport { lead: b"_", name: imp.name.as_bytes(), ordinal: 1, weak: imp.weak, addend: 0 });
    }
    if let Some(m) = native {
        all_imports.extend_from_slice(&m.imports);
    }
    chained_fixups_par(&all, |c: &(u64, Chain)| *c, &chain_segs, rows, &all_imports, alloc, runner)
        .map_err(|e| ExportError::TooLarge { what: e.what, len: e.len })
}

/// A segment's command: at its image offset past `__PAGEZERO`, which is at 0.
fn segment(seg: &Seg) -> Segment<'static> {
    let vmaddr = if seg.name == "__PAGEZERO" { 0 } else { BASE + seg.vm };
    Segment { name: seg.name, vmaddr, vm_size: seg.vm_size, file: seg.file, file_size: seg.file_size, prot: seg.prot, flags: seg.flags }
}

/// `section_64`: `addr` an image offset, `offset` its file offset (0 for zero fill).
fn section(name: &'static str, seg: &'static str, addr: u64, size: u64, offset: u64, align: u32, flags: u32) -> Section<'static> {
    Section { name, seg, addr: BASE + addr, size, offset, align, flags, reserved1: 0 }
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
pub fn write<'a>(laid: &Laid<'_, '_>, eh: &EhSections<'_>, identifier: &str, seed: &[u8; 32], out: &mut AVec<'a, u8>, alloc: Alloc<'a>) -> Result<[u8; 16], ExportError> {
    write_native(laid, eh, None, &[], identifier, seed, out, alloc)
}

/// [`write`] with the program's native image merged (native_merge.rs) and optional local
/// `N_SECT` function symbol names (`symbol_names`): its two segments after the program's, its
/// libraries after libSystem, its fixups and import rows in the one chained blob,
/// `MH_HAS_TLV_DESCRIPTORS` when it has thread-locals. The layout's plan must be [`plan_for`]
/// of the image's libraries: a header past the room it kept is `ExportError::HeaderRoom`.
#[allow(clippy::too_many_arguments)]
pub fn write_native<'a>(
    laid: &Laid<'_, '_>,
    eh: &EhSections<'_>,
    native: Option<&Merged<'_, '_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    seed: &[u8; 32],
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<[u8; 16], ExportError> {
    let mut times = ExportLinkTimes::default();
    write_native_par(laid, eh, native, symbol_names, identifier, seed, out, alloc, &SequentialExportRunner, &mut times)
}

/// Parallel [`write_native`]: O(1) symbol name index, single exact reservation of `link` and `out`,
/// parallel `__text` copy, and parallel 4 KiB ad-hoc SHA-256 page signing (bit-for-bit identical
/// to [`write_native`], Rule 25).
#[allow(clippy::too_many_arguments)]
pub fn write_native_par<'a, R: ExportRunner>(
    laid: &Laid<'_, '_>,
    eh: &EhSections<'_>,
    native: Option<&Merged<'_, '_>>,
    symbol_names: &[(Symbol, &str)],
    identifier: &str,
    seed: &[u8; 32],
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<[u8; 16], ExportError> {
    let t_write = runner.now_ns();
    let has_const = !laid.konst.is_empty();
    let has_data = !laid.data.is_empty() || laid.zero_len > 0;
    // `__TEXT` holds the code and, after it, the unwind tables (eh_out.rs).
    let text_size = up(eh.end(), PAGE);
    let const_size = up(laid.konst.len() as u64, PAGE);
    let data_file = up(laid.data.len() as u64, PAGE);
    let mut file_end = text_size;
    let mut segs: AVec<'_, Seg> = Vec::new_in(alloc);
    let none = 0;
    segs.push(Seg { name: "__PAGEZERO", vm: 0, vm_size: BASE, file: 0, file_size: 0, prot: none, flags: 0, fixups: false });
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
    let mut native_file = 0u64;
    if let Some(m) = native {
        native_file = up(file_end, PAGE);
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
        let data_file = up(m.file_end.max(m.data_at) - m.data_at, PAGE);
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
    // `__LINKEDIT`'s pieces, at offsets from its start.
    let (fixups_blob, slots) = chained_par(laid, native, &segs_with_linkedit(&segs, vm_end, alloc), alloc, runner)?;
    let mut link: AVec<'_, u8> = Vec::new_in(alloc);
    let link_off = file_end;
    let fixups_at = link.len() as u64;
    link.extend_from_slice(&fixups_blob);
    bytes::pad(&mut link, 8);
    let starts_at = link.len() as u64;
    let mut homes: AVec<'_, u64> = Vec::with_capacity_in(laid.placed.len(), alloc);
    for p in laid.placed.iter() {
        homes.push(p.at);
    }
    homes.sort_unstable();
    homes.dedup();
    let mut last = 0u64;
    for &home in homes.iter() {
        bytes::uleb(&mut link, home - last);
        last = home;
    }
    link.push(0);
    bytes::pad(&mut link, 8);
    let starts_len = link.len() as u64 - starts_at;
    let symtab_at = u64::try_from(link.len()).map_err(|_| ExportError::TooLarge { what: "the Mach-O symbol table offset", len: u64::MAX })?;
    // Parallelize `sanitized_info` scans over `symbol_names`, then build a deterministic O(1)
    // index (keeping the lexicographically smallest name on duplicate `Symbol`, matching
    // `sort_unstable + dedup_by_key` byte-for-byte — Rule 25) and resolve in placement order.
    let mut local_syms: AVec<'_, (&str, usize, bool, u64)> = Vec::new_in(alloc);
    let mut strtab_est = 2usize;
    if !symbol_names.is_empty() {
        let mut sanitized: AVec<'_, (usize, bool)> = Vec::with_capacity_in(symbol_names.len(), alloc);
        sanitized.resize(symbol_names.len(), (0, false));
        runner.for_each_chunk_mut(sanitized.as_mut_slice(), 512, |start, chunk| {
            for (i, slot) in chunk.iter_mut().enumerate() {
                if let Some(&(_, name)) = symbol_names.get(start + i) {
                    *slot = sanitized_info(name);
                }
            }
        });
        let mut name_map: Map<Symbol, (&str, usize, bool), FixedState, Alloc<'a>> =
            Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(symbol_names.len()) });
        for (&(sym, name), &(slen, has_nul)) in symbol_names.iter().zip(sanitized.iter()) {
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
                local_syms.push((name, slen, has_nul, BASE + p.at));
                strtab_est = strtab_est.saturating_add(slen + 2);
            }
        }
    }
    let n_local = local_syms.len();
    let n = laid.imports.len();
    let mut local_strx: AVec<'_, u32> = Vec::with_capacity_in(n_local, alloc);
    let mut import_strx: AVec<'_, u32> = Vec::with_capacity_in(n, alloc);
    let mut strx = 2u32;
    for &(_name, slen, _has_nul, _value) in local_syms.iter() {
        local_strx.push(strx);
        let step = slen
            .checked_add(2)
            .and_then(|v| u32::try_from(v).ok())
            .ok_or(ExportError::TooLarge { what: "the Mach-O string table", len: u64::from(strx) })?;
        strx = strx
            .checked_add(step)
            .ok_or(ExportError::TooLarge { what: "the Mach-O string table", len: u64::from(strx) })?;
    }
    for import in laid.imports.iter() {
        import_strx.push(strx);
        strtab_est = strtab_est.saturating_add(import.name.len() + 2);
        let step = import
            .name
            .len()
            .checked_add(2)
            .and_then(|v| u32::try_from(v).ok())
            .ok_or(ExportError::TooLarge { what: "the Mach-O string table", len: u64::from(strx) })?;
        strx = strx
            .checked_add(step)
            .ok_or(ExportError::TooLarge { what: "the Mach-O string table", len: u64::from(strx) })?;
    }
    let strtab_raw_len = usize::try_from(strx)
        .map_err(|_| ExportError::TooLarge { what: "the Mach-O string table", len: u64::from(strx) })?;
    let total_syms = n_local.saturating_add(n);
    let link_tail_est = total_syms.saturating_mul(16) + n.saturating_mul(4) + strtab_est + 32;
    link.reserve(link_tail_est);

    // Write `nlist_64` entries in parallel directly into `link`.
    let nlist_start = link.len();
    let nlist_bytes = total_syms
        .checked_mul(16)
        .ok_or(ExportError::TooLarge { what: "the Mach-O symbol table", len: u64::MAX })?;
    link.resize(nlist_start + nlist_bytes, 0);
    if total_syms > 0 {
        let local_syms_slice = local_syms.as_slice();
        let local_strx_slice = local_strx.as_slice();
        let import_strx_slice = import_strx.as_slice();
        let imports_slice = laid.imports.as_slice();
        if let Some(nlist_region) = link.get_mut(nlist_start..nlist_start + nlist_bytes) {
            let (entries, _) = nlist_region.as_chunks_mut::<16>();
            runner.for_each_chunk_mut(entries, 512, |start, chunk| {
                for (i, slot) in chunk.iter_mut().enumerate() {
                    let idx = start + i;
                    if idx < n_local {
                        let Some(&s) = local_strx_slice.get(idx) else { continue };
                        let Some(&(_, _, _, val)) = local_syms_slice.get(idx) else { continue };
                        let s_le = s.to_le_bytes();
                        let v_le = val.to_le_bytes();
                        *slot = [
                            s_le[0], s_le[1], s_le[2], s_le[3],
                            N_SECT, 1, 0, 0,
                            v_le[0], v_le[1], v_le[2], v_le[3], v_le[4], v_le[5], v_le[6], v_le[7],
                        ];
                    } else {
                        let imp_idx = idx - n_local;
                        let Some(&s) = import_strx_slice.get(imp_idx) else { continue };
                        let Some(imp) = imports_slice.get(imp_idx) else { continue };
                        let desc = LIBSYSTEM_ORDINAL | if imp.weak { N_WEAK_REF } else { 0 };
                        let s_le = s.to_le_bytes();
                        let d_le = desc.to_le_bytes();
                        *slot = [
                            s_le[0], s_le[1], s_le[2], s_le[3],
                            N_UNDEF_EXT, 0, d_le[0], d_le[1],
                            0, 0, 0, 0, 0, 0, 0, 0,
                        ];
                    }
                }
            });
        }
    }
    let indirect_at = u64::try_from(link.len()).map_err(|_| ExportError::TooLarge { what: "the indirect symbol table offset", len: u64::MAX })?;
    for k in 0..n {
        let sym_idx = n_local
            .checked_add(k)
            .and_then(|v| u32::try_from(v).ok())
            .ok_or(ExportError::TooLarge { what: "the indirect symbol table index", len: u64::MAX })?;
        bytes::u32(&mut link, sym_idx);
    }
    let strtab_at = u64::try_from(link.len()).map_err(|_| ExportError::TooLarge { what: "the Mach-O string table offset", len: u64::MAX })?;
    let strtab_start = link.len();
    link.resize(strtab_start + strtab_raw_len, 0);
    if let Some(lead) = link.get_mut(strtab_start..strtab_start + 2) {
        lead.copy_from_slice(b" \0");
    }

    // Populate `strtab` in parallel chunks via `map_splits_mut`.
    const STRTAB_CHUNK_SYMS: usize = 512;
    let local_strtab_end = import_strx
        .first()
        .and_then(|&v| usize::try_from(v).ok())
        .unwrap_or(strtab_raw_len);
    if n_local > 0 {
        let num_chunks = n_local.div_ceil(STRTAB_CHUNK_SYMS);
        let mut splits: AVec<'_, usize> = Vec::with_capacity_in(num_chunks + 1, alloc);
        splits.push(0);
        for c in 1..num_chunks {
            let sym_i = c * STRTAB_CHUNK_SYMS;
            let off = local_strx
                .get(sym_i)
                .and_then(|&v| usize::try_from(v).ok())
                .unwrap_or(2)
                .saturating_sub(2);
            splits.push(off);
        }
        splits.push(local_strtab_end.saturating_sub(2));
        let mut done: AVec<'_, Option<()>> = Vec::with_capacity_in(num_chunks, alloc);
        done.resize(num_chunks, None);
        let local_syms_slice = local_syms.as_slice();
        if let Some(region) = link.get_mut(strtab_start + 2..strtab_start + local_strtab_end) {
            runner.map_splits_mut(region, splits.as_slice(), done.as_mut_slice(), |part_idx, slice| {
                let lo = part_idx * STRTAB_CHUNK_SYMS;
                let hi = (lo + STRTAB_CHUNK_SYMS).min(n_local);
                let Some(sym_chunk) = local_syms_slice.get(lo..hi) else { return };
                let mut pos = 0usize;
                for &(name, _slen, has_nul, _) in sym_chunk {
                    if let Some(slot) = slice.get_mut(pos) {
                        *slot = b'_';
                    }
                    pos += 1;
                    if !has_nul {
                        let nb = name.as_bytes();
                        let end = pos + nb.len();
                        if let Some(dst) = slice.get_mut(pos..end) {
                            dst.copy_from_slice(nb);
                        }
                        pos = end;
                    } else {
                        for &b in name.as_bytes() {
                            if b != 0 {
                                if let Some(slot) = slice.get_mut(pos) {
                                    *slot = b;
                                }
                                pos += 1;
                            }
                        }
                    }
                    if let Some(slot) = slice.get_mut(pos) {
                        *slot = 0;
                    }
                    pos += 1;
                }
            });
        }
    }
    let mut imp_pos = strtab_start + local_strtab_end;
    for import in laid.imports.iter() {
        let nb = import.name.as_bytes();
        if let Some(slot) = link.get_mut(imp_pos) {
            *slot = b'_';
        }
        if let Some(dst) = link.get_mut(imp_pos + 1..imp_pos + 1 + nb.len()) {
            dst.copy_from_slice(nb);
        }
        if let Some(slot) = link.get_mut(imp_pos + 1 + nb.len()) {
            *slot = 0;
        }
        imp_pos += nb.len() + 2;
    }
    bytes::pad(&mut link, 8);
    let strtab_len = u64::try_from(link.len()).map_err(|_| ExportError::TooLarge { what: "the Mach-O string table size", len: u64::MAX })? - strtab_at;
    bytes::pad(&mut link, 16);
    let code_limit = link_off + link.len() as u64;
    let sig_len = sign::len(identifier, code_limit);
    let link_len = link.len() as u64 + sig_len;
    let link_seg = Seg {
        name: "__LINKEDIT",
        vm: vm_end,
        vm_size: up(link_len, PAGE),
        file: link_off,
        file_size: link_len,
        prot: VM_PROT_READ,
        flags: 0,
        fixups: false,
    };
    segs.push(link_seg);

    // The header and load commands, built first as a list (commands.rs): `ncmds` and
    // `sizeofcmds` are the list's, and the room `plan_for` kept before the code (`text_at`,
    // [`command_room`] of the same commands at their largest) is checked against it in every
    // build.
    let got_size = 8 * n as u64;
    let mut cmds = Commands::new(alloc);
    for seg in segs.iter() {
        match seg.name {
            "__TEXT" => {
                let sections: [Section<'_>; TEXT_SECTIONS] = [
                    section("__text", "__TEXT", laid.text_at, laid.text.len() as u64, laid.text_at, 4, S_CODE),
                    section("__eh_frame", "__TEXT", eh.eh_frame_at, eh.eh_frame.len() as u64, eh.eh_frame_at, 3, S_EH_FRAME),
                    section("__gcc_except_tab", "__TEXT", eh.except_tab_at, eh.except_tab.len() as u64, eh.except_tab_at, 2, S_REGULAR),
                    section("__unwind_info", "__TEXT", eh.unwind_info_at, eh.unwind_info.len() as u64, eh.unwind_info_at, 2, S_REGULAR),
                ];
                cmds.segment(segment(seg), sections);
            }
            "__DATA_CONST" => {
                let mut cursor = laid.got_at + got_size;
                let mod_init = laid.inits.map(|(at, len)| {
                    cursor = at + len;
                    section("__mod_init_func", "__DATA_CONST", at, len, at, 3, S_MOD_INIT_FUNC_POINTERS)
                });
                let const_start = up(cursor, 16);
                let rest = laid.const_end().saturating_sub(const_start);
                let sections: [Option<Section<'_>>; DATA_CONST_SECTIONS] = [
                    (n > 0).then(|| section("__got", "__DATA_CONST", laid.got_at, got_size, laid.got_at, 3, S_NON_LAZY_SYMBOL_POINTERS)),
                    mod_init,
                    (rest > 0).then(|| section("__const", "__DATA_CONST", const_start, rest, const_start, 4, S_REGULAR)),
                ];
                cmds.segment(segment(seg), sections.into_iter().flatten());
            }
            "__DATA" => {
                let data = laid.data.len() as u64;
                let sections: [Option<Section<'_>>; DATA_SECTIONS] = [
                    (data > 0).then(|| section("__data", "__DATA", laid.data_at, data, laid.data_at, 4, S_REGULAR)),
                    (laid.zero_len > 0).then(|| section("__bss", "__DATA", laid.zero_at, laid.zero_len, 0, 4, S_ZEROFILL)),
                ];
                cmds.segment(segment(seg), sections.into_iter().flatten());
            }
            NATIVE_TEXT | NATIVE_DATA => {
                let sects: &[Sect] = match native {
                    Some(m) if seg.name == NATIVE_TEXT => &m.code,
                    Some(m) => &m.data,
                    None => &[],
                };
                let sections = sects.iter().map(|s| {
                    let offset = if s.zero { 0 } else { s.at - seg.vm + seg.file };
                    section(s.name, seg.name, s.at, s.len, offset, s.align_log2, s.flags)
                });
                cmds.segment(segment(seg), sections);
            }
            _ => cmds.segment(segment(seg), []),
        }
    }
    let n_local_u64 = u64::try_from(n_local).map_err(|_| ExportError::TooLarge { what: "the Mach-O local symbol count", len: u64::MAX })?;
    let n_imports_u64 = u64::try_from(n).map_err(|_| ExportError::TooLarge { what: "the Mach-O import symbol count", len: u64::MAX })?;
    let t = Tail {
        fixups: (link_off + fixups_at, fixups_blob.len() as u64),
        symtab_at: link_off + symtab_at,
        n_local: n_local_u64,
        n_imports: n_imports_u64,
        strtab: (link_off + strtab_at, strtab_len),
        indirect_at: link_off + indirect_at,
        entry: laid.entry,
        starts: (link_off + starts_at, starts_len),
        signature: (code_limit, sig_len),
    };
    let libraries: &[AString<'_>] = match native {
        Some(m) => &m.libraries,
        None => &[],
    };
    tail(&t, libraries, |command| cmds.push(command));
    out.clear();
    let final_file_len = usize::try_from(code_limit.saturating_add(sig_len))
        .map_err(|_| ExportError::TooLarge { what: "the Mach-O output size", len: code_limit.saturating_add(sig_len) })?;
    out.reserve_exact(final_file_len);
    let header = Header { filetype: MH_EXECUTE, flags: MH_FLAGS | native.map_or(0, |m| m.header_flags()) };
    let uuid_at = match cmds.write(out, header, laid.text_at) {
        Ok(written) => written.uuid_at,
        Err(CommandsError::Room { need, room }) => return Err(ExportError::HeaderRoom { what: "the executable", need, room }),
        Err(CommandsError::Field { what, value }) => return Err(ExportError::TooLarge { what, len: value }),
    };

    // The regions at their offsets, the fixups' slots in them.
    out.resize(laid.text_at as usize, 0);
    // Direct single-pass copy into pre-reserved capacity avoids an extra full-size zero-fill pass.
    out.extend_from_slice(&laid.text);
    out.resize(eh.eh_frame_at as usize, 0);
    out.extend_from_slice(&eh.eh_frame);
    out.resize(eh.except_tab_at as usize, 0);
    out.extend_from_slice(&eh.except_tab);
    out.resize(eh.unwind_info_at as usize, 0);
    out.extend_from_slice(&eh.unwind_info);
    out.resize(text_size as usize, 0);
    if has_const {
        let const_at = usize::try_from(laid.const_at).map_err(|_| ExportError::TooLarge { what: "__DATA_CONST offset", len: laid.const_at })?;
        out.resize(const_at, 0);
        out.extend_from_slice(&laid.konst);
        out.resize((laid.const_at + const_size) as usize, 0);
    }
    if has_data && !laid.data.is_empty() {
        out.resize(laid.data_at as usize, 0);
        out.extend_from_slice(&laid.data);
        out.resize((laid.data_at + data_file) as usize, 0);
    }
    if let Some(m) = native {
        out.resize(native_file as usize, 0);
        out.extend_from_slice(m.bytes);
        out.resize(file_end as usize, 0);
    }
    // `__LINKEDIT`'s offset was measured before the regions were written, and every load
    // command above already names it: refused in every build when the regions came out other.
    if out.len() as u64 != link_off {
        return Err(ExportError::Remeasured { what: "the executable's regions before __LINKEDIT", measured: link_off, written: out.len() as u64 });
    }
    // A slot's file offset: its image offset, but for the native image's (moved in the file).
    let file_of = |at: u64| native.map_or(at, |m| m.file_of(at, native_file));
    let late = plant::on(Plant::SignBeforeLastFixup) && !slots.is_empty();
    let written = if late { slots.len() - 1 } else { slots.len() };
    for &(at, value) in slots[..written].iter() {
        bytes::set64(out, file_of(at) as usize, value);
    }
    out.extend_from_slice(&link);
    times.write_ns = runner.now_ns().saturating_sub(t_write);

    // The identity of the content, then the signature over every byte before it.
    let t_uuid = runner.now_ns();
    let mut hasher = Hasher::new(UUID_DOMAIN);
    hasher.update(seed);
    hasher.update(&out[..]);
    let digest = hasher.finish().0;
    let mut uuid = [0u8; 16];
    uuid.copy_from_slice(&digest[..16]);
    out[uuid_at..uuid_at + 16].copy_from_slice(&uuid);
    times.uuid_ns = runner.now_ns().saturating_sub(t_uuid);

    let t_sign = runner.now_ns();
    sign::sign_par(out, identifier, text_size, true, runner);
    if late {
        let (at, value) = slots[slots.len() - 1];
        bytes::set64(out, file_of(at) as usize, value);
    }
    times.sign_ns = runner.now_ns().saturating_sub(t_sign);
    Ok(uuid)
}

/// The segments in load-command order with `__LINKEDIT` last, as the chained fixups count them.
fn segs_with_linkedit<'a>(segs: &[Seg], end: u64, alloc: Alloc<'a>) -> AVec<'a, Seg> {
    let mut all: AVec<'a, Seg> = Vec::with_capacity_in(segs.len() + 1, alloc);
    all.extend_from_slice(segs);
    all.push(Seg { name: "__LINKEDIT", vm: end, vm_size: 0, file: 0, file_size: 0, prot: VM_PROT_READ, flags: 0, fixups: false });
    all
}

#[cfg(test)]
mod par_tests {
    use core::fmt::Write as _;

    use super::*;
    use blaze_code::record::{CodeRecord, CodeView, Site, SiteKind, Space, Target};
    use blaze_code::unwind::{self, Action, Frame, Row as UnwindRow};
    use crate::input::{Data, DataPlace, DataWord, Entry, Function, Panic, Platform, ProgramIn, Tier};
    use crate::tests::ThreadExportRunner;
    use crate::{check, export_par};

    #[test]
    fn macho_write_native_par_is_byte_identical_across_worker_counts_with_fixups_eh_and_symtab() {
        let alloc = blaze_own::testing::heap().alloc();
        let main_sym = Symbol::of_name("main");
        let pers_sym = Symbol::of_name("personality");
        let ro_sym = Symbol::of_name("ro_table");
        let rw_sym = Symbol::of_name("rw_table");

        let mut records: AVec<'_, (Symbol, AVec<'static, u8>)> = Vec::new_in(alloc);
        let mut owned_names: AVec<'_, (Symbol, AString<'static>)> = Vec::new_in(alloc);

        // Personality (no frame)
        {
            let mut r = CodeRecord::new_in(alloc);
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            let mut enc = Vec::new_in(alloc);
            r.seal().unwrap().encode(&mut enc);
            records.push((pers_sym, enc));
            let mut name = AString::new_in(alloc);
            name.push_str("rust_eh_personality");
            owned_names.push((pers_sym, name));
        }

        // 700 functions (> STRTAB_CHUNK_SYMS = 512) with C imports, landing pads, NUL-containing
        // and duplicate symbol names to exercise every parallel path in `eh_out` and `macho`.
        let num_fns = 700usize;
        let mut sym_buf = AString::new_in(alloc);
        for idx in 0..num_fns {
            let sym = if idx == 0 {
                main_sym
            } else {
                sym_buf.clear();
                let _ = write!(sym_buf, "m_fn_{idx}");
                Symbol::of_name(sym_buf.as_str())
            };
            let mut r = CodeRecord::new_in(alloc);
            r.code.extend_from_slice(&0xA9BF_7BFDu32.to_le_bytes());
            r.code.extend_from_slice(&0x9100_03FDu32.to_le_bytes());
            let ext = r.outside(if idx % 2 == 0 { "puts" } else { "exit" });
            r.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
            r.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
            r.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes());
            r.sites.push(Site { at: 8, kind: SiteKind::Call, target: ext, addend: 0 });
            let imm = u32::try_from(idx & 0xFFFF).unwrap();
            r.code.extend_from_slice(&(0x5280_0000u32 | (imm << 5)).to_le_bytes());
            for _ in 0..6 {
                r.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
            }
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            if idx % 3 == 0 {
                unwind::fill(
                    &mut r,
                    Frame { x_pairs: 0b00101, d_pairs: 0b0001 },
                    &[UnwindRow { start: 24, len: 12, landing: 52, action: Action::Cleanup }],
                )
                .unwrap();
            } else {
                unwind::fill(&mut r, Frame::PLAIN, &[]).unwrap();
            }
            let mut enc = Vec::new_in(alloc);
            r.seal().unwrap().encode(&mut enc);
            records.push((sym, enc));
            let mut owned = AString::new_in(alloc);
            if idx % 17 == 0 {
                let _ = write!(owned, "crate::mod\0_fn_{idx}");
            } else {
                let _ = write!(owned, "crate::mod_fn_{idx}");
            }
            owned_names.push((sym, owned));
            if idx == 5 {
                // Duplicate symbol with lexicographically smaller name to verify deterministic dedup.
                let mut dup = AString::new_in(alloc);
                dup.push_str("aaa_canonical_name");
                owned_names.push((sym, dup));
            }
        }

        // Data items in BOTH `__DATA_CONST` (ReadOnly) and `__DATA` (Writable) with pointer fixups
        // across multiple 16 KiB pages so per-segment chained fixups run across multiple segments.
        let mut ro_bytes: AVec<'_, u8> = Vec::with_capacity_in(32 * 1024, alloc);
        ro_bytes.resize(32 * 1024, 0);
        let mut rw_bytes: AVec<'_, u8> = Vec::with_capacity_in(32 * 1024, alloc);
        rw_bytes.resize(32 * 1024, 0);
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

        let mut funcs: AVec<'_, Function<'_>> = Vec::with_capacity_in(records.len(), alloc);
        for (s, b) in records.iter() {
            funcs.push(Function { symbol: *s, record: CodeView::read(b.as_slice()).unwrap(), tier: Tier::Fast });
        }
        let mut sym_names: AVec<'_, (Symbol, &str)> = Vec::with_capacity_in(owned_names.len(), alloc);
        for (s, n) in owned_names.iter() {
            sym_names.push((*s, n.as_str()));
        }

        let prog = ProgramIn {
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
            symbol_names: &sym_names,
        };

        let mut seq_out = Vec::new_in(alloc);
        let (seq_exp, _) = export_par(&prog, Platform::MacosArm64, &mut seq_out, alloc, &SequentialExportRunner)
            .expect("sequential Mach-O export");
        check::macho(&seq_out).expect("sequential Mach-O validates");

        for workers in [2usize, 4, 8] {
            let mut par_out = Vec::new_in(alloc);
            let runner = ThreadExportRunner::new_forced(workers);
            let (par_exp, _) = export_par(&prog, Platform::MacosArm64, &mut par_out, alloc, &runner)
                .expect("parallel Mach-O export");
            assert_eq!(par_exp, seq_exp, "Mach-O Exported metadata mismatch at {workers} workers");
            assert_eq!(
                par_out.as_slice(),
                seq_out.as_slice(),
                "Mach-O bytes differ between sequential and {workers}-worker parallel write_native_par + eh_sections_with_par (Rule 25)"
            );
            check::macho(&par_out).expect("parallel Mach-O validates");
        }
    }
}
