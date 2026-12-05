//! `blaze export`'s one entry: a program's records in, one native executable's bytes out, and
//! what the command prints about it. Nothing is kept; the same input gives the same bytes on
//! every machine.

use core::fmt;

use blaze_code::image::ImageError;
use blaze_code::record::{CodeView, DecodeError, OWN_RELRO, PositionPart, PositionRow, SiteKind, Space, Symbol, Target};
use blaze_code::unwind;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::Hasher;
use blaze_native::Platform as NativePlatform;
use blaze_native::image::{FixTo as NativeFixTo, Region as NativeRegion, TlsReloc as NativeTlsReloc};
use blaze_own::{AString, AVec, Alloc, String, Vec};
use blaze_tier::record::{
    Declare, DeclaredKind, Declares, Emitted, FormError, MAGIC as RECORD_MAGIC, RecordView, Reloc,
    RelocKind, declare, encode, read as read_record, seal, seal_x86_64,
};

use crate::eh_out::{Outside, eh_room_with_par, eh_sections_with_par};
use crate::error::ExportError;
use crate::input::{
    DEFAULT_PRODUCER, Data, DataPlace, Entry, InitStatic, Panic, Platform, Profile, ProgramIn, RecordFunction,
    RecordsProgramIn, SectionStatic, Tier,
};
use crate::layout::{
    DeltaPlan, DeltaSlotRelocError, InitPlan, Laid, Member, PatchOutcome, PatchSkipReason, PatchedSlot,
    SlotExportContext, SlotTable, TlsPlan, hash_raw_record, hash_record_unwind, lay_out_with_tls_par,
    parse_link_section, record_has_lsda, relocate_delta_slot_bytes,
};
use crate::native_merge::{self, MergeError};
use crate::par::{ExportLinkTimes, ExportRunner, SequentialExportRunner};
use crate::start::{main_of, start, tls_init_only};
use crate::{elf, macho};

/// What a panic does in the exported file, said in its report. Unwind tables are written under
/// both strategies (eh_out.rs): std's backtraces walk them under `panic = "abort"` too.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Panics {
    /// The program can unwind by its profile; `functions` placed functions have unwind entries.
    Unwind { functions: u32 },
    /// The profile says `panic = "abort"`; `functions` have unwind entries, for backtraces.
    Abort { functions: u32 },
}

/// What one export wrote, for the command's report ([`Exported::report`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Exported {
    pub platform: Platform,
    /// The program's functions placed, folded ones included.
    pub functions: u32,
    /// Of them, those whose code an equal record placed earlier holds.
    pub folded: u32,
    pub fast: u32,
    pub optimized: u32,
    /// Start records the export made.
    pub made: u32,
    /// C names the loader binds.
    pub imports: u32,
    pub len: u64,
    /// `LC_UUID` or the GNU build id: a digest of the content and the profile's digest.
    pub identity: [u8; 16],
    pub profile: Option<[u8; 32]>,
    pub panics: Panics,
}

impl Exported {
    /// The lines `blaze export` prints, each ending in a newline. The tier line never claims a
    /// tier the records were not made at.
    pub fn report(&self, f: &mut impl fmt::Write) -> fmt::Result {
        match (self.fast, self.optimized) {
            (fast, 0) => writeln!(f, "exported at the fast tier: {fast} functions; the optimized tier is not built yet")?,
            (0, optimized) => writeln!(f, "exported at the optimized tier: {optimized} functions")?,
            (fast, optimized) => writeln!(
                f,
                "exported: {optimized} functions at the optimized tier, {fast} at the fast tier (the optimized tier is not built yet for those {fast})"
            )?,
        }
        if self.folded > 0 {
            writeln!(f, "folded: {} functions share an equal function's code", self.folded)?;
        }
        match self.panics {
            Panics::Unwind { functions } => writeln!(f, "panics: unwind tables for {functions} functions")?,
            Panics::Abort { functions } => {
                writeln!(f, "panics: abort (the profile's `panic = \"abort\"`); unwind tables for {functions} functions, for backtraces")?
            }
        }
        match self.profile {
            None => writeln!(f, "profile: none; functions in call-graph order from the entry")?,
            Some(digest) => {
                writeln!(f, "profile: {}; its hot functions first", blaze_hex::Hex(&digest[..6]))?;
            }
        }
        let form = match self.platform {
            Platform::MacosArm64 => "Mach-O for arm64 macOS, signed ad hoc",
            Platform::LinuxArm64 => "ELF for arm64 Linux",
            Platform::LinuxX86_64 => "ELF for x86_64 Linux",
        };
        writeln!(
            f,
            "wrote {} bytes ({form}), {} C names bound at start, identity {}",
            self.len,
            self.imports,
            blaze_hex::Hex(&self.identity)
        )
    }
}

fn v1_to_emitted<'a>(view: CodeView<'_>, copy_positions: bool, alloc: Alloc<'a>) -> Result<Emitted<'a>, FormError> {
    let rows = unwind::read(view).map_err(FormError::Unwind)?;
    let mut e = Emitted::new_in(alloc);
    e.code.extend_from_slice(view.code());
    e.relro.extend_from_slice(view.relro());
    e.code_align = view.code_align();
    e.relro_align = view.relro_align();
    for i in 0..view.traps() {
        e.traps.push(view.trap(i));
    }
    if copy_positions {
        for i in 0..view.positions() {
            e.position_slots.push(view.position(i));
        }
    }
    for i in 0..view.targets() {
        e.targets.push(view.target(i));
    }
    for i in 0..view.sites() {
        let site = view.site(i);
        let (page, off, target, addend) = match site.kind {
            SiteKind::Load | SiteKind::Call => (RelocKind::GotPage21, RelocKind::GotPageOff12, site.target, 0i64),
            SiteKind::Relro => (RelocKind::Page21, RelocKind::PageOff12 { scale: 0 }, OWN_RELRO, i64::from(site.addend)),
        };
        e.relocs.push(Reloc { at: site.at, in_relro: false, kind: page, target, addend });
        e.relocs.push(Reloc { at: site.at + 4, in_relro: false, kind: off, target, addend });
    }
    for i in 0..view.words() {
        e.words.push(view.word(i));
    }
    for i in 0..view.pads() {
        e.pads.push(view.pad(i));
    }
    e.unwind_frame = rows.frame();
    for i in 0..rows.rows() {
        e.unwind.push(rows.row(i));
    }
    for i in 0..view.targets() {
        let target = view.target(i);
        if !target.space.is_outside() {
            continue;
        }
        if e.names.iter().any(|&(s, _, _)| s == target.symbol) {
            continue;
        }
        let Some(name) = view.name(target.symbol) else {
            return Err(FormError::NameMissing { symbol: target.symbol });
        };
        let at = u32::try_from(e.text.len()).map_err(|_| FormError::TooLarge { what: "names' text" })?;
        let len = u32::try_from(name.len()).map_err(|_| FormError::TooLarge { what: "names' text" })?;
        e.text.extend_from_slice(name.as_bytes());
        e.names.push((target.symbol, at, len));
    }
    Ok(e)
}

/// Converts a sealed `bzcode09` [`CodeView`] into the unified `bzcode10` form, declared by `by`
/// and encoded into `out`. Temporary bridge kept until PR 2B deletes `CodeView` completely.
pub fn v1_to_v2<'a>(view: CodeView<'_>, by: &dyn Declares, out: &mut AVec<'a, u8>, alloc: Alloc<'a>) -> Result<(), FormError> {
    view.require_positionless("export").map_err(FormError::V1Record)?;
    let mut e = v1_to_emitted(view, true, alloc)?;
    declare(&mut e, by)?;
    let sealed = seal(e)?;
    encode(&sealed, out);
    Ok(())
}

/// Error from [`materialize_record_bytes`] when decoding or materializing a code record into a
/// canonical position-free `bzcode10` [`RecordView`].
#[derive(Debug)]
pub enum MaterializeRecordError<E> {
    DecodeV1(DecodeError),
    DecodeV2(FormError),
    Source { row: PositionRow, error: E },
    ZeroPosition { row: PositionRow },
    PositionOutOfBounds { at: u32 },
    Seal(FormError),
}

/// Outcome of [`materialize_record_bytes`]: zero-copy [`MaterializedRecord::Borrowed`] when the
/// input is already a position-free `bzcode10` record, or [`MaterializedRecord::Encoded`] when
/// canonical position-free `bzcode10` bytes were written into `out`.
pub enum MaterializedRecord<'a> {
    Borrowed(RecordView<'a>),
    Encoded,
}

fn patch_position_rows<E>(
    count: usize,
    row_at: impl Fn(usize) -> PositionRow,
    code: &mut [u8],
    relro: &mut [u8],
    source: &mut impl FnMut(u128, u32) -> Result<(u32, u32), E>,
) -> Result<(), MaterializeRecordError<E>> {
    let mut previous: Option<((u128, u32), (u32, u32))> = None;
    for i in 0..count {
        let row = row_at(i);
        let site = (row.item, row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            _ => {
                let answer = source(row.item, row.site)
                    .map_err(|error| MaterializeRecordError::Source { row, error })?;
                previous = Some((site, answer));
                answer
            }
        };
        let resolved = row.field.value(answer);
        if resolved == 0 {
            return Err(MaterializeRecordError::ZeroPosition { row });
        }
        let dst = match row.part {
            PositionPart::Code => &mut *code,
            PositionPart::Relro => &mut *relro,
        };
        let Ok(start) = usize::try_from(row.at) else {
            return Err(MaterializeRecordError::PositionOutOfBounds { at: row.at });
        };
        let Some(end) = start.checked_add(4) else {
            return Err(MaterializeRecordError::PositionOutOfBounds { at: row.at });
        };
        let Some(slot) = dst.get_mut(start..end) else {
            return Err(MaterializeRecordError::PositionOutOfBounds { at: row.at });
        };
        slot.copy_from_slice(&resolved.to_le_bytes());
    }
    Ok(())
}

/// Decodes `bytes` (native `bzcode10`, or temporary `bzcode09` store bridge until PR 2B) into a
/// canonical position-free `bzcode10` record.
///
/// - Native `bzcode10` with zero position slots returns [`MaterializedRecord::Borrowed`] with zero
///   copies and zero allocations.
/// - Native `bzcode10` with position slots resolves every slot via `source`, re-seals preserving
///   `FLAG_X86_64`, and encodes canonical `bzcode10` bytes into `out`.
/// - Legacy `bzcode09` resolves any position slots inline and encodes canonical `bzcode10` bytes
///   into `out` in a single pass.
pub fn materialize_record_bytes<'a, E>(
    bytes: &'a [u8],
    mut source: impl FnMut(u128, u32) -> Result<(u32, u32), E>,
    out: &mut AVec<'_, u8>,
    scratch: Alloc<'_>,
) -> Result<MaterializedRecord<'a>, MaterializeRecordError<E>> {
    if bytes.starts_with(&RECORD_MAGIC) {
        let view = read_record(bytes).map_err(MaterializeRecordError::DecodeV2)?;
        let pos_count = view.position_slots();
        if pos_count == 0 {
            return Ok(MaterializedRecord::Borrowed(view));
        }
        let mut e = view.to_emitted(scratch);
        patch_position_rows(
            pos_count,
            |i| view.position_slot(i),
            e.code.as_mut_slice(),
            e.relro.as_mut_slice(),
            &mut source,
        )?;
        e.position_slots.clear();
        let sealed = if view.is_x86_64() { seal_x86_64(e) } else { seal(e) }
            .map_err(MaterializeRecordError::Seal)?;
        out.clear();
        encode(&sealed, out);
        return Ok(MaterializedRecord::Encoded);
    }
    let view = CodeView::read(bytes).map_err(MaterializeRecordError::DecodeV1)?;
    let mut e = v1_to_emitted(view, false, scratch).map_err(MaterializeRecordError::Seal)?;
    let pos_count = view.positions();
    if pos_count > 0 {
        patch_position_rows(
            pos_count,
            |i| view.position(i),
            e.code.as_mut_slice(),
            e.relro.as_mut_slice(),
            &mut source,
        )?;
    }
    declare(&mut e, &BoundaryDeclares).map_err(MaterializeRecordError::Seal)?;
    let sealed = seal(e).map_err(MaterializeRecordError::Seal)?;
    out.clear();
    encode(&sealed, out);
    Ok(MaterializedRecord::Encoded)
}

/// Default declarer used by the temporary [`ProgramIn`] (`CodeView`) boundary adapter.
struct BoundaryDeclares;

impl Declares for BoundaryDeclares {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 0, name: b"fn" }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 0, name: &[] }),
            Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 0, name: b"vt" }),
            Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 0, name: &[] }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

fn convert_v1_record<'a>(symbol: Symbol, view: CodeView<'_>, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    if view.positions() != 0 {
        return Err(ImageError::UnresolvedPosition { symbol, row: view.position(0) }.into());
    }
    let mut out = Vec::new_in(alloc);
    v1_to_v2(view, &BoundaryDeclares, &mut out, alloc).map_err(|error| match error {
        FormError::Unwind(error) => ExportError::UnwindRows { symbol, error },
        other => ExportError::Record { symbol, error: other },
    })?;
    Ok(out)
}

/// Converts every legacy [`ProgramIn`] function from `CodeView` to `bzcode10` bytes, also
/// capturing the original `CodeView` raw digests when `capture_raw_digests` is true so `SlotTable`
/// stays compatible with `blaze-cli`'s `raw_record_digest(f.record.bytes())` check.
fn convert_program_functions<'a>(
    program: &ProgramIn<'_>,
    capture_raw_digests: bool,
    alloc: Alloc<'a>,
) -> Result<(AVec<'a, AVec<'a, u8>>, AVec<'a, [u8; 32]>), ExportError> {
    let mut encoded: AVec<'a, AVec<'a, u8>> = Vec::with_capacity_in(program.functions.len(), alloc);
    let mut raw_digests: AVec<'a, [u8; 32]> = Vec::with_capacity_in(if capture_raw_digests { program.functions.len() } else { 0 }, alloc);
    for f in program.functions {
        if capture_raw_digests {
            raw_digests.push(hash_raw_record(f.record.bytes()));
        }
        encoded.push(convert_v1_record(f.symbol, f.record, alloc)?);
    }
    Ok((encoded, raw_digests))
}

fn records_program_from_converted<'r>(
    program: &'r ProgramIn<'r>,
    functions: &'r [RecordFunction<'r>],
) -> RecordsProgramIn<'r> {
    RecordsProgramIn {
        name: program.name,
        functions,
        data: program.data,
        entry: program.entry,
        panic: program.panic,
        personality: program.personality,
        tls: program.tls,
        profile: program.profile,
        natives: program.natives,
        exports: program.exports,
        inits: program.inits,
        bootstrap_init: program.bootstrap_init,
        symbol_names: program.symbol_names,
        producer: program.producer,
    }
}

/// What a panic does in the file, with the count of functions given unwind entries.
fn panics_of(panic: Panic, functions: u32) -> Panics {
    match panic {
        Panic::Unwind => Panics::Unwind { functions },
        Panic::Abort => Panics::Abort { functions },
    }
}

/// Counts distinct custom Mach-O sections destined for `__DATA_CONST` vs `__DATA` so
/// `macho::plan_for_with_sections` reserves exact `section_64` header room ahead of layout.
fn count_macho_custom_sections(
    data: &[Data<'_>],
    sections: &[SectionStatic<'_>],
    alloc: Alloc<'_>,
) -> Result<(usize, usize), ExportError> {
    if sections.is_empty() {
        return Ok((0, 0));
    }
    let mut parsed: AVec<'_, (&str, &str, bool)> = Vec::with_capacity_in(sections.len(), alloc);
    for sec in sections {
        let (seg, name) = parse_link_section(Platform::MacosArm64, sec.section)
            .map_err(|why| ExportError::SectionBadDatum { symbol: sec.symbol, why })?;
        let writable = seg == "__DATA"
            || data
                .iter()
                .find(|d| d.target == Target { space: Space::Static, symbol: sec.symbol })
                .is_some_and(|d| d.place == DataPlace::Writable);
        if let Some(existing) = parsed.iter_mut().find(|e| e.0 == seg && e.1 == name) {
            existing.2 |= writable;
        } else {
            parsed.push((seg, name, writable));
        }
    }
    let mut n_const = 0usize;
    let mut n_data = 0usize;
    for &(_, _, writable) in parsed.iter() {
        if writable {
            n_data += 1;
        } else {
            n_const += 1;
        }
    }
    Ok((n_const, n_data))
}

/// Counts truly external bound imports after removing symbols resolved directly by the merged
/// native image (`native_direct`) or synthesized by the linker (`Laid::resolve_synthetic`).
fn count_bound_imports(
    laid: &Laid<'_, '_>,
    platform: Platform,
    is_dylib: bool,
    native_direct: &[(u32, u64)],
    native_imports: usize,
) -> usize {
    let mut kept = 0usize;
    for (k, imp) in laid.imports.iter().enumerate() {
        let k_u32 = u32::try_from(k).unwrap_or(u32::MAX);
        let in_native = native_direct.binary_search_by_key(&k_u32, |&(row, _)| row).is_ok();
        if !in_native && laid.resolve_synthetic(platform, is_dylib, imp.name).is_none() {
            kept += 1;
        }
    }
    kept.saturating_add(native_imports)
}

/// Exports `program` (`bzcode10` [`RecordView`] records) for `platform`: the file's bytes replace
/// `out`'s contents.
pub fn export_records<'a>(program: &RecordsProgramIn<'_>, platform: Platform, out: &mut AVec<'a, u8>, alloc: Alloc<'a>) -> Result<Exported, ExportError> {
    export_records_par(program, platform, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports `program` (`bzcode10`) for `platform` with custom `#[link_section]` statics (`sections`).
pub fn export_records_with_sections<'a>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_records_par_with_sections(program, sections, platform, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports `program` (`bzcode10`) for `platform` sequentially and returns a Mach-O [`SlotTable`]
/// when `platform == Platform::MacosArm64` (`None` on Linux).
pub fn export_records_with_slots<'a>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<(Exported, Option<SlotTable<'a>>), ExportError> {
    export_records_par_with_slots(program, platform, out, alloc, &SequentialExportRunner)
        .map(|(exported, _, slots)| (exported, slots))
}

/// Exports `program` (`bzcode10`) as a native shared library (`MH_DYLIB` on macOS arm64; `ET_DYN`
/// `.so` on Linux arm64 / x86-64).
pub fn export_records_dylib<'a>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_records_dylib_par(program, platform, exported_symbols, install_name, out, alloc, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// [`export_records_dylib`] with custom `#[link_section]` statics (`sections`).
pub fn export_records_dylib_with_sections<'a>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_records_dylib_par_with_sections(program, sections, platform, exported_symbols, install_name, out, alloc, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// Parallel unified `bzcode10` export using `runner` for unwind room sizing, fold hashing, text
/// copy + ARM64/x86-64 relocation & poll patching, unwind section emission, segment writes, and
/// Mach-O ad-hoc SHA-256 page signing. Output bytes are bit-for-bit deterministic regardless of
/// worker count (Rule 25).
pub fn export_records_par<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    export_records_par_inner(program, &[], platform, out, false, None, alloc, runner).map(|(exported, times, _)| (exported, times))
}

/// Parallel [`export_records_with_sections`].
pub fn export_records_par_with_sections<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    export_records_par_inner(program, sections, platform, out, false, None, alloc, runner).map(|(exported, times, _)| (exported, times))
}

/// Parallel [`export_records_par`] that also captures a canonical Mach-O [`SlotTable`] when
/// `platform == Platform::MacosArm64` (`None` on Linux) for subsequent incremental delta patching.
pub fn export_records_par_with_slots<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError> {
    export_records_par_inner(program, &[], platform, out, true, None, alloc, runner)
}

/// Exports `program` for `platform`: the file's bytes replace `out`'s contents.
/// Temporary `CodeView` boundary adapter routing into [`export_records_par`] until PR 2.
pub fn export<'a>(program: &ProgramIn<'_>, platform: Platform, out: &mut AVec<'a, u8>, alloc: Alloc<'a>) -> Result<Exported, ExportError> {
    export_par(program, platform, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports `program` for `platform` with custom `#[link_section]` statics (`sections`) laid out
/// contiguously and bracketed by ELF `__start_`/`__stop_` or Mach-O `section$start$`/`section$end$`.
pub fn export_with_sections<'a>(
    program: &ProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_par_with_sections(program, sections, platform, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports `program` for `platform` sequentially and returns a Mach-O [`SlotTable`] when
/// `platform == Platform::MacosArm64` (`None` on Linux) for subsequent incremental delta patching.
pub fn export_with_slots<'a>(
    program: &ProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<(Exported, Option<SlotTable<'a>>), ExportError> {
    export_par_with_slots(program, platform, out, alloc, &SequentialExportRunner)
        .map(|(exported, _, slots)| (exported, slots))
}

/// Exports `program` as a native shared library (`MH_DYLIB` on macOS arm64, ad-hoc signed;
/// `ET_DYN` `.so` on Linux arm64) exporting `exported_symbols` (each `(c_name, Symbol)`).
pub fn export_dylib<'a>(
    program: &ProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_dylib_par(program, platform, exported_symbols, install_name, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// [`export_dylib`] with custom `#[link_section]` statics (`sections`).
pub fn export_dylib_with_sections<'a>(
    program: &ProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_dylib_par_with_sections(program, sections, platform, exported_symbols, install_name, out, alloc, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// Parallel [`export`] routing legacy `CodeView` inputs through the unified `bzcode10` pipeline.
pub fn export_par<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    export_par_with_sections(program, &[], platform, out, alloc, runner)
}

/// Parallel [`export_with_sections`].
pub fn export_par_with_sections<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    let (encoded, _) = convert_program_functions(program, false, alloc)?;
    let mut funcs: AVec<'_, RecordFunction<'_>> = Vec::with_capacity_in(encoded.len(), alloc);
    for (f, bytes) in program.functions.iter().zip(encoded.iter()) {
        let record = read_record(bytes.as_slice()).map_err(|error| ExportError::Record { symbol: f.symbol, error })?;
        funcs.push(RecordFunction { symbol: f.symbol, record, tier: f.tier });
    }
    let rec_prog = records_program_from_converted(program, funcs.as_slice());
    export_records_par_inner(&rec_prog, sections, platform, out, false, None, alloc, runner).map(|(exported, times, _)| (exported, times))
}

/// Parallel [`export_par`] that also captures a canonical Mach-O [`SlotTable`] when
/// `platform == Platform::MacosArm64` (`None` on Linux) so subsequent incremental rebuilds can
/// invoke [`export_par_macho_delta`].
pub fn export_par_with_slots<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError> {
    let (encoded, raw_digests) = convert_program_functions(program, true, alloc)?;
    let mut funcs: AVec<'_, RecordFunction<'_>> = Vec::with_capacity_in(encoded.len(), alloc);
    for (f, bytes) in program.functions.iter().zip(encoded.iter()) {
        let record = read_record(bytes.as_slice()).map_err(|error| ExportError::Record { symbol: f.symbol, error })?;
        funcs.push(RecordFunction { symbol: f.symbol, record, tier: f.tier });
    }
    let rec_prog = records_program_from_converted(program, funcs.as_slice());
    export_records_par_inner(&rec_prog, &[], platform, out, true, Some(raw_digests.as_slice()), alloc, runner)
}

#[allow(clippy::too_many_arguments)]
fn export_records_par_inner<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut AVec<'a, u8>,
    capture_slots: bool,
    raw_record_digests: Option<&[[u8; 32]]>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError> {
    let mut times = ExportLinkTimes::default();
    let producer = program.producer.unwrap_or(DEFAULT_PRODUCER);
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" });
    }
    let has = |symbol: Symbol| program.functions.iter().any(|f| f.symbol == symbol);
    let main = main_of(program.entry);
    if !matches!(program.entry, Entry::Hosted { .. }) && !has(main) {
        return Err(ExportError::NoEntry { symbol: main });
    }
    if let Entry::LangStart { lang_start, .. } = program.entry
        && !has(lang_start)
    {
        return Err(ExportError::NoEntry { symbol: lang_start });
    }
    if let Some(tls) = program.tls
        && !has(tls.ender)
    {
        return Err(ExportError::TlsEnderNotPlaced { ender: tls.ender });
    }
    if let Some(symbol) = program.bootstrap_init
        && !has(symbol)
    {
        return Err(ExportError::BootstrapInitNotPlaced { symbol });
    }
    let start = start(program.entry, program.tls, platform, alloc)?;
    let mut members: AVec<'_, Member<'_>> = Vec::with_capacity_in(program.functions.len() + start.records.len(), alloc);
    for f in program.functions {
        members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
    }
    for (symbol, record) in start.views() {
        members.push(Member { symbol, record, tier: None });
    }
    // The native image (native_merge.rs): its libraries first, as header / `.dynamic` room depends on them.
    let natives = match (program.natives, platform) {
        (None, _) => None,
        (Some(image), Platform::MacosArm64) => {
            if image.platform != NativePlatform::MacosArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxArm64) => {
            if image.platform != NativePlatform::LinuxArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxX86_64) => {
            if image.platform != NativePlatform::LinuxX86_64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
    };
    let (plan, initial_root, native_tail_len, ver_tail) = match platform {
        Platform::MacosArm64 => {
            let (extra_const, extra_data) = count_macho_custom_sections(program.data, sections, alloc)?;
            let ver_tail = u64::try_from(producer.len().saturating_add(1))
                .map_err(|_| ExportError::TooLarge { what: "__TEXT,__blaze_ver", len: u64::MAX })?;
            (
                macho::plan_for_with_sections(natives.as_ref().map(|(_, libraries)| &libraries[..]), extra_const, extra_data),
                0u64,
                0u64,
                ver_tail,
            )
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            let libs = natives.as_ref().map(|(_, libraries)| &libraries[..]);
            let native_inits_len = natives.as_ref().and_then(|(image, _)| image.region(NativeRegion::Inits)).map_or(0, |r| r.len);
            let has_rust_inits = program.bootstrap_init.is_some() || !program.inits.is_empty();
            let has_inits = has_rust_inits || native_inits_len > 0;
            let native_tail_len = if has_rust_inits { native_inits_len } else { 0 };
            let root_off = elf::tls_root_offset_for(arch, natives.as_ref().map(|(image, _)| *image)).map_err(ExportError::Native)?;
            (elf::plan_for_arch(arch, libs, has_inits), root_off | blaze_code::tls::ROOT_OWN, native_tail_len, 0u64)
        }
    };
    let tls_plan = program.tls.map(|t| TlsPlan { descriptor: t.descriptor, initial_root });
    let init_plan = InitPlan {
        tls_init_fn: start.tls_init,
        bootstrap_init_fn: program.bootstrap_init,
        statics: program.inits,
        native_tail_len,
        platform,
        sections,
    };
    let t_eh_room = runner.now_ns();
    let room = eh_room_with_par(&members, program.personality, platform, program.natives, alloc, runner)?;
    times.eh_room_ns = runner.now_ns().saturating_sub(t_eh_room);
    let laid = lay_out_with_tls_par(
        &members,
        program.data,
        start.entry,
        program.profile,
        plan,
        room.saturating_add(ver_tail),
        tls_plan,
        init_plan,
        platform.is_x86_64(),
        alloc,
        runner,
        &mut times,
    )?;
    let seed = program.profile.map_or([0u8; 32], |p| p.digest);
    let (eh, identity, bound, slots) = match platform {
        Platform::MacosArm64 => {
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let identity = macho::write_native_with_producer_par(
                &laid,
                &eh,
                merged.as_ref(),
                program.symbol_names,
                program.name,
                producer,
                &seed,
                out,
                alloc,
                runner,
                &mut times,
            )?;
            let bound = count_bound_imports(
                &laid,
                Platform::MacosArm64,
                false,
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                merged.as_ref().map_or(0, |m| m.imports()),
            );
            let slots = if capture_slots {
                let aux_digest = macho::macho_aux_digest(&eh, program.symbol_names, program.name, alloc);
                let inputs_digest = records_delta_inputs_digest(program, alloc);
                let mut tls_symbols: AVec<'_, Symbol> = Vec::new_in(alloc);
                for datum in program.data {
                    if datum.target.space == Space::Tls {
                        tls_symbols.push(datum.target.symbol);
                    }
                }
                tls_symbols.sort_unstable();
                tls_symbols.dedup();
                let tls_indices_at = if tls_symbols.is_empty() {
                    0u64
                } else {
                    let got_bytes = u64::try_from(laid.imports.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(8);
                    let inits_bytes = laid.inits.map_or(0, |(_, len)| len);
                    let post_tables = laid.got_at.saturating_add(got_bytes).saturating_add(inits_bytes);
                    post_tables.saturating_add(15) & !15u64
                };
                let bound_u32 = u32::try_from(bound)
                    .map_err(|_| ExportError::TooLarge { what: "bound import count", len: u64::MAX })?;
                let ctx = SlotExportContext {
                    aux_digest,
                    inputs_digest,
                    uuid_seed: seed,
                    binary_uuid: identity,
                    bound_imports: bound_u32,
                    eh_functions: eh.functions,
                    tls_indices_at,
                    tls_symbols: tls_symbols.as_slice(),
                    raw_record_digests,
                };
                Some(SlotTable::from_laid_with_context(&laid, &members, &ctx, alloc)?)
            } else {
                None
            };
            (eh, identity, bound, slots)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge_elf(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let identity = elf::write_native_with_producer_for_par(arch, &laid, &eh, merged.as_ref(), producer, &seed, out, alloc, runner, &mut times)?;
            let bound = count_bound_imports(
                &laid,
                platform,
                false,
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                merged.as_ref().map_or(0, |m| m.imports()),
            );
            (eh, identity, bound, None)
        }
    };
    let exported = summarize_exported(program.panic, program.profile, platform, &laid, eh.functions, bound, out.len(), identity)?;
    Ok((exported, times, slots))
}

/// Exports `program` (`bzcode10`) as a native shared library (`MH_DYLIB` on macOS arm64, ad-hoc
/// signed; `ET_DYN` `.so` on Linux arm64 / x86-64) exporting `exported_symbols`.
pub fn export_records_dylib_par<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    export_records_dylib_par_with_sections(program, &[], platform, exported_symbols, install_name, out, alloc, runner)
}

/// Exports `program` as a native shared library (temporary `CodeView` boundary adapter routing
/// into [`export_records_dylib_par`] until PR 2).
pub fn export_dylib_par<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    export_dylib_par_with_sections(program, &[], platform, exported_symbols, install_name, out, alloc, runner)
}

/// Parallel [`export_dylib_with_sections`] (temporary `CodeView` boundary adapter).
#[allow(clippy::too_many_arguments)]
pub fn export_dylib_par_with_sections<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    let (encoded, _) = convert_program_functions(program, false, alloc)?;
    let mut funcs: AVec<'_, RecordFunction<'_>> = Vec::with_capacity_in(encoded.len(), alloc);
    for (f, bytes) in program.functions.iter().zip(encoded.iter()) {
        let record = read_record(bytes.as_slice()).map_err(|error| ExportError::Record { symbol: f.symbol, error })?;
        funcs.push(RecordFunction { symbol: f.symbol, record, tier: f.tier });
    }
    let rec_prog = records_program_from_converted(program, funcs.as_slice());
    export_records_dylib_par_with_sections(&rec_prog, sections, platform, exported_symbols, install_name, out, alloc, runner)
}

/// Parallel [`export_records_dylib_with_sections`].
#[allow(clippy::too_many_arguments)]
pub fn export_records_dylib_par_with_sections<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    let mut times = ExportLinkTimes::default();
    if install_name.is_empty() || install_name.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "dylib install_name" });
    }
    let producer = program.producer.unwrap_or(DEFAULT_PRODUCER);
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" });
    }
    for &(name, _) in exported_symbols {
        if name.is_empty() || name.as_bytes().contains(&0) {
            return Err(ExportError::InvalidExportName { what: "dylib exported symbol name" });
        }
    }
    let has = |symbol: Symbol| program.functions.iter().any(|f| f.symbol == symbol);
    if let Some(tls) = program.tls
        && !has(tls.ender)
    {
        return Err(ExportError::TlsEnderNotPlaced { ender: tls.ender });
    }
    let tls_init_rec = match program.tls {
        Some(tls) => Some(tls_init_only(tls, platform, alloc)?),
        None => None,
    };
    let tls_init_sym = tls_init_rec.as_ref().map(|(sym, _)| *sym);
    let layout_entry = exported_symbols
        .iter()
        .find_map(|&(_, sym)| has(sym).then_some(sym))
        .or_else(|| {
            let m = main_of(program.entry);
            has(m).then_some(m)
        })
        .or_else(|| program.functions.first().map(|f| f.symbol))
        .or(tls_init_sym)
        .ok_or(ExportError::NoEntry { symbol: main_of(program.entry) })?;

    let mut members: AVec<'_, Member<'_>> = Vec::with_capacity_in(program.functions.len() + usize::from(tls_init_rec.is_some()), alloc);
    for f in program.functions {
        members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
    }
    if let Some((sym, bytes)) = tls_init_rec.as_ref() {
        let view = read_record(bytes.as_slice()).map_err(|error| ExportError::Record { symbol: *sym, error })?;
        members.push(Member { symbol: *sym, record: view, tier: None });
    }

    let natives = match (program.natives, platform) {
        (None, _) => None,
        (Some(image), Platform::MacosArm64) => {
            if image.platform != NativePlatform::MacosArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxArm64) => {
            if image.platform != NativePlatform::LinuxArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxX86_64) => {
            if image.platform != NativePlatform::LinuxX86_64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
    };
    let (plan, initial_root, native_tail_len, ver_tail) = match platform {
        Platform::MacosArm64 => {
            let (extra_const, extra_data) = count_macho_custom_sections(program.data, sections, alloc)?;
            let ver_tail = u64::try_from(producer.len().saturating_add(1))
                .map_err(|_| ExportError::TooLarge { what: "__TEXT,__blaze_ver", len: u64::MAX })?;
            (
                macho::plan_for_dylib_with_sections(install_name, natives.as_ref().map(|(_, libraries)| &libraries[..]), extra_const, extra_data),
                0u64,
                0u64,
                ver_tail,
            )
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            let libs = natives.as_ref().map(|(_, libraries)| &libraries[..]);
            let native_inits_len = natives.as_ref().and_then(|(image, _)| image.region(NativeRegion::Inits)).map_or(0, |r| r.len);
            let has_rust_inits = !program.inits.is_empty() || tls_init_sym.is_some();
            let has_inits = has_rust_inits || native_inits_len > 0;
            let native_tail_len = if has_rust_inits { native_inits_len } else { 0 };
            let root_off = elf::tls_root_offset_for(arch, natives.as_ref().map(|(image, _)| *image)).map_err(ExportError::Native)?;
            (elf::plan_for_arch(arch, libs, has_inits), root_off | blaze_code::tls::ROOT_OWN, native_tail_len, 0u64)
        }
    };
    let tls_plan = program.tls.map(|t| TlsPlan { descriptor: t.descriptor, initial_root });
    let init_plan = InitPlan {
        tls_init_fn: tls_init_sym,
        bootstrap_init_fn: program.bootstrap_init,
        statics: program.inits,
        native_tail_len,
        platform,
        sections,
    };
    let t_eh_room = runner.now_ns();
    let room = eh_room_with_par(&members, program.personality, platform, program.natives, alloc, runner)?;
    times.eh_room_ns = runner.now_ns().saturating_sub(t_eh_room);
    let laid = lay_out_with_tls_par(
        &members,
        program.data,
        layout_entry,
        program.profile,
        plan,
        room.saturating_add(ver_tail),
        tls_plan,
        init_plan,
        platform.is_x86_64(),
        alloc,
        runner,
        &mut times,
    )?;

    // Resolve every requested `(c_name, Symbol)` to its placed function or static/vtable address.
    let mut fn_homes: Map<Symbol, Option<u64>, FixedState, Alloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(exported_symbols.len()) });
    for &(_, sym) in exported_symbols {
        fn_homes.insert(sym, None);
    }
    if !exported_symbols.is_empty() {
        for p in laid.placed.iter() {
            if let Some(slot) = fn_homes.get_mut(&p.symbol) {
                *slot = Some(p.at);
            }
        }
    }
    let mut resolved: AVec<'_, (&str, u64, bool)> = Vec::with_capacity_in(exported_symbols.len(), alloc);
    for &(c_name, sym) in exported_symbols {
        if let Some(Some(at)) = fn_homes.get(&sym).copied() {
            resolved.push((c_name, at, true));
        } else if let Some(at) = laid
            .data_home(Target { space: Space::Static, symbol: sym })
            .or_else(|| laid.data_home(Target { space: Space::Vtable, symbol: sym }))
        {
            resolved.push((c_name, at, false));
        } else {
            return Err(ExportError::ExportNotPlaced { symbol: sym });
        }
    }
    resolved.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for pair in resolved.windows(2) {
        if let (Some(a), Some(b)) = (pair.first(), pair.get(1))
            && a.0 == b.0
        {
            return Err(ExportError::InvalidExportName { what: "duplicate dylib exported symbol name" });
        }
    }

    let seed = program.profile.map_or([0u8; 32], |p| p.digest);
    let identifier = if program.name.is_empty() { install_name } else { program.name };
    let (eh, identity, bound) = match platform {
        Platform::MacosArm64 => {
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            // macOS C ABI: Apple's `dlsym(handle, c_name)` always prepends `_` when searching
            // `LC_DYLD_EXPORTS_TRIE`, so every exported C symbol name gets a single leading `_`.
            let mut prefixed_names: AVec<'_, AString<'a>> = Vec::with_capacity_in(resolved.len(), alloc);
            for &(c_name, _, _) in resolved.iter() {
                let mut s: AString<'a> = String::with_capacity_in(c_name.len().saturating_add(1), alloc);
                s.push('_');
                s.push_str(c_name);
                prefixed_names.push(s);
            }
            let mut macho_exports: AVec<'_, macho::DylibExport<'_>> = Vec::with_capacity_in(resolved.len(), alloc);
            for (name, &(_, at, _)) in prefixed_names.iter().zip(resolved.iter()) {
                macho_exports.push(macho::DylibExport { name: name.as_bytes(), at });
            }
            let identity = macho::write_dylib_par(
                &laid,
                &eh,
                merged.as_ref(),
                program.symbol_names,
                identifier,
                install_name,
                &macho_exports,
                producer,
                &seed,
                out,
                alloc,
                runner,
                &mut times,
            )?;
            let bound = count_bound_imports(
                &laid,
                Platform::MacosArm64,
                true,
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                merged.as_ref().map_or(0, |m| m.imports()),
            );
            (eh, identity, bound)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge_elf(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let mut elf_exports: AVec<'_, elf::ElfExport<'_>> = Vec::with_capacity_in(resolved.len(), alloc);
            for &(name, at, is_func) in resolved.iter() {
                elf_exports.push(elf::ElfExport { name, at, is_func });
            }
            let identity = elf::write_dylib_for_par(
                arch,
                &laid,
                &eh,
                merged.as_ref(),
                install_name,
                &elf_exports,
                producer,
                &seed,
                out,
                alloc,
                runner,
                &mut times,
            )?;
            let bound = count_bound_imports(
                &laid,
                platform,
                true,
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                merged.as_ref().map_or(0, |m| m.imports()),
            );
            (eh, identity, bound)
        }
    };
    let exported = summarize_exported(program.panic, program.profile, platform, &laid, eh.functions, bound, out.len(), identity)?;
    Ok((exported, times))
}

#[allow(clippy::too_many_arguments)]
fn summarize_exported(
    panic: Panic,
    profile: Option<Profile<'_>>,
    platform: Platform,
    laid: &crate::layout::Laid<'_, '_>,
    eh_functions: u32,
    bound: usize,
    out_len: usize,
    identity: [u8; 16],
) -> Result<Exported, ExportError> {
    let panics = panics_of(panic, eh_functions);
    let (mut functions, mut folded, mut fast, mut optimized, mut made) = (0u32, 0u32, 0u32, 0u32, 0u32);
    for p in laid.placed.iter() {
        match p.tier {
            None => made += 1,
            Some(tier) => {
                functions += 1;
                folded += u32::from(p.folded);
                match tier {
                    Tier::Fast => fast += 1,
                    Tier::Optimized => optimized += 1,
                }
            }
        }
    }
    let imports = u32::try_from(bound).map_err(|_| ExportError::TooLarge { what: "bound import count", len: u64::MAX })?;
    let len = u64::try_from(out_len).map_err(|_| ExportError::TooLarge { what: "output length", len: u64::MAX })?;
    Ok(Exported {
        platform,
        functions,
        folded,
        fast,
        optimized,
        made,
        imports,
        len,
        identity,
        profile: profile.map(|p| p.digest),
        panics,
    })
}

#[inline]
fn le_u16(bytes: &[u8], at: usize) -> Option<u16> {
    let end = at.checked_add(2)?;
    let arr = <[u8; 2]>::try_from(bytes.get(at..end)?).ok()?;
    Some(u16::from_le_bytes(arr))
}

#[inline]
fn le_u32(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    let arr = <[u8; 4]>::try_from(bytes.get(at..end)?).ok()?;
    Some(u32::from_le_bytes(arr))
}

#[inline]
fn le_u64(bytes: &[u8], at: usize) -> Option<u64> {
    let end = at.checked_add(8)?;
    let arr = <[u8; 8]>::try_from(bytes.get(at..end)?).ok()?;
    Some(u64::from_le_bytes(arr))
}

#[inline]
fn macho_name16_eq(field: &[u8], expected: &[u8]) -> bool {
    if field.len() != 16 || expected.len() > 16 {
        return false;
    }
    let (Some(head), Some(tail)) = (field.get(..expected.len()), field.get(expected.len()..)) else {
        return false;
    };
    head == expected && tail.iter().all(|&b| b == 0)
}

/// Reads back the compiler provenance stamp embedded by `blaze-export` from any Mach-O
/// (`__TEXT,__blaze_ver`, executable or dylib) or ELF (`.comment`, executable or shared object)
/// image. Returns `None` if `bytes` is not a recognized image or carries no valid UTF-8 stamp.
pub fn read_producer(bytes: &[u8]) -> Option<&str> {
    if le_u32(bytes, 0) == Some(macho::MH_MAGIC_64) {
        let ncmds = usize::try_from(le_u32(bytes, 16)?).ok()?;
        let sizeofcmds = usize::try_from(le_u32(bytes, 20)?).ok()?;
        let cmds_end = 32usize.checked_add(sizeofcmds)?;
        if cmds_end > bytes.len() {
            return None;
        }
        let mut at = 32usize;
        for _ in 0..ncmds {
            let cmd = le_u32(bytes, at)?;
            let cmdsize = usize::try_from(le_u32(bytes, at.checked_add(4)?)?).ok()?;
            let next = at.checked_add(cmdsize)?;
            if cmdsize < 8 || !cmdsize.is_multiple_of(8) || next > cmds_end {
                return None;
            }
            if cmd == macho::LC_SEGMENT_64 && cmdsize >= 72 {
                let seg_name = bytes.get(at.checked_add(8)?..at.checked_add(24)?)?;
                if macho_name16_eq(seg_name, b"__TEXT") {
                    let nsects = usize::try_from(le_u32(bytes, at.checked_add(64)?)?).ok()?;
                    let expected_size = 72usize.checked_add(nsects.checked_mul(80)?)?;
                    if cmdsize != expected_size {
                        return None;
                    }
                    for k in 0..nsects {
                        let s = at.checked_add(72)?.checked_add(k.checked_mul(80)?)?;
                        let sect_name = bytes.get(s..s.checked_add(16)?)?;
                        if macho_name16_eq(sect_name, macho::BLAZE_VER_SECTION.as_bytes()) {
                            let size = usize::try_from(le_u64(bytes, s.checked_add(40)?)?).ok()?;
                            let offset = usize::try_from(le_u32(bytes, s.checked_add(48)?)?).ok()?;
                            let end = offset.checked_add(size)?;
                            let raw = bytes.get(offset..end)?;
                            let nul = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                            return core::str::from_utf8(raw.get(..nul)?).ok();
                        }
                    }
                }
            }
            at = next;
        }
        return None;
    }

    if bytes.get(..6) == Some(&[0x7F, b'E', b'L', b'F', 2, 1][..]) {
        let shoff = usize::try_from(le_u64(bytes, 40)?).ok()?;
        let shentsize = usize::from(le_u16(bytes, 58)?);
        let shnum = usize::from(le_u16(bytes, 60)?);
        let shstrndx = usize::from(le_u16(bytes, 62)?);
        if shoff == 0 || shentsize < 64 || shnum == 0 || shstrndx >= shnum {
            return None;
        }
        let shstr_hdr = shoff.checked_add(shstrndx.checked_mul(shentsize)?)?;
        let shstr_off = usize::try_from(le_u64(bytes, shstr_hdr.checked_add(24)?)?).ok()?;
        let shstr_size = usize::try_from(le_u64(bytes, shstr_hdr.checked_add(32)?)?).ok()?;
        let shstrtab = bytes.get(shstr_off..shstr_off.checked_add(shstr_size)?)?;
        for k in 0..shnum {
            let hdr = shoff.checked_add(k.checked_mul(shentsize)?)?;
            let name_off = usize::try_from(le_u32(bytes, hdr)?).ok()?;
            let tail = shstrtab.get(name_off..)?;
            let name_len = tail.iter().position(|&b| b == 0)?;
            if tail.get(..name_len) == Some(b".comment".as_slice()) {
                let off = usize::try_from(le_u64(bytes, hdr.checked_add(24)?)?).ok()?;
                let size = usize::try_from(le_u64(bytes, hdr.checked_add(32)?)?).ok()?;
                let raw = bytes.get(off..off.checked_add(size)?)?;
                let nul = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                return core::str::from_utf8(raw.get(..nul)?).ok();
            }
        }
    }
    None
}

/// Reads the 16-byte `LC_UUID` from a 64-bit Mach-O binary (`MH_MAGIC_64`), returning `None` if
/// `bytes` is malformed or lacks a valid `LC_UUID` load command.
pub fn read_macho_uuid(bytes: &[u8]) -> Option<[u8; 16]> {
    if le_u32(bytes, 0) != Some(macho::MH_MAGIC_64) {
        return None;
    }
    let ncmds = usize::try_from(le_u32(bytes, 16)?).ok()?;
    let sizeofcmds = usize::try_from(le_u32(bytes, 20)?).ok()?;
    let cmds_end = 32usize.checked_add(sizeofcmds)?;
    if cmds_end > bytes.len() {
        return None;
    }
    let mut at = 32usize;
    for _ in 0..ncmds {
        let cmd = le_u32(bytes, at)?;
        let cmdsize = usize::try_from(le_u32(bytes, at.checked_add(4)?)?).ok()?;
        let next = at.checked_add(cmdsize)?;
        if cmdsize < 8 || !cmdsize.is_multiple_of(8) || next > cmds_end {
            return None;
        }
        if cmd == macho::LC_UUID && cmdsize == 24 {
            let start = at.checked_add(8)?;
            let end = start.checked_add(16)?;
            return <[u8; 16]>::try_from(bytes.get(start..end)?).ok();
        }
        at = next;
    }
    None
}

const DELTA_INPUTS_DOMAIN: &str = "blaze-export delta program inputs 1";

fn space_tag(space: Space) -> u8 {
    match space {
        Space::Func => 0,
        Space::Static => 1,
        Space::Vtable => 2,
        Space::Tls => 3,
        Space::Outside => 4,
        Space::WeakOutside => 5,
    }
}

fn native_region_tag(region: NativeRegion) -> u8 {
    match region {
        NativeRegion::Text => 0,
        NativeRegion::Const => 1,
        NativeRegion::EhFrame => 2,
        NativeRegion::UnwindInfo => 3,
        NativeRegion::Got => 4,
        NativeRegion::Data => 5,
        NativeRegion::Words => 6,
        NativeRegion::Inits => 7,
        NativeRegion::ThreadVars => 8,
        NativeRegion::ThreadData => 9,
        NativeRegion::ThreadZero => 10,
        NativeRegion::Zero => 11,
    }
}

/// Deterministic BLAKE3 digest of a raw `CodeView::bytes()` record for `O(1)` delta diffing
/// against a persisted [`SlotTable`].
pub fn raw_record_digest(bytes: &[u8]) -> [u8; 32] {
    hash_raw_record(bytes)
}

/// Computes a deterministic, order-independent BLAKE3 digest over every non-function-body input of
/// `program` (name, producer, entry, panic, personality, TLS runtime, profile, native image, C
/// exports, init statics, symbol names, and all statics/vtables/TLS templates). Any mismatch
/// against [`SlotTable::inputs_digest`] requires a full link.
pub fn program_delta_inputs_digest(program: &ProgramIn<'_>, alloc: Alloc<'_>) -> [u8; 32] {
    let rec_prog = records_program_from_converted(program, &[]);
    records_delta_inputs_digest(&rec_prog, alloc)
}

/// Computes the deterministic non-function-body inputs digest for a unified [`RecordsProgramIn`].
pub fn records_delta_inputs_digest(program: &RecordsProgramIn<'_>, alloc: Alloc<'_>) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_INPUTS_DOMAIN);
    let producer = program.producer.unwrap_or(DEFAULT_PRODUCER);
    h.update(&u64::try_from(program.name.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(program.name.as_bytes());
    h.update(&u64::try_from(producer.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(producer.as_bytes());

    match program.entry {
        Entry::RustMain { main } => {
            h.update(&[0]);
            h.update(&main.0);
        }
        Entry::CMain { main } => {
            h.update(&[1]);
            h.update(&main.0);
        }
        Entry::LangStart { lang_start, main } => {
            h.update(&[2]);
            h.update(&lang_start.0);
            h.update(&main.0);
        }
        Entry::Hosted { start } => {
            h.update(&[3]);
            h.update(&start.0);
        }
    }

    match program.panic {
        Panic::Unwind => { h.update(&[0]); }
        Panic::Abort => { h.update(&[1]); }
    }

    match program.personality {
        None => { h.update(&[0]); }
        Some(sym) => {
            h.update(&[1]);
            h.update(&sym.0);
        }
    }

    match program.tls {
        None => { h.update(&[0]); }
        Some(tls) => {
            h.update(&[1]);
            h.update(&tls.descriptor.0);
            h.update(&tls.ender.0);
        }
    }

    match program.profile {
        None => { h.update(&[0]); }
        Some(prof) => {
            h.update(&[1]);
            h.update(&prof.digest);
            h.update(&u64::try_from(prof.hot.len()).unwrap_or(u64::MAX).to_le_bytes());
            for sym in prof.hot {
                h.update(&sym.0);
            }
        }
    }

    match program.natives {
        None => { h.update(&[0]); }
        Some(img) => {
            h.update(&[1]);
            match img.platform {
                NativePlatform::MacosArm64 => { h.update(&[0]); }
                NativePlatform::LinuxArm64 => { h.update(&[1]); }
                NativePlatform::LinuxX86_64 => { h.update(&[2]); }
            }
            h.update(&img.file_start.to_le_bytes());
            h.update(&img.end.to_le_bytes());
            h.update(&img.inits.to_le_bytes());
            h.update(&img.descriptor_at.to_le_bytes());
            h.update(&u64::try_from(img.bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
            h.update(img.bytes.as_slice());
            h.update(&u64::try_from(img.regions.len()).unwrap_or(u64::MAX).to_le_bytes());
            for r in img.regions.iter() {
                h.update(&[native_region_tag(r.region), r.align_log2]);
                h.update(&r.at.to_le_bytes());
                h.update(&r.len.to_le_bytes());
            }
            h.update(&u64::try_from(img.fixups.len()).unwrap_or(u64::MAX).to_le_bytes());
            for f in img.fixups.iter() {
                h.update(&f.at.to_le_bytes());
                match f.to {
                    NativeFixTo::Rebase { address, high8 } => {
                        h.update(&[0, high8]);
                        h.update(&address.get().to_le_bytes());
                    }
                    NativeFixTo::Import { index, addend } => {
                        h.update(&[1]);
                        h.update(&index.to_le_bytes());
                        h.update(&addend.to_le_bytes());
                    }
                    NativeFixTo::Word { index } => {
                        h.update(&[2]);
                        h.update(&index.to_le_bytes());
                    }
                    NativeFixTo::DsoHandle => {
                        h.update(&[3]);
                    }
                }
            }
            h.update(&u64::try_from(img.tls.len()).unwrap_or(u64::MAX).to_le_bytes());
            for t in img.tls.iter() {
                match *t {
                    NativeTlsReloc::Desc { got_at, offset } => {
                        h.update(&[0]);
                        h.update(&got_at.to_le_bytes());
                        h.update(&offset.to_le_bytes());
                    }
                    NativeTlsReloc::TpRel { got_at, offset } => {
                        h.update(&[1]);
                        h.update(&got_at.to_le_bytes());
                        h.update(&offset.to_le_bytes());
                    }
                }
            }
            h.update(&u64::try_from(img.imports.len()).unwrap_or(u64::MAX).to_le_bytes());
            for imp in img.imports.iter() {
                h.update(&u64::try_from(imp.name.len()).unwrap_or(u64::MAX).to_le_bytes());
                h.update(imp.name);
                h.update(&[u8::from(imp.weak)]);
            }
            h.update(&u64::try_from(img.exports.len()).unwrap_or(u64::MAX).to_le_bytes());
            for &(name, at) in img.exports.iter() {
                h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
                h.update(name);
                h.update(&at.to_le_bytes());
            }
            h.update(&u64::try_from(img.words.len()).unwrap_or(u64::MAX).to_le_bytes());
            for &word in img.words.iter() {
                h.update(&u64::try_from(word.len()).unwrap_or(u64::MAX).to_le_bytes());
                h.update(word);
            }
            h.update(&u64::try_from(img.libraries.len()).unwrap_or(u64::MAX).to_le_bytes());
            for lib in img.libraries.iter() {
                let install = lib.install();
                h.update(&u64::try_from(install.len()).unwrap_or(u64::MAX).to_le_bytes());
                h.update(install.as_bytes());
            }
            h.update(&u64::try_from(img.unwind.len()).unwrap_or(u64::MAX).to_le_bytes());
            for row in img.unwind.iter() {
                h.update(&row.start.to_le_bytes());
                h.update(&row.length.to_le_bytes());
                h.update(&row.encoding.to_le_bytes());
                match row.personality {
                    None => { h.update(&[0]); }
                    Some(p) => {
                        h.update(&[1]);
                        h.update(&p.to_le_bytes());
                    }
                }
                match row.lsda {
                    None => { h.update(&[0]); }
                    Some(l) => {
                        h.update(&[1]);
                        h.update(&l.to_le_bytes());
                    }
                }
            }
            h.update(&u64::try_from(img.frames.len()).unwrap_or(u64::MAX).to_le_bytes());
            for frame in img.frames.iter() {
                h.update(&frame.at.to_le_bytes());
                h.update(&frame.len.to_le_bytes());
                h.update(&frame.start.to_le_bytes());
                h.update(&frame.range.to_le_bytes());
            }
            h.update(&u64::try_from(img.eh_pointers.len()).unwrap_or(u64::MAX).to_le_bytes());
            for ep in img.eh_pointers.iter() {
                h.update(&ep.at.to_le_bytes());
                h.update(&[ep.width]);
                h.update(&ep.to.to_le_bytes());
                h.update(&ep.minus.to_le_bytes());
            }
        }
    }

    let mut exports_sorted: AVec<'_, (&[u8], Symbol)> = Vec::with_capacity_in(program.exports.len(), alloc);
    for e in program.exports {
        exports_sorted.push((e.name, e.symbol));
    }
    exports_sorted.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));
    h.update(&u64::try_from(exports_sorted.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(name, sym) in exports_sorted.iter() {
        h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
        h.update(name);
        h.update(&sym.0);
    }

    let mut inits_sorted: AVec<'_, InitStatic> = Vec::with_capacity_in(program.inits.len(), alloc);
    inits_sorted.extend_from_slice(program.inits);
    inits_sorted.sort_unstable_by(|a, b| {
        a.priority
            .unwrap_or(u32::MAX)
            .cmp(&b.priority.unwrap_or(u32::MAX))
            .then_with(|| a.symbol.cmp(&b.symbol))
    });
    h.update(&u64::try_from(inits_sorted.len()).unwrap_or(u64::MAX).to_le_bytes());
    for init in inits_sorted.iter() {
        h.update(&init.symbol.0);
        match init.priority {
            None => { h.update(&[0]); }
            Some(p) => {
                h.update(&[1]);
                h.update(&p.to_le_bytes());
            }
        }
    }

    let mut sym_names: AVec<'_, (Symbol, &str)> = Vec::with_capacity_in(program.symbol_names.len(), alloc);
    for &(sym, name) in program.symbol_names {
        if !name.is_empty() {
            sym_names.push((sym, name));
        }
    }
    sym_names.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
    sym_names.dedup_by(|later, kept| later.0 == kept.0);
    h.update(&u64::try_from(sym_names.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(sym, name) in sym_names.iter() {
        h.update(&sym.0);
        h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
        h.update(name.as_bytes());
    }

    let mut data_order: AVec<'_, usize> = Vec::with_capacity_in(program.data.len(), alloc);
    for idx in 0..program.data.len() {
        data_order.push(idx);
    }
    data_order.sort_unstable_by(|&a, &b| {
        let da = program.data.get(a).map(|d| d.target);
        let db = program.data.get(b).map(|d| d.target);
        da.cmp(&db)
    });
    h.update(&u64::try_from(data_order.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &idx in data_order.iter() {
        let Some(d) = program.data.get(idx) else {
            continue;
        };
        h.update(&[space_tag(d.target.space)]);
        h.update(&d.target.symbol.0);
        h.update(&d.align.to_le_bytes());
        match d.place {
            DataPlace::ReadOnly => { h.update(&[0]); }
            DataPlace::Writable => { h.update(&[1]); }
            DataPlace::Zeroed { len } => {
                h.update(&[2]);
                h.update(&len.to_le_bytes());
            }
        }
        h.update(&u64::try_from(d.bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
        h.update(d.bytes);
        h.update(&u64::try_from(d.words.len()).unwrap_or(u64::MAX).to_le_bytes());
        for w in d.words {
            h.update(&w.at.to_le_bytes());
            match w.target {
                None => { h.update(&[0]); }
                Some(t) => {
                    h.update(&[1, space_tag(t.space)]);
                    h.update(&t.symbol.0);
                }
            }
            h.update(&w.addend.to_le_bytes());
        }
        h.update(&u64::try_from(d.outside.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(sym, name) in d.outside {
            h.update(&sym.0);
            h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
            h.update(name.as_bytes());
        }
    }

    h.finish().0
}

/// Explicit, typed reason why [`export_par_macho_delta`] cannot safely patch the existing Mach-O
/// binary in place and the caller must run a full [`export_par`] (Rule 3: never silently corrupt).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeltaRefusal {
    /// A changed function (or one of its direct call/load targets) is absent from [`SlotTable`].
    FunctionNotInSlots { symbol: Symbol },
    /// A changed function (`need` bytes) outgrew its baseline aligned slot (`have` bytes).
    SlotOverflow { symbol: Symbol, need: u64, have: u64 },
    /// A changed function shares a folded physical slot with another symbol; patching in place
    /// would corrupt its folded twin.
    FoldedSlotShared { symbol: Symbol },
    /// A changed function carries unresolved item-relative source positions (`positions() != 0`).
    UnresolvedPosition { symbol: Symbol },
    /// A changed function carries relro bytes/words or a `SiteKind::Relro` relocation.
    RelroNotSupported { symbol: Symbol },
    /// A changed function's unwind metadata changed, or a landing-pad function grew past its
    /// baseline FDE `pc_range`.
    UnwindChanged { symbol: Symbol },
    /// A changed function references a C import absent from the baseline GOT or upgrades a weak
    /// import to strong.
    ImportsChanged { symbol: Symbol },
    /// A changed function references a static or vtable target absent from the baseline data layout.
    DataLayoutChanged { target: Target },
    /// A changed function references a thread-local variable absent from the baseline TLS table.
    TlsLayoutChanged { symbol: Symbol },
    /// A changed function has invalid ARM64 instruction alignment, malformed site/relocation, or
    /// duplicate symbols in the changed slice.
    RelocLayoutChanged { symbol: Symbol },
    /// The existing Mach-O binary failed header, `LC_UUID`, `__TEXT,__text`, or
    /// `LC_CODE_SIGNATURE` validation.
    MachoPatchRefused(PatchSkipReason),
}

impl fmt::Display for DeltaRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DeltaRefusal::FunctionNotInSlots { symbol } => {
                write!(f, "function {symbol} is not present in baseline SlotTable")
            }
            DeltaRefusal::SlotOverflow { symbol, need, have } => {
                write!(f, "function {symbol} grew to {need} bytes, exceeding baseline slot capacity {have}")
            }
            DeltaRefusal::FoldedSlotShared { symbol } => {
                write!(f, "function {symbol} shares a folded physical slot with another symbol")
            }
            DeltaRefusal::UnresolvedPosition { symbol } => {
                write!(f, "function {symbol} carries unresolved item-relative positions")
            }
            DeltaRefusal::RelroNotSupported { symbol } => {
                write!(f, "function {symbol} carries relro data or relro relocations")
            }
            DeltaRefusal::UnwindChanged { symbol } => {
                write!(f, "function {symbol} changed unwind metadata or grew past its FDE range")
            }
            DeltaRefusal::ImportsChanged { symbol } => {
                write!(f, "changed function requires new or stronger GOT import {symbol}")
            }
            DeltaRefusal::DataLayoutChanged { target } => {
                write!(f, "changed function references {:?} {} absent from baseline data layout", target.space, target.symbol)
            }
            DeltaRefusal::TlsLayoutChanged { symbol } => {
                write!(f, "changed function references TLS variable {symbol} absent from baseline TLS table")
            }
            DeltaRefusal::RelocLayoutChanged { symbol } => {
                write!(f, "changed function {symbol} has invalid instruction alignment, relocation, or duplicate entry")
            }
            DeltaRefusal::MachoPatchRefused(reason) => write!(f, "Mach-O in-place patch refused: {reason}"),
        }
    }
}

impl core::error::Error for DeltaRefusal {}

/// Outcome of [`export_par_macho_delta`] / [`export_macho_delta`] (Rule 3).
#[expect(
    clippy::large_enum_variant,
    reason = "Patched is the hot happy-path return value carrying the patched Mach-O bytes and updated SlotTable by value"
)]
pub enum DeltaResult<'a> {
    /// Delta patch succeeded: `bytes` is a complete, valid, ad-hoc re-signed Mach-O executable;
    /// `updated_slots` is the refreshed [`SlotTable`]; `touched_pages` is the exact count of
    /// `4 KiB` pages re-hashed in `LC_CODE_SIGNATURE`.
    Patched {
        bytes: AVec<'a, u8>,
        updated_slots: SlotTable<'a>,
        touched_pages: usize,
    },
    /// In-place delta patch could not safely apply; caller must run a full [`export_par`].
    RequiresFullLink(DeltaRefusal),
}

#[derive(Clone, Copy)]
struct PreparedDelta<'r> {
    symbol: Symbol,
    record: RecordView<'r>,
    raw_digest: [u8; 32],
    slot_idx: usize,
    file_offset: u64,
    prev_code_len: u64,
    prev_code_digest: [u8; 32],
    slot_cap: u64,
    new_len: u64,
    write_len: usize,
}

fn map_reloc_error(symbol: Symbol, err: DeltaSlotRelocError) -> DeltaRefusal {
    match err {
        DeltaSlotRelocError::RelroSite => DeltaRefusal::RelroNotSupported { symbol },
        DeltaSlotRelocError::FunctionMissing { symbol: missing } => DeltaRefusal::FunctionNotInSlots { symbol: missing },
        DeltaSlotRelocError::ImportChanged { symbol: imp } => DeltaRefusal::ImportsChanged { symbol: imp },
        DeltaSlotRelocError::DataMissing { target } => DeltaRefusal::DataLayoutChanged { target },
        DeltaSlotRelocError::TlsMissing { symbol: tls } => DeltaRefusal::TlsLayoutChanged { symbol: tls },
        DeltaSlotRelocError::BadInstructionOrSite => DeltaRefusal::RelocLayoutChanged { symbol },
    }
}

/// Incremental Mach-O delta patch-link over unified `bzcode10` [`RecordView`] records: given the
/// previous signed Mach-O executable bytes (`prev_binary`), its decoded [`SlotTable`]
/// (`prev_slots`), and the changed `(Symbol, RecordView<'_>)` records (`changed`), verifies every
/// changed function fits inside its existing padded slot in `prev_slots` with no new
/// imports/data/TLS/relro/unwind changes, relocates and patches ONLY the changed functions in
/// place, updates `LC_UUID`, and runs incremental `4 KiB` SHA-256 `LC_CODE_SIGNATURE` re-hashing
/// ONLY on touched pages.
///
/// Output is bit-for-bit deterministic regardless of worker count (Rule 25), and never silently
/// falls back or corrupts (Rule 3).
pub fn export_records_par_macho_delta<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, RecordView<'_>)],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<DeltaResult<'a>, ExportError> {
    export_records_par_macho_delta_inner(prev_binary, prev_slots, changed, None, alloc, runner)
}

/// Sequential convenience wrapper around [`export_records_par_macho_delta`].
pub fn export_records_macho_delta<'a>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, RecordView<'_>)],
    alloc: Alloc<'a>,
) -> Result<DeltaResult<'a>, ExportError> {
    export_records_par_macho_delta(prev_binary, prev_slots, changed, alloc, &SequentialExportRunner)
}

/// Incremental Mach-O delta patch-link (temporary `CodeView` boundary adapter routing into
/// [`export_records_par_macho_delta`] until PR 2 deletes `CodeView`).
pub fn export_par_macho_delta<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, CodeView<'_>)],
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<DeltaResult<'a>, ExportError> {
    let mut encoded: AVec<'_, AVec<'_, u8>> = Vec::with_capacity_in(changed.len(), alloc);
    let mut raw_digests: AVec<'_, [u8; 32]> = Vec::with_capacity_in(changed.len(), alloc);
    for &(symbol, view) in changed {
        if view.positions() != 0 {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnresolvedPosition { symbol }));
        }
        raw_digests.push(hash_raw_record(view.bytes()));
        let mut out = Vec::new_in(alloc);
        if v1_to_v2(view, &BoundaryDeclares, &mut out, alloc).is_err() {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        }
        encoded.push(out);
    }
    let mut converted: AVec<'_, (Symbol, RecordView<'_>)> = Vec::with_capacity_in(changed.len(), alloc);
    for (&(symbol, _), bytes) in changed.iter().zip(encoded.iter()) {
        let Ok(record) = read_record(bytes.as_slice()) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        };
        converted.push((symbol, record));
    }
    export_records_par_macho_delta_inner(
        prev_binary,
        prev_slots,
        converted.as_slice(),
        Some(raw_digests.as_slice()),
        alloc,
        runner,
    )
}

fn export_records_par_macho_delta_inner<'a, R: ExportRunner>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, RecordView<'_>)],
    raw_digests: Option<&[[u8; 32]]>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<DeltaResult<'a>, ExportError> {
    if prev_binary.is_empty() {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::MachoPatchRefused(
            PatchSkipReason::MissingExistingImage,
        )));
    }
    let expected_uuid = prev_slots.binary_uuid();
    if expected_uuid != [0u8; 16] && read_macho_uuid(prev_binary) != Some(expected_uuid) {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::MachoPatchRefused(
            PatchSkipReason::HeaderOrLoadCommandMismatch,
        )));
    }

    // Sort `changed` deterministically by symbol and refuse duplicates.
    let mut order: AVec<'_, usize> = Vec::with_capacity_in(changed.len(), alloc);
    for idx in 0..changed.len() {
        order.push(idx);
    }
    order.sort_unstable_by(|&a, &b| {
        let sa = changed.get(a).map(|&(s, _)| s);
        let sb = changed.get(b).map(|&(s, _)| s);
        sa.cmp(&sb)
    });
    for win in order.as_slice().windows(2) {
        if let [a, b] = *win
            && let (Some(&(sa, _)), Some(&(sb, _))) = (changed.get(a), changed.get(b))
            && sa == sb
        {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: sa }));
        }
    }

    // Pre-validate every changed function's slot fit, unwind compatibility, and alignment, and
    // lay out disjoint byte slices for parallel ARM64 relocation.
    let mut prepared: AVec<'_, PreparedDelta<'_>> = Vec::with_capacity_in(order.len(), alloc);
    let mut splits: AVec<'_, usize> = Vec::with_capacity_in(order.len().saturating_add(1), alloc);
    splits.push(0);
    let mut total_staging = 0usize;

    for &idx in order.iter() {
        let Some(&(symbol, record)) = changed.get(idx) else {
            continue;
        };
        let Some(slot_idx) = prev_slots.slot_index(symbol) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::FunctionNotInSlots { symbol }));
        };
        let Some(&prev_slot) = prev_slots.slots().get(slot_idx) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::FunctionNotInSlots { symbol }));
        };
        if prev_slot.shared_slot {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::FoldedSlotShared { symbol }));
        }
        if record.position_slots() != 0 {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnresolvedPosition { symbol }));
        }
        if !record.relro().is_empty() || record.words() != 0 {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelroNotSupported { symbol }));
        }
        let Ok(new_len) = u64::try_from(record.code().len()) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        };
        if new_len > prev_slot.slot_cap {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::SlotOverflow {
                symbol,
                need: new_len,
                have: prev_slot.slot_cap,
            }));
        }
        if let Some(meta) = prev_slots.slot_meta(slot_idx) {
            if hash_record_unwind(record) != meta.unwind_digest {
                return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnwindChanged { symbol }));
            }
            if meta.has_lsda && new_len > meta.baseline_code_len {
                return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnwindChanged { symbol }));
            }
        } else if new_len > prev_slot.code_len && record_has_lsda(record) {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnwindChanged { symbol }));
        }
        if !new_len.is_multiple_of(4) || !prev_slot.code_len.is_multiple_of(4) {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        }
        let write_len_u64 = new_len.max(prev_slot.code_len);
        if write_len_u64 > prev_slot.slot_cap {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::SlotOverflow {
                symbol,
                need: write_len_u64,
                have: prev_slot.slot_cap,
            }));
        }
        let Ok(write_len) = usize::try_from(write_len_u64) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        };
        let Some(next_total) = total_staging.checked_add(write_len) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        };
        total_staging = next_total;
        splits.push(total_staging);
        let raw_digest = raw_digests
            .and_then(|d| d.get(idx).copied())
            .unwrap_or_else(|| hash_raw_record(record.bytes()));
        prepared.push(PreparedDelta {
            symbol,
            record,
            raw_digest,
            slot_idx,
            file_offset: prev_slot.at,
            prev_code_len: prev_slot.code_len,
            prev_code_digest: prev_slot.code_digest,
            slot_cap: prev_slot.slot_cap,
            new_len,
            write_len,
        });
    }

    // Relocate all changed functions over disjoint staging slices (parallelized via `runner` when
    // multiple functions changed; 100% deterministic error selection and output bytes).
    let mut staging: AVec<'_, u8> = Vec::from_elem_in(0u8, total_staging, alloc);
    let mut reloc_results: AVec<'_, Option<Result<[u8; 32], DeltaSlotRelocError>>> =
        Vec::with_capacity_in(prepared.len(), alloc);
    for _ in 0..prepared.len() {
        reloc_results.push(None);
    }
    let slots_view = prev_slots.view();
    let prepared_slice = prepared.as_slice();
    if !prepared_slice.is_empty() {
        runner.map_splits_mut(
            staging.as_mut_slice(),
            splits.as_slice(),
            reloc_results.as_mut_slice(),
            |part_idx, dst| {
                let Some(item) = prepared_slice.get(part_idx) else {
                    return Err(DeltaSlotRelocError::BadInstructionOrSite);
                };
                relocate_delta_slot_bytes(slots_view, item.symbol, item.record, item.file_offset, dst)
            },
        );
    }

    // Collect every actually-changed slot in deterministic file-offset order for `DeltaPlan`.
    let mut patches: AVec<'_, PatchedSlot> = Vec::with_capacity_in(prepared.len(), alloc);
    let mut patch_bytes: AVec<'_, u8> = Vec::with_capacity_in(total_staging, alloc);
    let mut slot_updates: AVec<'_, (usize, u64, [u8; 32], [u8; 32])> = Vec::with_capacity_in(prepared.len(), alloc);

    for (part_idx, item) in prepared.iter().enumerate() {
        let Some(Some(res)) = reloc_results.get(part_idx) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: item.symbol }));
        };
        let code_digest = match *res {
            Ok(d) => d,
            Err(err) => return Ok(DeltaResult::RequiresFullLink(map_reloc_error(item.symbol, err))),
        };
        if item.new_len == item.prev_code_len && code_digest == item.prev_code_digest {
            continue;
        }
        let Some(&start) = splits.get(part_idx) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: item.symbol }));
        };
        let Some(&end) = splits.get(part_idx.saturating_add(1)) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: item.symbol }));
        };
        let Some(relocated) = staging.get(start..end) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: item.symbol }));
        };
        let Ok(bytes_offset) = u32::try_from(patch_bytes.len()) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: item.symbol }));
        };
        let Ok(bytes_len) = u32::try_from(item.write_len) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: item.symbol }));
        };
        patch_bytes.extend_from_slice(relocated);
        patches.push(PatchedSlot::new(
            item.symbol,
            item.file_offset,
            item.new_len,
            item.slot_cap,
            bytes_offset,
            bytes_len,
        ));
        slot_updates.push((
            item.slot_idx,
            item.new_len,
            code_digest,
            item.raw_digest,
        ));
    }

    patches.sort_unstable_by_key(|p| p.file_offset);
    for win in patches.as_slice().windows(2) {
        if let [a, b] = *win
            && a.file_offset == b.file_offset
        {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: a.symbol }));
        }
    }

    let plan = DeltaPlan::from_parts(prev_slots.text_at, prev_slots.text_len, patches, patch_bytes);
    let mut bytes: AVec<'a, u8> = Vec::with_capacity_in(prev_binary.len(), alloc);
    bytes.extend_from_slice(prev_binary);

    let uuid_seed = prev_slots.uuid_seed();
    match macho::try_patch_macho_in_place(bytes.as_mut_slice(), &plan, Some(&uuid_seed), alloc)? {
        PatchOutcome::NeedFullLink { reason } => {
            Ok(DeltaResult::RequiresFullLink(DeltaRefusal::MachoPatchRefused(reason)))
        }
        PatchOutcome::Patched { patched_fns: _, rehashed_pages } => {
            let mut updated_slots = prev_slots.clone_in(alloc);
            for &(slot_idx, new_len, code_digest, rec_digest) in slot_updates.iter() {
                updated_slots.update_slot(slot_idx, new_len, code_digest, rec_digest);
            }
            if let Some(new_uuid) = read_macho_uuid(bytes.as_slice()) {
                updated_slots.set_binary_uuid(new_uuid);
            }
            Ok(DeltaResult::Patched {
                bytes,
                updated_slots,
                touched_pages: rehashed_pages,
            })
        }
    }
}

/// Sequential convenience wrapper around [`export_par_macho_delta`].
pub fn export_macho_delta<'a>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, CodeView<'_>)],
    alloc: Alloc<'a>,
) -> Result<DeltaResult<'a>, ExportError> {
    export_par_macho_delta(prev_binary, prev_slots, changed, alloc, &SequentialExportRunner)
}

fn summarize_macho_delta_common(
    tiers: impl ExactSizeIterator<Item = Tier>,
    panic: Panic,
    profile: Option<Profile<'_>>,
    slots: &SlotTable<'_>,
    patched_bytes: &[u8],
) -> Result<Exported, ExportError> {
    let functions = u32::try_from(tiers.len())
        .map_err(|_| ExportError::TooLarge { what: "function count", len: u64::MAX })?;
    let mut fast = 0u32;
    let mut optimized = 0u32;
    for tier in tiers {
        match tier {
            Tier::Fast => fast = fast.saturating_add(1),
            Tier::Optimized => optimized = optimized.saturating_add(1),
        }
    }
    let mut folded = 0u32;
    let mut made = 0u32;
    for (idx, entry) in slots.slots().iter().enumerate() {
        let is_user = slots.slot_meta(idx).map_or(true, |m| m.is_user_fn);
        if is_user {
            folded = folded.saturating_add(u32::from(entry.folded));
        } else {
            made = made.saturating_add(1);
        }
    }
    let len = u64::try_from(patched_bytes.len())
        .map_err(|_| ExportError::TooLarge { what: "output length", len: u64::MAX })?;
    let identity = read_macho_uuid(patched_bytes).unwrap_or_else(|| slots.binary_uuid());
    Ok(Exported {
        platform: Platform::MacosArm64,
        functions,
        folded,
        fast,
        optimized,
        made,
        imports: slots.bound_imports(),
        len,
        identity,
        profile: profile.map(|p| p.digest),
        panics: panics_of(panic, slots.eh_functions()),
    })
}

/// Constructs an exact [`Exported`] summary for a Mach-O executable produced by
/// [`export_records_par_macho_delta`], matching [`export_records_par`]'s report fields 1:1.
pub fn summarize_records_macho_delta(
    program: &RecordsProgramIn<'_>,
    slots: &SlotTable<'_>,
    patched_bytes: &[u8],
) -> Result<Exported, ExportError> {
    summarize_macho_delta_common(
        program.functions.iter().map(|f| f.tier),
        program.panic,
        program.profile,
        slots,
        patched_bytes,
    )
}

/// Constructs an exact [`Exported`] summary for a Mach-O executable produced by
/// [`export_par_macho_delta`], matching [`export_par`]'s report fields 1:1.
pub fn summarize_macho_delta(
    program: &ProgramIn<'_>,
    slots: &SlotTable<'_>,
    patched_bytes: &[u8],
) -> Result<Exported, ExportError> {
    summarize_macho_delta_common(
        program.functions.iter().map(|f| f.tier),
        program.panic,
        program.profile,
        slots,
        patched_bytes,
    )
}
