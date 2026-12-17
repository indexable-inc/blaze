//! `blaze export`'s one entry: a program's records in, one native executable's bytes out, and
//! what the command prints about it. Nothing is kept; the same input gives the same bytes on
//! every machine.

use core::fmt;

use blaze_code::record::{PositionPart, PositionRow, Space, Symbol, Target};
use blaze_hash::cap::Map;
use blaze_ids::Hasher;
#[cfg(feature = "native")]
use blaze_native::Platform as NativePlatform;
#[cfg(feature = "native")]
use blaze_native::image::{FixTo as NativeFixTo, Region as NativeRegion, TlsReloc as NativeTlsReloc};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};
use blaze_own::cap::{String, Vec};
use blaze_tier::record::{
    Emitted, FormError, RecordView, Sealed, encoded, read as read_record, seal, seal_x86_64,
};

use crate::bytes::{eq_name16, rd_u16, rd_u32, rd_u64};
use crate::dwarf::{DebugLineInfo, encode_debug_line_for_layout};
use crate::eh_out::{eh_room_with_par, eh_sections_with_par};
#[cfg(feature = "native")]
use crate::eh_out::Outside;
use crate::error::ExportError;
use crate::input::{
    CExport, DEFAULT_PRODUCER, Data, DataPlace, ElfLinkMode, Entry, InitStatic, Panic, Platform, Profile,
    RecordFunction, RecordsProgramIn, SectionStatic, Tier,
};
use crate::layout::{
    DeltaPlan, DeltaSlotRelocError, InitPlan, Laid, Member, PatchOutcome, PatchSkipReason, PatchedSlot,
    IncrementalLayoutConfig, SlotExportContext, SlotPadding, SlotTable, TlsPlan,
    count_shared_stencils as layout_count_shared_stencils, dedup_by,
    hash_fn_code, hash_raw_record, hash_record_relro, hash_record_unwind, lay_out_plan_par, parse_link_section,
    relocate_delta_slot_bytes,
};
#[cfg(feature = "native")]
use crate::native_merge::{self, MergeError};
use crate::par::{
    ContiguousSink, EmitError, EmitImage, EmitSink, ExportLinkTimes, ExportRunner, ImageSink,
    OffsetSink, OutputImage, SequentialExportRunner, SliceOutputSink, VecImageSink, usize_to_u64,
};
use crate::plant::{NoPlant, Plant, Planted};
use crate::start::{WindowsExit, main_of, start_with_exit, tls_init_only};
use crate::{elf, macho, pe};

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
    /// Functions that share a placed body after identical code folding.
    pub icf_merged_fns: u32,
    /// Additional functions identified as parameterized merge candidates.
    pub icf_param_merged_fns: u32,
    /// Duplicate read-only payload bytes omitted from the image.
    pub rodata_deduped_bytes: u64,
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
                writeln!(f, "profile: {}; its hot functions first", blaze_hex::Hex(digest.get(..6).ok_or(fmt::Error)?))?;
            }
        }
        let form = match self.platform {
            Platform::MacosArm64 => "Mach-O for arm64 macOS, signed ad hoc",
            Platform::LinuxArm64 => "ELF for arm64 Linux",
            Platform::LinuxX86_64 => "ELF for x86_64 Linux",
            Platform::WindowsX86_64 => "PE32+ for x86_64 Windows",
            Platform::WindowsArm64 => "PE32+ for arm64 Windows",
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

/// Error from [`materialize_record_bytes`] when decoding or materializing a `bzcode10` record into
/// a canonical position-free [`RecordView`].
#[derive(Debug)]
pub enum MaterializeRecordError<E> {
    Decode(FormError),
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

fn patch_position_rows<'a, E>(
    record: Emitted<'a>,
    x86: bool,
    mut source: impl FnMut(u128, u32) -> Result<(u32, u32), E>,
) -> Result<Sealed<'a>, MaterializeRecordError<E>> {
    // Emitted releases its buffers with its own allocator, including on source errors.
    let mut owner = LinearGuard::new(record, core::mem::drop);
    let record = &mut *owner;
    let mut previous: Option<((u128, u32), (u32, u32))> = None;
    for &row in record.position_slots.iter() {
        let site = (row.item, row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            Some(_) | None => {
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
            PositionPart::Code => record.code.as_mut_slice(),
            PositionPart::Relro => record.relro.as_mut_slice(),
        };
        let Ok(start) = usize::try_from(row.at) else {
            return Err(MaterializeRecordError::PositionOutOfBounds { at: row.at });
        };
        crate::bytes::put32(dst, start, resolved)
            .ok_or(MaterializeRecordError::PositionOutOfBounds { at: row.at })?;
    }
    record.position_slots.clear();
    let record = LinearGuard::dismiss(owner);
    let sealed = if x86 { seal_x86_64(record) } else { seal(record) };
    sealed.map_err(MaterializeRecordError::Seal)
}

/// Resolve positions in a freshly sealed record before its first encoding.
/// Records without positions pass through unchanged. Otherwise reuse the
/// checked code and relro allocations and seal the patched record again.
#[inline]
pub fn materialize_sealed_record<'a, E>(
    sealed: Sealed<'a>,
    source: impl FnMut(u128, u32) -> Result<(u32, u32), E>,
) -> Result<Sealed<'a>, MaterializeRecordError<E>> {
    if sealed.record().position_slots.is_empty() {
        return Ok(sealed);
    }
    let x86 = sealed.is_x86_64();
    patch_position_rows(sealed.into_record(), x86, source)
}

#[cfg(test)]
#[test]
fn sealed_positions_reuse_storage_and_resolve_each_adjacent_site_once() {
    use blaze_code::record::PositionField;

    let alloc = blaze_own::testing::heap().alloc();
    let mut record = Emitted::new_in(alloc);
    with alloc = alloc {
        record.code.extend_from_slice(&[0x90, 0x90, 0x90, 0xb8, 0, 0, 0, 0, 0xc3]);
        record.relro.resize(8, 0);
        record.position_slots.push(PositionRow {
            part: PositionPart::Code, at: 4, item: 17, site: 3, field: PositionField::Line,
        });
        record.position_slots.push(PositionRow {
            part: PositionPart::Relro, at: 0, item: 17, site: 3, field: PositionField::Col,
        });
    }
    let Ok(sealed) = seal_x86_64(record) else {
        panic!("failed to seal x86-64 test record");
    };
    let code = sealed.record().code.as_ptr();
    let mut calls = 0;
    let Ok(placed) = materialize_sealed_record(sealed, |item, site| {
        assert_eq!((item, site), (17, 3));
        calls += 1;
        Ok::<_, ()>((42, 9))
    }) else {
        panic!("failed to materialize test position slots");
    };
    assert_eq!(calls, 1);
    assert!(placed.is_x86_64());
    assert!(placed.record().position_slots.is_empty());
    assert_eq!(placed.record().code.as_ptr(), code);
    assert_eq!(&placed.record().code[4..8], &42u32.to_le_bytes());
    assert_eq!(&placed.record().relro[..4], &9u32.to_le_bytes());
}

/// Decodes `bytes` (`bzcode10`) into a canonical position-free `bzcode10` record.
///
/// - When `bytes` has zero position slots, returns [`MaterializedRecord::Borrowed`] with zero
///   copies and zero allocations.
/// - Otherwise resolves every slot via `source`, re-seals preserving `FLAG_X86_64`, and encodes
///   canonical `bzcode10` bytes into `out`.
pub fn materialize_record_bytes<'a, E>(
    bytes: &'a [u8],
    source: impl FnMut(u128, u32) -> Result<(u32, u32), E>,
    out: &mut Vec<u8>,
) -> Result<MaterializedRecord<'a>, MaterializeRecordError<E>> using alloc: Alloc<'_> {
    let view = read_record(bytes).map_err(MaterializeRecordError::Decode)?;
    if view.position_slots() == 0 {
        return Ok(MaterializedRecord::Borrowed(view));
    }
    let sealed = LinearGuard::new(
        patch_position_rows(view.to_emitted(alloc), view.is_x86_64(), source)?,
        core::mem::drop,
    );
    blaze_own::replace_linear(out, encoded(&sealed, alloc).into_vec()).drop_with(alloc);
    Ok(MaterializedRecord::Encoded)
}

// Publish only a complete image. On failure the guard releases partial bytes and leaves out intact.
fn with_export_output<T>(
    out: &mut Vec<u8>,
    emit: impl FnOnce(&mut Vec<u8>) -> Result<T, ExportError>,
) -> Result<T, ExportError> using alloc: Alloc<'_> {
    let mut bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let result = emit(&mut bytes)?;
    blaze_own::swap_linear(out, &mut bytes);
    Ok(result)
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
) -> Result<(usize, usize), ExportError> using alloc: Alloc<'_> {
    if sections.is_empty() {
        return Ok((0, 0));
    }
    let mut writable_by_symbol = LinearGuard::new(
        Map::<Symbol, bool>::try_with_capacity(sections.len())
            .map_err(|cause| ExportError::Allocation { what: "Mach-O section symbols", cause })?,
        move |m| m.drop_with(alloc),
    );
    for sec in sections {
        writable_by_symbol.insert(sec.symbol, false);
    }
    for datum in data.iter().rev() {
        if datum.target.space == Space::Static {
            if let Some(writable) = writable_by_symbol.get_mut(&datum.target.symbol) {
                *writable = datum.place == DataPlace::Writable;
            }
        }
    }
    let mut parsed = LinearGuard::new(
        Vec::<(&str, &str, bool)>::try_with_capacity(sections.len())
            .map_err(|cause| ExportError::Allocation { what: "Mach-O custom sections", cause })?,
        move |v| v.drop_with(alloc),
    );
    for sec in sections {
        let (seg, name) = parse_link_section(Platform::MacosArm64, sec.section)
            .map_err(|why| ExportError::SectionBadDatum { symbol: sec.symbol, why })?;
        let writable = seg == "__DATA" || writable_by_symbol.get(&sec.symbol) == Some(&true);
        parsed.push((seg, name, writable));
    }
    // Sort writable entries first within a section so its first row decides placement.
    parsed.sort_unstable_by(|a, b| (a.0, a.1, !a.2).cmp(&(b.0, b.1, !b.2)));
    let mut previous = None;
    let mut n_const = 0usize;
    let mut n_data = 0usize;
    for &(seg, name, writable) in parsed.iter() {
        if previous == Some((seg, name)) {
            continue;
        }
        previous = Some((seg, name));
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
) -> Result<usize, ExportError> {
    let mut kept = 0usize;
    for (k, imp) in laid.imports.iter().enumerate() {
        let k_u32 = u32::try_from(k).map_err(|cause| ExportError::Integer {
            cause, what: "import index", len: usize_to_u64(k),
        })?;
        let in_native = native_direct.binary_search_by_key(&k_u32, |&(row, _)| row).is_ok();
        if !in_native && laid.resolve_synthetic(platform, is_dylib, imp.name).is_none() {
            kept += 1;
        }
    }
    kept.checked_add(native_imports).ok_or(ExportError::TooLarge { what: "bound imports", len: u64::MAX })
}

/// Exports `program` (`bzcode10` [`RecordView`] records) for `platform`: the file's bytes replace
/// `out`'s contents.
pub fn export_records(program: &RecordsProgramIn<'_>, platform: Platform, out: &mut Vec<u8>) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    export_records_par(program, platform, out, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports an executable with optional DWARF 4 source line information.
pub fn export_records_with_debug_lines(
    program: &RecordsProgramIn<'_>,
    debug_lines: Option<&DebugLineInfo<'_>>,
    platform: Platform,
    out: &mut Vec<u8>,
) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    export_records_par_with_debug_lines(program, debug_lines, platform, out, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// Exports `program` (`bzcode10`) for `platform` under Linux ELF link mode `link_mode`
/// ([`ElfLinkMode::DynamicGlibc`] or [`ElfLinkMode::StaticPie`]).
pub fn export_records_with_link_mode(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    link_mode: ElfLinkMode,
    out: &mut Vec<u8>,
) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    export_records_par_with_link_mode(program, &[], platform, link_mode, out, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// Exports `program` (`bzcode10`) for `platform` with custom `#[link_section]` statics (`sections`).
pub fn export_records_with_sections(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut Vec<u8>,
) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    export_records_par_with_sections(program, sections, platform, out, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports `program` (`bzcode10`) for `platform` sequentially and returns a Mach-O [`SlotTable`]
/// when `platform == Platform::MacosArm64` (`None` on Linux).
pub fn export_records_with_slots<'a>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut Vec<u8>,
) -> Result<(Exported, Option<SlotTable<'a>>), ExportError> using alloc: Alloc<'a> {
    export_records_par_with_slots(program, platform, out, &SequentialExportRunner)
        .map(|(exported, _, slots)| (exported, slots))
}

/// Exports a Mach-O or ELF executable with fixed function slots and no overflow arena.
/// The returned table is the baseline for [`crate::SlotDirectory`].
pub fn export_records_with_padding<'a>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    link_mode: ElfLinkMode,
    padding: SlotPadding,
    out: &mut Vec<u8>,
) -> Result<(Exported, SlotTable<'a>), ExportError> using alloc: Alloc<'a> {
    export_records_par_with_padding(program, platform, link_mode, padding, out, &SequentialExportRunner)
        .map(|(exported, _, slots)| (exported, slots))
}

/// Exports `program` (`bzcode10`) as a native shared library (`MH_DYLIB` on macOS arm64; `ET_DYN`
/// `.so` on Linux arm64 / x86-64).
pub fn export_records_dylib(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut Vec<u8>,
) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    export_records_dylib_par(program, platform, exported_symbols, install_name, out, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// [`export_records_dylib`] with custom `#[link_section]` statics (`sections`).
pub fn export_records_dylib_with_sections(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut Vec<u8>,
) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    export_records_dylib_par_with_sections(program, sections, platform, exported_symbols, install_name, out, &SequentialExportRunner)
        .map(|(exported, _)| exported)
}

/// Parallel unified `bzcode10` export using `runner` for unwind room sizing, fold hashing, text
/// copy + ARM64/x86-64 relocation & poll patching, unwind section emission, segment writes, and
/// Mach-O ad-hoc SHA-256 page signing. Output bytes are bit-for-bit deterministic regardless of
/// worker count (Rule 25).
pub fn export_records_par<R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'_> {
    export_records_par_with_debug_lines(program, None, platform, out, runner)
}

/// Parallel [`export_records_with_debug_lines`].
pub fn export_records_par_with_debug_lines<R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    debug_lines: Option<&DebugLineInfo<'_>>,
    platform: Platform,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'_> {
    with_export_output(out, |out| {
        export_records_par_vec(program, &[], debug_lines, platform, ElfLinkMode::DynamicGlibc, out, None, &[], runner)
            .map(|(exported, times, _)| (exported, times))
    })
}

/// Parallel [`export_records_with_link_mode`] with optional custom `#[link_section]` statics.
pub fn export_records_par_with_link_mode<R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    link_mode: ElfLinkMode,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'_> {
    with_export_output(out, |out| {
        export_records_par_vec(program, sections, None, platform, link_mode, out, None, &[], runner)
            .map(|(exported, times, _)| (exported, times))
    })
}

/// Parallel [`export_records_with_sections`].
pub fn export_records_par_with_sections<R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'_> {
    export_records_par_with_link_mode(program, sections, platform, ElfLinkMode::DynamicGlibc, out, runner)
}

/// Parallel [`export_records_par`] that also captures a canonical Mach-O [`SlotTable`] when
/// `platform == Platform::MacosArm64` (`None` on Linux) for subsequent incremental delta patching.
pub fn export_records_par_with_slots<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError> using alloc: Alloc<'a> {
    with_export_output(out, |out| {
        export_records_par_vec(
            program, &[], None, platform, ElfLinkMode::DynamicGlibc, out,
            (platform == Platform::MacosArm64).then_some(IncrementalLayoutConfig::COMPACT), &[], runner,
        )
    })
}

/// Parallel [`export_records_with_padding`] with the link timings from `runner`.
pub fn export_records_par_with_padding<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    link_mode: ElfLinkMode,
    padding: SlotPadding,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes, SlotTable<'a>), ExportError> using alloc: Alloc<'a> {
    if platform.is_windows() {
        return Err(ExportError::UnsupportedPlatform);
    }
    with_export_output(out, |out| {
        let (exported, times, slots) = export_records_par_vec(
            program, &[], None, platform, link_mode, out,
            Some(IncrementalLayoutConfig::padded_fixed(padding)), &[], runner,
        )?;
        Ok((exported, times, slots.ok_or(ExportError::IncompleteWorker { what: "slot capture" })?))
    })
}

/// Writes an executable into a caller-provided image and captures its patch baseline.
pub fn export_records_par_into_sink_with_slots<'a, R: ExportRunner, S: ImageSink>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    incremental: IncrementalLayoutConfig,
    sink: &mut S,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError>, S::Error>
where S::Error: Send {
    export_records_par_into_sink_with_slots_and_link_mode(
        program, sections, platform, ElfLinkMode::DynamicGlibc, incremental, sink, alloc, runner,
    )
}

/// Like [`export_records_par_into_sink_with_slots`], with an explicit Linux ELF link mode.
pub fn export_records_par_into_sink_with_slots_and_link_mode<'a, R: ExportRunner, S: ImageSink>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    link_mode: ElfLinkMode,
    incremental: IncrementalLayoutConfig,
    sink: &mut S,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError>, S::Error>
where S::Error: Send {
    with alloc = alloc {
        match export_records_par_inner(
            program, sections, None, platform, link_mode, incremental, &mut ContiguousSink(sink), true, &[], runner, NoPlant,
        ) {
            Ok(export) => Ok(Ok(export)),
            Err(EmitError::Export(error)) => Ok(Err(error)),
            Err(EmitError::Storage(error)) => Err(error),
        }
    }
}

/// Writes an executable by file offset and captures its patch baseline before publication.
pub fn export_records_par_into_slices_with_slots<'a, R: ExportRunner, S: SliceOutputSink>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    incremental: IncrementalLayoutConfig,
    sink: &mut S,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError>, S::Error> {
    export_records_par_into_slices_with_slots_and_link_mode(
        program, sections, platform, ElfLinkMode::DynamicGlibc, incremental, sink, alloc, runner,
    )
}

/// Like [`export_records_par_into_slices_with_slots`], with an explicit Linux ELF link mode.
pub fn export_records_par_into_slices_with_slots_and_link_mode<'a, R: ExportRunner, S: SliceOutputSink>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    link_mode: ElfLinkMode,
    incremental: IncrementalLayoutConfig,
    sink: &mut S,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError>, S::Error> {
    with alloc = alloc {
        match export_records_par_inner(
            program, sections, None, platform, link_mode, incremental, &mut OffsetSink(sink), true, &[], runner, NoPlant,
        ) {
            Ok(export) => Ok(Ok(export)),
            Err(EmitError::Export(error)) => Ok(Err(error)),
            Err(EmitError::Storage(error)) => Err(error),
        }
    }
}

/// Emit directly into a capability vector allocated by `alloc`. The caller
/// retains ownership on success and failure. A failed write can leave partial
/// bytes in `out`. Supply `slots` to capture an incremental baseline on
/// supported platforms. Windows uses compact layout without slot capture.
/// Symbols in `pinned` retain distinct addresses without becoming public exports.
pub fn export_records_par_vec<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    debug_lines: Option<&DebugLineInfo<'_>>,
    platform: Platform,
    link_mode: ElfLinkMode,
    out: &mut Vec<u8>,
    slots: Option<IncrementalLayoutConfig>,
    pinned: &[Symbol],
    runner: &R,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError> using alloc: Alloc<'a> {
    export_vec_with_plant(program, sections, debug_lines, platform, link_mode, out, slots, pinned, runner, NoPlant)
}

#[cfg(test)]
pub(crate) fn export_with_plant(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    out: &mut Vec<u8>,
    plant: impl Planted<Plant>,
) -> Result<Exported, ExportError> using alloc: Alloc<'_> {
    with_export_output(out, |out| {
        export_vec_with_plant(
            program, &[], None, platform, ElfLinkMode::DynamicGlibc, out, None, &[], &SequentialExportRunner, plant,
        ).map(|(exported, _, _)| exported)
    })
}

fn export_vec_with_plant<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    debug_lines: Option<&DebugLineInfo<'_>>,
    platform: Platform,
    link_mode: ElfLinkMode,
    out: &mut Vec<u8>,
    slots: Option<IncrementalLayoutConfig>,
    pinned: &[Symbol],
    runner: &R,
    plant: impl Planted<Plant>,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), ExportError> using alloc: Alloc<'a> {
    let mut sink = ContiguousSink(VecImageSink::new(out, alloc));
    match export_records_par_inner(
        program, sections, debug_lines, platform, link_mode,
        slots.unwrap_or(IncrementalLayoutConfig::COMPACT), &mut sink, slots.is_some(), pinned, runner, plant,
    ) {
        Ok(export) => Ok(export),
        Err(EmitError::Export(error)) => Err(error),
        Err(EmitError::Storage(error)) => match error {},
    }
}

struct ObservedImageSink<'s, S, F> {
    sink: &'s mut S,
    observe: F,
}

impl<S: EmitSink, F> EmitSink for ObservedImageSink<'_, S, F>
where F: FnMut(&OutputImage<'_, S::Error>, usize) -> Result<(), EmitError<S::Error>>,
{
    type Error = S::Error;

    fn emit<T>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&mut OutputImage<'_, Self::Error>) -> Result<T, EmitError<Self::Error>>,
    ) -> Result<Result<T, ExportError>, Self::Error> {
        self.sink.emit(len, |image| {
            let result = emit(image)?;
            (self.observe)(image, len)?;
            Ok(result)
        })
    }
}

fn export_records_par_inner<'a, R: ExportRunner, S: EmitSink>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    debug_lines: Option<&DebugLineInfo<'_>>,
    platform: Platform,
    link_mode: ElfLinkMode,
    incremental: IncrementalLayoutConfig,
    sink: &mut S,
    capture_slots: bool,
    pinned: &[Symbol],
    runner: &R,
    plant: impl Planted<Plant>,
) -> Result<(Exported, ExportLinkTimes, Option<SlotTable<'a>>), EmitError<S::Error>> using alloc: Alloc<'a> {
    let mut times = ExportLinkTimes::default();
    let capture_slots = capture_slots && !platform.is_windows();
    let incremental = if platform.is_windows() { IncrementalLayoutConfig::COMPACT } else { incremental };
    // Only the executable containing its own Rust SEH personality can dispatch
    // this private panic protocol. Aborting exports must still reject landing pads.
    let arm64_personality = if platform == Platform::WindowsArm64 && program.panic == Panic::Unwind {
        Some(program.personality.ok_or(ExportError::PeEmit(pe::PeEmitError::UnsupportedArm64PanicUnwind))?)
    } else {
        None
    };
    if link_mode == ElfLinkMode::StaticPie && !platform.is_linux() {
        return Err(ExportError::StaticPieUnsupportedPlatform { platform }.into());
    }
    let producer = program.producer.unwrap_or(DEFAULT_PRODUCER);
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" }.into());
    }
    let has = |symbol: Symbol| program.functions.iter().any(|f| f.symbol == symbol);
    let main = main_of(program.entry);
    if !matches!(program.entry, Entry::Hosted { .. }) && !has(main) {
        return Err(ExportError::NoEntry { symbol: main }.into());
    }
    if let Entry::LangStart { lang_start, .. } = program.entry {
        if !has(lang_start) {
            return Err(ExportError::NoEntry { symbol: lang_start }.into());
        }
    }
    if let Some(tls) = program.tls.filter(|tls| !has(tls.ender)) {
        return Err(ExportError::TlsEnderNotPlaced { ender: tls.ender }.into());
    }
    // ExitProcess bypasses the UCRT callback table. Only pull in the CRT when the
    // program uses atexit, leaving freestanding Windows binaries independent of it.
    let mut windows_exit = WindowsExit::Process;
    if platform.is_windows() {
        let atexit = Symbol::of_name("atexit");
        if program.functions.iter().any(|f| f.record.name(atexit).is_some())
            || program.data.iter().any(|d| d.outside.iter().any(|&(_, name)| name == "atexit"))
        {
            windows_exit = WindowsExit::Crt;
        }
    }
    let start = LinearGuard::new(start_with_exit(program.entry, program.tls, platform, link_mode, windows_exit)?, move |s| {
        with alloc = alloc { s.free() }
    });
    let pinned_exports = LinearGuard::new(
        sorted_pinned_symbols(program.exports, &[], pinned)?, move |v| v.drop_with(alloc),
    );
    let init_plan = InitPlan::for_export(program, start.tls_init, platform, sections, pinned_exports.as_slice())?;
    let mut members = LinearGuard::new(
        combined_vec::<Member<'_>>(program.functions.len(), start.records.len(), "export members")?,
        move |v| v.drop_with(alloc));
    for f in program.functions {
        members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
    }
    for result in start.try_views() {
        let (symbol, record) = result?;
        members.push(Member { symbol, record, tier: None });
    }
    // The native image (native_merge.rs): its libraries first, as header / `.dynamic` room depends on them.
    #[cfg(feature = "native")]
    let natives = LinearGuard::new(match (program.natives, platform) {
        (None, Platform::MacosArm64 | Platform::LinuxArm64 | Platform::LinuxX86_64
            | Platform::WindowsX86_64 | Platform::WindowsArm64) => None,
        (Some(image), Platform::MacosArm64) => {
            if image.platform != NativePlatform::MacosArm64 {
                return Err(ExportError::Native(MergeError::Platform).into());
            }
            Some((image, native_merge::libraries(image).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxArm64) => {
            if image.platform != NativePlatform::LinuxArm64 {
                return Err(ExportError::Native(MergeError::Platform).into());
            }
            Some((image, native_merge::libraries(image).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxX86_64) => {
            if image.platform != NativePlatform::LinuxX86_64 {
                return Err(ExportError::Native(MergeError::Platform).into());
            }
            Some((image, native_merge::libraries(image).map_err(ExportError::Native)?))
        }
        (Some(_), Platform::WindowsX86_64 | Platform::WindowsArm64) => {
            return Err(ExportError::Native(MergeError::Platform).into());
        }
    }, move |natives| {
        if let Some((_, libraries)) = natives {
            libraries.drop_with_alloc_elems(alloc);
        }
    });
    let debug_lines = debug_lines.filter(|info| info.functions.iter().any(|f| !f.rows.is_empty()));
    let (plan, initial_root, ver_tail) = match platform {
        Platform::MacosArm64 => {
            let (extra_const, extra_data) = count_macho_custom_sections(program.data, sections)?;
            let ver_tail = u64::try_from(producer.len().saturating_add(1))
                .map_err(|cause| ExportError::Integer { cause, what: "__TEXT,__blaze_ver", len: u64::MAX })?;
            #[cfg(feature = "native")]
            let libraries = natives.as_ref().map(|(_, libraries)| libraries.as_slice());
            #[cfg(not(feature = "native"))]
            let libraries = None;
            let plan = if debug_lines.is_some() {
                macho::plan_for_with_debug_lines(libraries, extra_const, extra_data)
            } else {
                macho::plan_for_with_sections(libraries, extra_const, extra_data)
            };
            (plan, 0u64, ver_tail)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            #[cfg(feature = "native")]
            let libs = natives.as_ref().map(|(_, libraries)| libraries.as_slice());
            #[cfg(not(feature = "native"))]
            let libs = None;
            #[cfg(feature = "native")]
            let root_off = elf::tls_root_offset_for(arch, natives.as_ref().map(|(image, _)| *image)).map_err(ExportError::Native)?;
            #[cfg(not(feature = "native"))]
            let root_off = elf::tls_root_offset_without_native(arch);
            let plan = elf::plan_for_arch_with_mode(arch, link_mode, libs, init_plan.has_inits());
            (plan, root_off | blaze_code::tls::ROOT_OWN, 0u64)
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => (pe::plan_for(), 0u64, 0u64),
    };
    // The Windows loader initializes static TLS for the executable and every new thread.
    // Explicit runtime plans still go through start_with_exit, which refuses them on Windows.
    let tls_plan = match program.tls {
        None if platform == Platform::WindowsArm64 && program.data.iter().any(|d| d.target.space == Space::Tls) => {
            Some(TlsPlan { descriptor: blaze_code::tls::windows_descriptor(), initial_root: 0 })
        }
        runtime => runtime.map(|t| TlsPlan { descriptor: t.descriptor, initial_root }),
    };
    let t_eh_room = runner.now_ns();
    let room = eh_room_with_par(&members, program.personality, platform, program.natives, runner)?;
    times.eh_room_ns = runner.now_ns().saturating_sub(t_eh_room);
    BrandedAlloc::scope(alloc, |balloc| {
    let (laid, text_plan) = lay_out_plan_par(
        &members,
        program.data,
        start.entry,
        program.profile,
        plan,
        room.checked_add(ver_tail).ok_or(ExportError::TooLarge { what: "unwind and producer", len: u64::MAX })?,
        tls_plan,
        init_plan,
        platform.is_x86_64(),
        incremental,
        balloc,
        runner,
        &mut times,
    )?;
    let laid = LinearGuard::new(laid, move |laid| with alloc = alloc { laid.free() });
    let text_plan = LinearGuard::new(text_plan, move |p| with alloc = alloc { p.free() });
    let debug_bytes = if let Some(info) = debug_lines {
        let image_base = match platform {
            Platform::MacosArm64 => macho::BASE,
            Platform::LinuxArm64 | Platform::LinuxX86_64 => 0,
            Platform::WindowsX86_64 | Platform::WindowsArm64 => pe::DEFAULT_EXE_IMAGE_BASE,
        };
        encode_debug_line_for_layout(info, &laid.placed, platform, image_base)
            .map_err(ExportError::DebugLine)?
    } else {
        Vec::new()
    };
    let debug_bytes = LinearGuard::new(debug_bytes, move |bytes| bytes.drop_with(alloc));
    let debug_line_bytes = debug_bytes.as_slice();
    let seed = program.profile.map_or([0u8; 32], |p| p.digest);
    let inputs_digest = if capture_slots { records_delta_inputs_digest_using(program) } else { [0; 32] };
    let mut tls_symbols = LinearGuard::new(Vec::<Symbol>::new(), move |v| v.drop_with(alloc));
    if capture_slots {
        for datum in program.data {
            if datum.target.space == Space::Tls {
                tls_symbols.push(datum.target.symbol);
            }
        }
        tls_symbols.sort_unstable();
        dedup_by(&mut tls_symbols, |a, b| a == b);
    }
    let mut image_len = 0;
    let mut slots = None;
    let mut capture = |image: &OutputImage<'_, S::Error>, len, aux_digest: [u8; 32], bound: usize, eh_functions| {
        image_len = len;
        if capture_slots {
            let ctx = SlotExportContext {
                aux_digest,
                inputs_digest,
                uuid_seed: seed,
                binary_uuid: [0; 16],
                bound_imports: u32::try_from(bound)
                    .map_err(|cause| ExportError::Integer { cause, what: "bound import count", len: usize_to_u64(bound) })?,
                eh_functions,
                tls_indices_at: text_plan.tls_indices_at(),
                tls_symbols: tls_symbols.as_slice(),
                raw_record_digests: None,
            };
            slots = Some(SlotTable::from_laid_with_context_and_reader(
                &laid, &members, &ctx, &text_plan, |offset, dst| image.read(offset, dst),
            )?);
        }
        Ok::<(), EmitError<S::Error>>(())
    };
    let (eh_functions, identity, bound, fn_got_rela_at) = match platform {
        Platform::MacosArm64 => {
            #[cfg(feature = "native")]
            let merged = LinearGuard::new(match LinearGuard::dismiss(natives) {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge(&laid, image, program.exports, libraries).map_err(ExportError::Native)?),
            }, move |merged| {
                if let Some(merged) = merged {
                    with alloc = alloc { merged.free() }
                }
            });
            #[cfg(feature = "native")]
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                (None, None | Some(_)) | (Some(_), None) => None,
            };
            #[cfg(not(feature = "native"))]
            let outside = None;
            #[cfg(not(feature = "native"))]
            let merged = None;
            let t_eh = runner.now_ns();
            let eh = LinearGuard::new(
                eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), runner)?,
                move |eh| with alloc = alloc { eh.free() },
            );
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let bound = count_bound_imports(
                &laid,
                platform,
                false,
                #[cfg(feature = "native")]
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                #[cfg(feature = "native")]
                merged.as_ref().map_or(0, |m| m.imports()),
                #[cfg(not(feature = "native"))]
                &[],
                #[cfg(not(feature = "native"))]
                0,
            )?;
            let aux_digest = if capture_slots {
                macho::macho_aux_digest(&eh, program.symbol_names, program.name, alloc)
            } else {
                [0; 32]
            };
            let mut observed = ObservedImageSink {
                sink,
                observe: |image: &OutputImage<'_, S::Error>, len| capture(image, len, aux_digest, bound, eh.functions),
            };
            let identity = macho::write_native_with_producer_direct_par_into_sink(
                &laid,
                &members,
                &text_plan,
                &eh,
                debug_line_bytes,
                #[cfg(feature = "native")]
                merged.as_ref(),
                #[cfg(not(feature = "native"))]
                merged,
                program.symbol_names,
                program.name,
                producer,
                &seed,
                &mut observed,
                runner,
                &mut times,
                plant,
            ).map_err(EmitError::Storage)??;
            (eh.functions, identity, bound, 0)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            #[cfg(feature = "native")]
            let merged = LinearGuard::new(match LinearGuard::dismiss(natives) {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge_elf(&laid, image, program.exports, libraries).map_err(ExportError::Native)?),
            }, move |merged| {
                if let Some(merged) = merged {
                    with alloc = alloc { merged.free() }
                }
            });
            #[cfg(feature = "native")]
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                (None, None | Some(_)) | (Some(_), None) => None,
            };
            #[cfg(not(feature = "native"))]
            let outside = None;
            #[cfg(not(feature = "native"))]
            let merged = None;
            let t_eh = runner.now_ns();
            let eh = LinearGuard::new(
                eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), runner)?,
                move |eh| with alloc = alloc { eh.free() },
            );
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let bound = count_bound_imports(
                &laid,
                platform,
                false,
                #[cfg(feature = "native")]
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                #[cfg(feature = "native")]
                merged.as_ref().map_or(0, |m| m.imports()),
                #[cfg(not(feature = "native"))]
                &[],
                #[cfg(not(feature = "native"))]
                0,
            )?;
            let mut observed = ObservedImageSink {
                sink,
                observe: |image: &OutputImage<'_, S::Error>, len| capture(image, len, [0; 32], bound, eh.functions),
            };
            let (identity, fn_got_rela_at) = elf::write_native_with_producer_for_direct_par_into_sink(
                arch,
                link_mode,
                &laid,
                &members,
                &text_plan,
                &eh,
                debug_line_bytes,
                #[cfg(feature = "native")]
                merged.as_ref(),
                #[cfg(not(feature = "native"))]
                merged,
                producer,
                &seed,
                &mut observed,
                runner,
                &mut times,
                plant,
            ).map_err(EmitError::Storage)??;
            (eh.functions, identity, bound, fn_got_rela_at)
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => {
            #[cfg(feature = "native")]
            drop(natives);
            let arch = pe::PeArch::of_platform(platform).ok_or(ExportError::UnsupportedPlatform)?;
            let bound = count_bound_imports(&laid, platform, false, &[], 0)?
                .checked_sub(text_plan.arm64_runtime.len())
                .ok_or(ExportError::PeEmit(pe::PeEmitError::RelocOutOfBounds))?;
            let mut observed = ObservedImageSink {
                sink,
                observe: |image: &OutputImage<'_, S::Error>, len| capture(image, len, [0; 32], bound, 0),
            };
            let (unwind_fns, identity) = pe::write_laid_par_into_sink(
                arch,
                arm64_personality,
                &laid,
                &members,
                &text_plan,
                &seed,
                &mut observed,
                runner,
                &mut times,
            )
            .map_err(EmitError::Storage)??;
            (unwind_fns, identity, bound, 0)
        }
    };
    if let Some(slots) = slots.as_mut() {
        slots.set_image_metadata(platform, incremental.enabled, usize_to_u64(image_len), identity, fn_got_rela_at)?;
    }
    let exported = summarize_exported(program.panic, program.profile, platform, &laid, text_plan.icf, eh_functions, bound, image_len, identity)?;
    Ok((exported, times, slots))
    })
}

/// Exports `program` (`bzcode10`) as a native shared library (`MH_DYLIB` on macOS arm64, ad-hoc
/// signed; `ET_DYN` `.so` on Linux arm64 / x86-64) exporting `exported_symbols`.
pub fn export_records_dylib_par<R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'_> {
    export_records_dylib_par_with_sections(program, &[], platform, exported_symbols, install_name, out, runner)
}

/// Parallel [`export_records_dylib_with_sections`].
pub fn export_records_dylib_par_with_sections<R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'_> {
    with_export_output(out, |out| {
        export_records_dylib_inner(program, sections, platform, exported_symbols, install_name, out, runner)
    })
}

pub(crate) fn export_records_dylib_inner<'a, R: ExportRunner>(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> using alloc: Alloc<'a> {
    let mut times = ExportLinkTimes::default();
    if platform == Platform::WindowsArm64 && program.panic == Panic::Unwind {
        return Err(ExportError::PeEmit(pe::PeEmitError::UnsupportedArm64PanicUnwind));
    }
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
    if let Some(tls) = program.tls.filter(|tls| !has(tls.ender)) {
        return Err(ExportError::TlsEnderNotPlaced { ender: tls.ender });
    }
    let tls_init_rec = LinearGuard::new(
        match program.tls {
            Some(tls) => Some(tls_init_only(tls, platform)?),
            None => None,
        },
        move |record| {
            if let Some((_, bytes)) = record {
                bytes.drop_with(alloc);
            }
        },
    );
    let tls_init_sym = tls_init_rec.as_ref().map(|(sym, _)| *sym);
    let pinned_exports = LinearGuard::new(
        sorted_pinned_symbols(program.exports, exported_symbols, &[])?, move |v| v.drop_with(alloc),
    );
    let init_plan = InitPlan::for_export(program, tls_init_sym, platform, sections, pinned_exports.as_slice())?;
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

    let mut members = LinearGuard::new(
        combined_vec::<Member<'_>>(program.functions.len(), usize::from(tls_init_rec.is_some()), "export members")?,
        move |v| v.drop_with(alloc));
    for f in program.functions {
        members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
    }
    if let Some((sym, bytes)) = tls_init_rec.as_ref() {
        let view = read_record(bytes.as_slice()).map_err(|error| ExportError::Record { symbol: *sym, error })?;
        members.push(Member { symbol: *sym, record: view, tier: None });
    }

    #[cfg(feature = "native")]
    let natives = LinearGuard::new(match (program.natives, platform) {
        (None, Platform::MacosArm64 | Platform::LinuxArm64 | Platform::LinuxX86_64
            | Platform::WindowsX86_64 | Platform::WindowsArm64) => None,
        (Some(image), Platform::MacosArm64) => {
            if image.platform != NativePlatform::MacosArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxArm64) => {
            if image.platform != NativePlatform::LinuxArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxX86_64) => {
            if image.platform != NativePlatform::LinuxX86_64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image).map_err(ExportError::Native)?))
        }
        (Some(_), Platform::WindowsX86_64 | Platform::WindowsArm64) => {
            return Err(ExportError::Native(MergeError::Platform));
        }
    }, move |natives| {
        if let Some((_, libraries)) = natives {
            libraries.drop_with_alloc_elems(alloc);
        }
    });
    let (plan, initial_root, ver_tail) = match platform {
        Platform::MacosArm64 => {
            let (extra_const, extra_data) = count_macho_custom_sections(program.data, sections)?;
            let ver_tail = u64::try_from(producer.len().saturating_add(1))
                .map_err(|cause| ExportError::Integer { cause, what: "__TEXT,__blaze_ver", len: u64::MAX })?;
            #[cfg(feature = "native")]
            let libraries = natives.as_ref().map(|(_, libraries)| libraries.as_slice());
            #[cfg(not(feature = "native"))]
            let libraries = None;
            (
                macho::plan_for_dylib_with_sections(install_name, libraries, extra_const, extra_data),
                0u64,
                ver_tail,
            )
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            #[cfg(feature = "native")]
            let libs = natives.as_ref().map(|(_, libraries)| libraries.as_slice());
            #[cfg(not(feature = "native"))]
            let libs = None;
            #[cfg(feature = "native")]
            let root_off = elf::tls_root_offset_for(arch, natives.as_ref().map(|(image, _)| *image)).map_err(ExportError::Native)?;
            #[cfg(not(feature = "native"))]
            let root_off = elf::tls_root_offset_without_native(arch);
            let plan = elf::plan_for_arch(arch, libs, init_plan.has_inits());
            (plan, root_off | blaze_code::tls::ROOT_OWN, 0u64)
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => (pe::plan_for(), 0u64, 0u64),
    };
    let tls_plan = program.tls.map(|t| TlsPlan { descriptor: t.descriptor, initial_root });
    let t_eh_room = runner.now_ns();
    let room = eh_room_with_par(&members, program.personality, platform, program.natives, runner)?;
    times.eh_room_ns = runner.now_ns().saturating_sub(t_eh_room);
    BrandedAlloc::scope(alloc, |balloc| {
    let (laid, text_plan) = lay_out_plan_par(
        &members,
        program.data,
        layout_entry,
        program.profile,
        plan,
        room.checked_add(ver_tail).ok_or(ExportError::TooLarge { what: "unwind and producer", len: u64::MAX })?,
        tls_plan,
        init_plan,
        platform.is_x86_64(),
        IncrementalLayoutConfig::COMPACT,
        balloc,
        runner,
        &mut times,
    )?;
    let laid = LinearGuard::new(laid, move |laid| with alloc = alloc { laid.free() });
    let text_plan = LinearGuard::new(text_plan, move |p| with alloc = alloc { p.free() });

    // Resolve every requested `(c_name, Symbol)` to its placed function or static/vtable address.
    let mut fn_homes = LinearGuard::new(
        Map::<Symbol, Option<u64>>::try_with_capacity(exported_symbols.len())
            .map_err(|cause| ExportError::Allocation { what: "export addresses", cause })?,
        move |m| m.drop_with(alloc),
    );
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
    let mut resolved = LinearGuard::new(
        Vec::<(&str, u64, bool)>::try_with_capacity(exported_symbols.len())
            .map_err(|cause| ExportError::Allocation { what: "resolved exports", cause })?,
        move |v| v.drop_with(alloc),
    );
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
        if let (Some(a), Some(b)) = (pair.first(), pair.get(1)) {
            if a.0 == b.0 {
                return Err(ExportError::InvalidExportName { what: "duplicate dylib exported symbol name" });
            }
        }
    }

    let seed = program.profile.map_or([0u8; 32], |p| p.digest);
    let identifier = if program.name.is_empty() { install_name } else { program.name };
    let (eh_functions, identity, bound) = match platform {
        Platform::MacosArm64 => {
            #[cfg(feature = "native")]
            let merged = LinearGuard::new(match LinearGuard::dismiss(natives) {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge(&laid, image, program.exports, libraries).map_err(ExportError::Native)?),
            }, move |merged| {
                if let Some(merged) = merged {
                    with alloc = alloc { merged.free() }
                }
            });
            #[cfg(feature = "native")]
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                (None, None | Some(_)) | (Some(_), None) => None,
            };
            #[cfg(not(feature = "native"))]
            let outside = None;
            #[cfg(not(feature = "native"))]
            let merged = None;
            let t_eh = runner.now_ns();
            let eh = LinearGuard::new(
                eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), runner)?,
                move |eh| with alloc = alloc { eh.free() },
            );
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            // macOS C ABI: Apple's `dlsym(handle, c_name)` always prepends `_` when searching
            // `LC_DYLD_EXPORTS_TRIE`, so every exported C symbol name gets a single leading `_`.
            let mut prefixed_names = LinearGuard::new(
                Vec::<String>::try_with_capacity(resolved.len())
                    .map_err(|cause| ExportError::Allocation { what: "export names", cause })?,
                move |v| v.drop_with_alloc_elems(alloc));
            for &(c_name, _, _) in resolved.iter() {
                let len = c_name.len().checked_add(1).ok_or(ExportError::TooLarge {
                    what: "prefixed export name", len: u64::MAX,
                })?;
                let mut s = String::try_with_capacity(len)
                    .map_err(|cause| ExportError::Allocation { what: "prefixed export name", cause })?;
                s.push('_');
                s.push_str(c_name);
                prefixed_names.push(s);
            }
            let mut macho_exports = LinearGuard::new(
                Vec::<macho::DylibExport<'_>>::try_with_capacity(resolved.len())
                    .map_err(|cause| ExportError::Allocation { what: "Mach-O exports", cause })?,
                move |v| v.drop_with(alloc));
            for (name, &(_, at, _)) in prefixed_names.iter().zip(resolved.iter()) {
                macho_exports.push(macho::DylibExport { name: name.as_bytes(), at });
            }
            let identity = macho::write_dylib_direct_par(
                &laid,
                &members,
                &text_plan,
                &eh,
                #[cfg(feature = "native")]
                merged.as_ref(),
                #[cfg(not(feature = "native"))]
                merged,
                program.symbol_names,
                identifier,
                install_name,
                &macho_exports,
                producer,
                &seed,
                out,
                runner,
                &mut times,
            )?;
            let bound = count_bound_imports(
                &laid,
                Platform::MacosArm64,
                true,
                #[cfg(feature = "native")]
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                #[cfg(feature = "native")]
                merged.as_ref().map_or(0, |m| m.imports()),
                #[cfg(not(feature = "native"))]
                &[],
                #[cfg(not(feature = "native"))]
                0,
            )?;
            (eh.functions, identity, bound)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let arch = elf::ElfArch::of_platform(platform);
            #[cfg(feature = "native")]
            let merged = LinearGuard::new(match LinearGuard::dismiss(natives) {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge_elf(&laid, image, program.exports, libraries).map_err(ExportError::Native)?),
            }, move |merged| {
                if let Some(merged) = merged {
                    with alloc = alloc { merged.free() }
                }
            });
            #[cfg(feature = "native")]
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                (None, None | Some(_)) | (Some(_), None) => None,
            };
            #[cfg(not(feature = "native"))]
            let outside = None;
            #[cfg(not(feature = "native"))]
            let merged = None;
            let t_eh = runner.now_ns();
            let eh = LinearGuard::new(
                eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), runner)?,
                move |eh| with alloc = alloc { eh.free() },
            );
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let mut elf_exports = LinearGuard::new(
                Vec::<elf::ElfExport<'_>>::try_with_capacity(resolved.len())
                    .map_err(|cause| ExportError::Allocation { what: "ELF exports", cause })?,
                move |v| v.drop_with(alloc),
            );
            for &(name, at, is_func) in resolved.iter() {
                elf_exports.push(elf::ElfExport { name, at, is_func });
            }
            let identity = elf::write_dylib_for_direct_par(
                arch,
                &laid,
                &members,
                &text_plan,
                &eh,
                #[cfg(feature = "native")]
                merged.as_ref(),
                #[cfg(not(feature = "native"))]
                merged,
                install_name,
                &elf_exports,
                producer,
                &seed,
                out,
                runner,
                &mut times,
            )?;
            let bound = count_bound_imports(
                &laid,
                platform,
                true,
                #[cfg(feature = "native")]
                merged.as_ref().map_or(&[], |m| m.direct.as_slice()),
                #[cfg(feature = "native")]
                merged.as_ref().map_or(0, |m| m.imports()),
                #[cfg(not(feature = "native"))]
                &[],
                #[cfg(not(feature = "native"))]
                0,
            )?;
            (eh.functions, identity, bound)
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => {
            #[cfg(feature = "native")]
            drop(natives);
            let arch = pe::PeArch::of_platform(platform).ok_or(ExportError::UnsupportedPlatform)?;
            let mut pe_exports = LinearGuard::new(
                Vec::<(&str, u64)>::try_with_capacity(resolved.len())
                    .map_err(|cause| ExportError::Allocation { what: "PE exports", cause })?,
                move |v| v.drop_with(alloc),
            );
            for &(name, at, _) in resolved.iter() {
                pe_exports.push((name, at));
            }
            let (unwind_fns, identity) = pe::write_dylib_laid_par(
                arch,
                &laid,
                &members,
                &text_plan,
                install_name,
                &pe_exports,
                &seed,
                out,
                runner,
                &mut times,
            )?;
            let bound = count_bound_imports(&laid, platform, true, &[], 0)?
                .checked_sub(text_plan.arm64_runtime.len())
                .ok_or(ExportError::PeEmit(pe::PeEmitError::RelocOutOfBounds))?;
            (unwind_fns, identity, bound)
        }
    };
    let exported = summarize_exported(program.panic, program.profile, platform, &laid, text_plan.icf, eh_functions, bound, out.len(), identity)?;
    Ok((exported, times))
    })
}

fn combined_vec<T>(a: usize, b: usize, what: &'static str) -> Result<Vec<T>, ExportError> using alloc: Alloc<'_> {
    let count = a.checked_add(b).ok_or(ExportError::TooLarge { what, len: u64::MAX })?;
    Vec::try_with_capacity(count).map_err(|cause| ExportError::Allocation { what, cause })
}

#[cfg(test)]
#[test]
fn combined_vec_rejects_count_and_allocation_overflow() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let count = combined_vec::<u8>(usize::MAX, 1, "count").map(move |v| v.drop_with(alloc));
        assert!(matches!(count, Err(ExportError::TooLarge { .. })));
        let layout = combined_vec::<Symbol>(usize::MAX / 2, 0, "layout").map(move |v| v.drop_with(alloc));
        assert!(matches!(layout, Err(ExportError::Allocation {
            cause: blaze_own::AllocFailure::CapacityOverflow { .. }, ..
        })));
        let Ok(storage) = combined_vec::<Symbol>(1, 2, "layout") else {
            panic!("failed to allocate space for three symbols");
        };
        let symbols = LinearGuard::new(storage, move |v| v.drop_with(alloc));
        assert!(symbols.capacity() >= 3);
    }
}

fn sorted_pinned_symbols(
    exports: &[CExport<'_>],
    exported_symbols: &[(&str, Symbol)],
    pinned: &[Symbol],
) -> Result<Vec<Symbol>, ExportError> using alloc: Alloc<'_> {
    let count = exports.len().checked_add(exported_symbols.len())
        .ok_or(ExportError::TooLarge { what: "export symbols", len: u64::MAX })?;
    let mut symbols = combined_vec::<Symbol>(count, pinned.len(), "pinned symbols")?;
    symbols.extend_from_slice(pinned);
    for export in exports {
        symbols.push(export.symbol);
    }
    for &(_, symbol) in exported_symbols {
        symbols.push(symbol);
    }
    symbols.sort_unstable();
    dedup_by(&mut symbols, |a, b| a == b);
    Ok(symbols)
}

fn summarize_exported(
    panic: Panic,
    profile: Option<Profile<'_>>,
    platform: Platform,
    laid: &crate::layout::Laid<'_, '_>,
    icf: crate::icf::IcfStats,
    eh_functions: u32,
    bound: usize,
    out_len: usize,
    identity: [u8; 16],
) -> Result<Exported, ExportError> {
    let panics = panics_of(panic, eh_functions);
    // Every report counter is bounded by the total number of placements.
    u32::try_from(laid.placed.len()).map_err(|cause| ExportError::Integer {
        cause, what: "placement count", len: usize_to_u64(laid.placed.len()),
    })?;
    let (mut functions, mut fast, mut optimized, mut made) = (0u32, 0u32, 0u32, 0u32);
    let mut folded = 0u32;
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
    let imports = u32::try_from(bound).map_err(|cause| ExportError::Integer { cause, what: "bound import count", len: usize_to_u64(bound) })?;
    let len = u64::try_from(out_len).map_err(|cause| ExportError::Integer { cause, what: "output length", len: u64::MAX })?;
    Ok(Exported {
        platform,
        functions,
        folded,
        icf_merged_fns: icf.icf_merged_fns,
        icf_param_merged_fns: icf.icf_param_merged_fns,
        rodata_deduped_bytes: icf.rodata_deduped_bytes,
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

// Limit both metadata readers to the declared command area and each command's own bytes.
struct MachoCommands<'a> {
    count: u32,
    rest: &'a [u8],
}

impl<'a> MachoCommands<'a> {
    fn new(bytes: &'a [u8]) -> Option<Self> {
        if rd_u32(bytes, 0)? != macho::MH_MAGIC_64 {
            return None;
        }
        let count = rd_u32(bytes, 16)?;
        let size = usize::try_from(rd_u32(bytes, 20)?).ok()?;
        let rest = bytes.get(32..)?.get(..size)?;
        Some(Self { count, rest })
    }

    fn next(&mut self) -> Option<(u32, &'a [u8])> {
        self.count = self.count.checked_sub(1)?;
        let kind = rd_u32(self.rest, 0)?;
        let len = usize::try_from(rd_u32(self.rest, 4)?).ok()?;
        if len < 8 || len % 8 != 0 {
            return None;
        }
        let command = self.rest.get(..len)?;
        self.rest = self.rest.get(len..)?;
        Some((kind, command))
    }
}

fn producer_at(bytes: &[u8], offset: usize, len: usize) -> Option<&str> {
    let raw = bytes.get(offset..)?.get(..len)?;
    core::str::from_utf8(raw.split(|&b| b == 0).next()?).ok()
}

/// Reads back the compiler provenance stamp embedded by `blaze-export` from any Mach-O
/// (`__TEXT,__blaze_ver`, executable or dylib) or ELF (`.comment`, executable or shared object)
/// image. Returns `None` if `bytes` is not a recognized image or carries no valid UTF-8 stamp.
pub fn read_producer(bytes: &[u8]) -> Option<&str> {
    if let Some(mut commands) = MachoCommands::new(bytes) {
        let mut producer = None;
        while commands.count != 0 {
            let (kind, command) = commands.next()?;
            if kind != macho::LC_SEGMENT_64 {
                continue;
            }
            let count = usize::try_from(rd_u32(command, 64)?).ok()?;
            let sections = command.get(72..)?;
            if sections.len() != count.checked_mul(80)? {
                return None;
            }
            if !eq_name16(command.get(8..24)?, b"__TEXT") {
                continue;
            }
            for section in sections.chunks_exact(80) {
                if eq_name16(section.get(..16)?, macho::BLAZE_VER_SECTION.as_bytes()) {
                    let size = usize::try_from(rd_u64(section, 40)?).ok()?;
                    let offset = usize::try_from(rd_u32(section, 48)?).ok()?;
                    let file = usize::try_from(rd_u64(command, 40)?).ok()?;
                    let span = usize::try_from(rd_u64(command, 48)?).ok()?;
                    if producer.is_some() || !eq_name16(section.get(16..32)?, b"__TEXT")
                        || file.checked_add(span)? > bytes.len()
                        || offset.checked_sub(file)?.checked_add(size)? > span
                    {
                        return None;
                    }
                    producer = Some(producer_at(bytes, offset, size)?);
                }
            }
        }
        return if commands.rest.is_empty() { producer } else { None };
    }

    if bytes.starts_with(b"\x7fELF\x02\x01") {
        let shoff = usize::try_from(rd_u64(bytes, 40)?).ok()?;
        let shentsize = usize::from(rd_u16(bytes, 58)?);
        let shnum = usize::from(rd_u16(bytes, 60)?);
        let shstrndx = usize::from(rd_u16(bytes, 62)?);
        if shoff == 0 || shentsize < 64 || shnum == 0 || shstrndx >= shnum {
            return None;
        }
        let sections = bytes.get(shoff..)?.get(..shnum.checked_mul(shentsize)?)?;
        let shstr_hdr = sections.chunks_exact(shentsize).nth(shstrndx)?;
        let shstr_off = usize::try_from(rd_u64(shstr_hdr, 24)?).ok()?;
        let shstr_size = usize::try_from(rd_u64(shstr_hdr, 32)?).ok()?;
        let shstrtab = bytes.get(shstr_off..shstr_off.checked_add(shstr_size)?)?;
        if shstrtab.last() != Some(&0) {
            return None;
        }
        for hdr in sections.chunks_exact(shentsize) {
            let name_off = usize::try_from(rd_u32(hdr, 0)?).ok()?;
            let tail = shstrtab.get(name_off..)?;
            if tail.starts_with(b".comment\0") {
                let off = usize::try_from(rd_u64(hdr, 24)?).ok()?;
                let size = usize::try_from(rd_u64(hdr, 32)?).ok()?;
                return producer_at(bytes, off, size);
            }
        }
    }
    None
}

/// Reads the 16-byte `LC_UUID` from a 64-bit Mach-O binary (`MH_MAGIC_64`), returning `None` if
/// `bytes` is malformed or lacks a valid `LC_UUID` load command.
pub fn read_macho_uuid(bytes: &[u8]) -> Option<[u8; 16]> {
    let mut commands = MachoCommands::new(bytes)?;
    let mut uuid: Option<[u8; 16]> = None;
    while commands.count != 0 {
        let (kind, command) = commands.next()?;
        if kind == macho::LC_UUID {
            if uuid.is_some() || command.len() != 24 {
                return None;
            }
            let mut value = [0u8; 16];
            value.copy_from_slice(command.get(8..)?);
            uuid = Some(value);
        }
    }
    if commands.rest.is_empty() { uuid } else { None }
}

#[cfg(test)]
#[test]
fn uuid_requires_one_complete_command_table() {
    use crate::bytes::set32;

    let mut image = [0u8; 80];
    set32(&mut image, 0, macho::MH_MAGIC_64);
    set32(&mut image, 16, 1);
    set32(&mut image, 20, 24);
    set32(&mut image, 32, macho::LC_UUID);
    set32(&mut image, 36, 24);
    assert_eq!(read_macho_uuid(&image), Some([0; 16]));
    set32(&mut image, 16, 2);
    assert_eq!(read_macho_uuid(&image), None);
    set32(&mut image, 20, 48);
    set32(&mut image, 56, macho::LC_UUID);
    set32(&mut image, 60, 24);
    assert_eq!(read_macho_uuid(&image), None);
}

const DELTA_INPUTS_DOMAIN: &str = "blaze-export delta program inputs 2";

#[cfg(feature = "native")]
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

/// Counts how many functions in `functions` share an identical [`blaze_tier::record::StencilDigest`]
/// with an earlier function (`functions.len() - unique_stencils`), recognizing identical-stencil
/// generic monomorphizations (e.g. `Vec<*const A>` vs `Vec<*const B>`) eligible for stencil sharing.
pub fn count_shared_stencils(functions: &[RecordFunction<'_>], alloc: Alloc<'_>) -> usize {
    with alloc = alloc {
        if functions.len() < 2 {
            return 0;
        }
        let mut members = Vec::with_capacity(functions.len());
        for f in functions {
            members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
        }
        let duplicates = layout_count_shared_stencils(members.as_slice(), alloc);
        members.free();
        duplicates
    }
}

/// Deterministic BLAKE3 digest of a raw `RecordView::bytes()` record for `O(1)` delta diffing
/// against a persisted [`SlotTable`].
pub fn raw_record_digest(bytes: &[u8]) -> [u8; 32] {
    hash_raw_record(bytes)
}

/// Computes the deterministic non-function-body inputs digest for a unified [`RecordsProgramIn`].
pub fn records_delta_inputs_digest(program: &RecordsProgramIn<'_>, alloc: Alloc<'_>) -> [u8; 32] {
    with alloc = alloc { records_delta_inputs_digest_using(program) }
}

fn records_delta_inputs_digest_using(program: &RecordsProgramIn<'_>) -> [u8; 32] using alloc: Alloc<'_> {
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

    #[cfg(not(feature = "native"))]
    h.update(&[0]);
    #[cfg(feature = "native")]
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

    let mut exports_sorted = LinearGuard::new(Vec::<(&[u8], Symbol)>::with_capacity(program.exports.len()), move |v| v.drop_with(alloc));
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

    // The bootstrap rebase precedes the user initializers and can change independently.
    match program.bootstrap_init {
        None => { h.update(&[0]); }
        Some(symbol) => {
            h.update(&[1]);
            h.update(&symbol.0);
        }
    }
    let mut inits_sorted = LinearGuard::new(Vec::<InitStatic>::with_capacity(program.inits.len()), move |v| v.drop_with(alloc));
    inits_sorted.extend_from_slice(program.inits);
    inits_sorted.sort_unstable_by(|a, b| {
        a.priority
            .unwrap_or(u32::MAX)
            .cmp(&b.priority.unwrap_or(u32::MAX))
            .then_with(|| a.symbol.cmp(&b.symbol))
            .then_with(|| a.priority.cmp(&b.priority))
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

    let mut sym_names = LinearGuard::new(Vec::<(Symbol, &str)>::with_capacity(program.symbol_names.len()), move |v| v.drop_with(alloc));
    for &(sym, name) in program.symbol_names {
        if !name.is_empty() {
            sym_names.push((sym, name));
        }
    }
    sym_names.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
    dedup_by(&mut sym_names, |a, b| a.0 == b.0);
    h.update(&u64::try_from(sym_names.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(sym, name) in sym_names.iter() {
        h.update(&sym.0);
        h.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
        h.update(name.as_bytes());
    }

    let mut data_order = LinearGuard::new(Vec::<usize>::with_capacity(program.data.len()), move |v| v.drop_with(alloc));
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
        h.update(&[d.target.space.wire_byte()]);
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
                    h.update(&[1, t.space.wire_byte()]);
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
/// binary in place and the caller must run a full [`export_records_par`] (Rule 3: never silently corrupt).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeltaRefusal {
    Integer { what: &'static str, error: core::num::TryFromIntError },
    GotStub { symbol: Symbol, error: ExportError },
    Relocation { symbol: Symbol, error: ExportError },
    /// The image length or format identity does not match the baseline.
    ImageMismatch,
    /// The slot table records an interrupted patch commit.
    PatchInProgress,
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
    /// A changed function's unwind metadata changed, or a function grew past its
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
    /// A changed function's ABI signature digest does not match the baseline slot's `abi_hash`.
    AbiMismatch { symbol: Symbol, expected: [u8; 32], actual: [u8; 32] },
    /// The existing Mach-O binary failed header, `LC_UUID`, `__TEXT,__text`, or
    /// `LC_CODE_SIGNATURE` validation.
    MachoPatchRefused(PatchSkipReason),
}

impl fmt::Display for DeltaRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DeltaRefusal::Integer { what, error } => write!(f, "{what}: {error}"),
            DeltaRefusal::GotStub { symbol, error } => write!(f, "GOT stub for {symbol}: {error}"),
            DeltaRefusal::Relocation { symbol, error } => write!(f, "relocation for {symbol}: {error}"),
            DeltaRefusal::ImageMismatch => write!(f, "image length or identity does not match the baseline SlotTable"),
            DeltaRefusal::PatchInProgress => write!(f, "the baseline SlotTable records a patch commit in progress"),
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
            DeltaRefusal::AbiMismatch { symbol, expected, actual } => {
                let exp_s = blaze_hex::Hex(expected.get(..8).ok_or(fmt::Error)?);
                let act_s = blaze_hex::Hex(actual.get(..8).ok_or(fmt::Error)?);
                write!(f, "function {symbol} ABI hash mismatch (baseline {exp_s}.., new {act_s}..)")
            }
            DeltaRefusal::MachoPatchRefused(reason) => write!(f, "Mach-O in-place patch refused: {reason}"),
        }
    }
}

impl core::error::Error for DeltaRefusal {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Integer { error, .. } = self {
            Some(error)
        } else if let Self::GotStub { error, .. } | Self::Relocation { error, .. } = self {
            Some(error)
        } else {
            None
        }
    }
}

/// Outcome of [`export_records_par_macho_delta`] / [`export_records_macho_delta`].
/// Release the result or its extracted bytes with the allocator used for the patch.
#[cfg_attr(
    not(mblaze),
    expect(clippy::large_enum_variant, reason = "Keep the patched bytes and slot table by value on the hot path")
)]
pub enum DeltaResult<'a> {
    /// Delta patch succeeded: `bytes` is a complete, valid, ad-hoc re-signed Mach-O executable;
    /// `updated_slots` is the refreshed [`SlotTable`]; `touched_pages` is the exact count of
    /// `4 KiB` pages re-hashed in `LC_CODE_SIGNATURE`.
    Patched {
        bytes: Vec<u8>,
        updated_slots: SlotTable<'a>,
        touched_pages: usize,
    },
    /// In-place delta patch could not safely apply; caller must run a full [`export_records_par`].
    RequiresFullLink(DeltaRefusal),
}

impl<'a> DropWith<Alloc<'a>> for DeltaResult<'a> {
    fn drop_with(self, alloc: Alloc<'a>) {
        if let Self::Patched { bytes, .. } = self {
            bytes.drop_with(alloc);
        }
    }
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
        DeltaSlotRelocError::Encoding(error) => DeltaRefusal::Relocation { symbol, error },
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
    runner: &R,
) -> Result<DeltaResult<'a>, ExportError> using alloc: Alloc<'a> {
    if prev_slots.commit_state() == crate::layout::PatchCommitState::InProgress {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::PatchInProgress));
    }
    if prev_slots.is_incremental_padded() || prev_slots.platform() != Platform::MacosArm64 {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
    }
    if prev_binary.is_empty() {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::MachoPatchRefused(
            PatchSkipReason::MissingExistingImage,
        )));
    }
    if prev_slots.image_len() != 0 && prev_slots.image_len() != usize_to_u64(prev_binary.len()) {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
    }
    let expected_uuid = prev_slots.binary_uuid();
    if expected_uuid != [0u8; 16] && read_macho_uuid(prev_binary) != Some(expected_uuid) {
        return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::MachoPatchRefused(
            PatchSkipReason::HeaderOrLoadCommandMismatch,
        )));
    }

    // Sort `changed` deterministically by symbol and refuse duplicates.
    let mut order = LinearGuard::new(
        Vec::<usize>::try_with_capacity(changed.len())
            .map_err(|cause| ExportError::Allocation { what: "delta order", cause })?,
        move |v| v.drop_with(alloc),
    );
    for idx in 0..changed.len() {
        order.push(idx);
    }
    order.sort_unstable_by(|&a, &b| {
        let sa = changed.get(a).map(|&(s, _)| s);
        let sb = changed.get(b).map(|&(s, _)| s);
        sa.cmp(&sb)
    });
    for win in order.as_slice().windows(2) {
        if let [a, b] = *win {
            if let (Some(&(sa, _)), Some(&(sb, _))) = (changed.get(a), changed.get(b)) {
                if sa == sb {
                    return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: sa }));
                }
            }
        }
    }

    // Pre-validate every changed function's slot fit, unwind compatibility, and alignment, and
    // lay out disjoint byte slices for parallel ARM64 relocation.
    let mut prepared = LinearGuard::new(
        Vec::<PreparedDelta<'_>>::try_with_capacity(order.len())
            .map_err(|cause| ExportError::Allocation { what: "delta slots", cause })?,
        move |v| v.drop_with(alloc),
    );
    let mut splits = LinearGuard::new(
        Vec::<usize>::try_with_capacity(order.len().saturating_add(1))
            .map_err(|cause| ExportError::Allocation { what: "delta splits", cause })?,
        move |v| v.drop_with(alloc),
    );
    splits.push(0);
    let mut total_staging = 0usize;

    for &idx in order.iter() {
        let Some(&(symbol, record)) = changed.get(idx) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
        };
        let Some(slot_idx) = prev_slots.slot_index(symbol) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::FunctionNotInSlots { symbol }));
        };
        let Some(&prev_slot) = prev_slots.slots().get(slot_idx) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::FunctionNotInSlots { symbol }));
        };
        let Some(meta) = prev_slots.slot_meta(slot_idx) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
        };
        if prev_slot.shared_slot {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::FoldedSlotShared { symbol }));
        }
        if meta.has_interior_incoming {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        }
        if record.position_slots() != 0 {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnresolvedPosition { symbol }));
        }
        if !record.relro().is_empty() || record.words() != 0 || hash_record_relro(record) != meta.relro_digest {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelroNotSupported { symbol }));
        }
        let new_len = match u64::try_from(record.code().len()) {
            Ok(value) => value,
            Err(error) => return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::Integer {
                what: "new code length", error,
            })),
        };
        if new_len > prev_slot.slot_cap {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::SlotOverflow {
                symbol,
                need: new_len,
                have: prev_slot.slot_cap,
            }));
        }
        if hash_record_unwind(record) != meta.unwind_digest
            || (meta.has_unwind && new_len > meta.baseline_code_len)
        {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::UnwindChanged { symbol }));
        }
        let actual_abi = crate::layout::compute_record_abi_hash(symbol, record, None);
        if actual_abi != prev_slot.abi_hash {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::AbiMismatch {
                symbol,
                expected: prev_slot.abi_hash,
                actual: actual_abi,
            }));
        }
        if let Err(reason) = crate::inplace_patch::validate_fixed_relocations(prev_slots, symbol, record) {
            return Ok(DeltaResult::RequiresFullLink(reason));
        }
        if (new_len | prev_slot.code_len | prev_slot.at) % 4 != 0 {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        }
        if crate::inplace_patch::image_range(prev_binary, prev_slot.at, prev_slot.code_len)
            .map(hash_fn_code) != Some(prev_slot.code_digest)
        {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
        }
        let write_len_u64 = new_len.max(prev_slot.code_len);
        if write_len_u64 > prev_slot.slot_cap {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::SlotOverflow {
                symbol,
                need: write_len_u64,
                have: prev_slot.slot_cap,
            }));
        }
        let write_len = match usize::try_from(write_len_u64) {
            Ok(value) => value,
            Err(error) => return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::Integer {
                what: "slot write length", error,
            })),
        };
        let Some(next_total) = total_staging.checked_add(write_len) else {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }));
        };
        // The writes must be disjoint ranges of this image, even for growing slots.
        if next_total > prev_binary.len()
            || crate::inplace_patch::image_range(prev_binary, prev_slot.at, write_len_u64).is_none()
        {
            return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
        }
        total_staging = next_total;
        splits.push(total_staging);
        let raw_digest = hash_raw_record(record.bytes());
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
    let mut staging = LinearGuard::new(
        Vec::<u8>::try_from_elem(0u8, total_staging)
            .map_err(|cause| ExportError::Allocation { what: "delta staging", cause })?,
        move |v| v.drop_with(alloc),
    );
    let mut reloc_results = LinearGuard::new(
        Vec::<Option<Result<[u8; 32], DeltaSlotRelocError>>>::try_with_capacity(prepared.len())
            .map_err(|cause| ExportError::Allocation { what: "delta relocation results", cause })?,
        move |v| v.drop_with(alloc),
    );
    for _ in 0..prepared.len() {
        reloc_results.push(None);
    }
    let slots_view = prev_slots.view();
    let prepared_slice = prepared.as_slice();
    if !prepared_slice.is_empty() {
        runner.try_map_splits_mut(
            staging.as_mut_slice(),
            splits.as_slice(),
            reloc_results.as_mut_slice(),
            |part_idx, dst| {
                let Some(item) = prepared_slice.get(part_idx) else {
                    return Err(DeltaSlotRelocError::BadInstructionOrSite);
                };
                relocate_delta_slot_bytes(slots_view, item.symbol, item.record, item.file_offset, dst)
            },
        ).map_err(|error| ExportError::Runner { what: "delta relocation", error })?;
    }

    // Collect every actually-changed slot in deterministic file-offset order for `DeltaPlan`.
    let mut patches = LinearGuard::new(
        Vec::<PatchedSlot>::try_with_capacity(prepared.len())
            .map_err(|cause| ExportError::Allocation { what: "delta patches", cause })?,
        move |v| v.drop_with(alloc),
    );
    let mut patch_bytes = LinearGuard::new(
        Vec::<u8>::try_with_capacity(total_staging)
            .map_err(|cause| ExportError::Allocation { what: "delta patch bytes", cause })?,
        move |v| v.drop_with(alloc),
    );

    for (part_idx, item) in prepared.iter().enumerate() {
        let Some(Some(res)) = reloc_results.get(part_idx) else {
            return Err(ExportError::IncompleteWorker { what: "delta relocation" });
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
        let bytes_offset = match u32::try_from(patch_bytes.len()) {
            Ok(value) => value,
            Err(error) => return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::Integer {
                what: "patch byte offset", error,
            })),
        };
        let bytes_len = match u32::try_from(item.write_len) {
            Ok(value) => value,
            Err(error) => return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::Integer {
                what: "patch byte length", error,
            })),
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
    }

    patches.sort_unstable_by_key(|p| (p.file_offset, p.symbol));
    for win in patches.as_slice().windows(2) {
        if let [a, b] = *win {
            if a.file_offset == b.file_offset
                || a.file_offset.checked_add(a.slot_cap).map_or(true, |end| end > b.file_offset)
            {
                return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol: a.symbol }));
            }
        }
    }

    let plan = LinearGuard::new(
        DeltaPlan::from_parts(
            prev_slots.text_at,
            prev_slots.text_len,
            LinearGuard::dismiss(patches),
            LinearGuard::dismiss(patch_bytes),
        ),
        move |plan| with alloc = alloc { plan.free() },
    );
    // Patch the caller's final buffer directly. A successful delta needs only the baseline copy.
    let mut bytes = LinearGuard::new(Vec::from_slice(prev_binary), move |v| v.drop_with(alloc));

    let uuid_seed = prev_slots.uuid_seed();
    match macho::try_patch_macho_in_place(bytes.as_mut_slice(), &plan, Some(&uuid_seed), alloc)? {
        PatchOutcome::NeedFullLink { reason } => {
            Ok(DeltaResult::RequiresFullLink(DeltaRefusal::MachoPatchRefused(reason)))
        }
        PatchOutcome::Patched { patched_fns: _, rehashed_pages } => {
            let mut updated_slots = prev_slots.clone_in(alloc);
            // A changed record can relocate to identical bytes while its relocation count changes.
            for (item, result) in prepared.iter().zip(reloc_results.iter()) {
                let Some(Ok(digest)) = *result else {
                    return Err(ExportError::IncompleteWorker { what: "delta relocation" });
                };
                let count = u32::try_from(item.record.relocs()).map_err(|cause| ExportError::Integer { cause,
                    what: "slot relocation count",
                    len: usize_to_u64(item.record.relocs()),
                })?;
                updated_slots.update_slot(item.slot_idx, item.new_len, digest, item.raw_digest, count);
            }
            if updated_slots.reloc_first(updated_slots.slots().len()).is_none() {
                return Ok(DeltaResult::RequiresFullLink(DeltaRefusal::ImageMismatch));
            }
            if let Some(new_uuid) = read_macho_uuid(bytes.as_slice()) {
                updated_slots.set_binary_uuid(new_uuid);
            }
            Ok(DeltaResult::Patched {
                bytes: LinearGuard::dismiss(bytes),
                updated_slots,
                touched_pages: rehashed_pages,
            })
        }
    }
}

/// Sequential convenience wrapper around [`export_records_par_macho_delta`].
pub fn export_records_macho_delta<'a>(
    prev_binary: &[u8],
    prev_slots: &SlotTable<'_>,
    changed: &[(Symbol, RecordView<'_>)],
) -> Result<DeltaResult<'a>, ExportError> using alloc: Alloc<'a> {
    export_records_par_macho_delta(prev_binary, prev_slots, changed, &SequentialExportRunner)
}

fn summarize_incremental(
    tiers: impl ExactSizeIterator<Item = Tier>,
    panic: Panic,
    profile: Option<Profile<'_>>,
    slots: &SlotTable<'_>,
    image_len: usize,
    identity: [u8; 16],
) -> Result<Exported, ExportError> {
    let functions = u32::try_from(tiers.len())
        .map_err(|cause| ExportError::Integer { cause, what: "function count", len: usize_to_u64(tiers.len()) })?;
    u32::try_from(slots.slots().len()).map_err(|cause| ExportError::Integer {
        cause, what: "slot count", len: usize_to_u64(slots.slots().len()),
    })?;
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
    let len = u64::try_from(image_len)
        .map_err(|cause| ExportError::Integer { cause, what: "output length", len: u64::MAX })?;
    Ok(Exported {
        platform: slots.platform(),
        functions,
        folded,
        icf_merged_fns: folded,
        icf_param_merged_fns: 0,
        rodata_deduped_bytes: 0,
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
    summarize_incremental(
        program.functions.iter().map(|f| f.tier),
        program.panic,
        program.profile,
        slots,
        patched_bytes.len(),
        read_macho_uuid(patched_bytes).unwrap_or_else(|| slots.binary_uuid()),
    )
}

/// Reports an incremental executable using the baseline identity retained in its slot table.
pub fn summarize_records_incremental(
    program: &RecordsProgramIn<'_>,
    slots: &SlotTable<'_>,
    image_len: usize,
) -> Result<Exported, ExportError> {
    summarize_incremental(
        program.functions.iter().map(|f| f.tier),
        program.panic,
        program.profile,
        slots,
        image_len,
        slots.binary_uuid(),
    )
}
