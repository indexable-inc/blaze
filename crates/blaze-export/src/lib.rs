//! `blaze export` (docs/plan/design/bottom.md, section 11, "Commands"; run.md, "Export
//! (writer, 2026-11-16)"): one native executable from the code records of everything a program
//! reaches, which runs with no blaze on the machine. The Unix path API can reserve function
//! slots and update an existing executable through a shared mapping.
//!
//! | module | what |
//! |---|---|
//! | [`input`] | what an export is given: functions (symbol, record, tier), statics and vtables, the entry's form, the panic strategy, the profile earlier runs left |
//! | [`exttsp`] | deterministic function ordering from code sizes and weighted calls, shared by native exports and boot images |
//! | [`layout`] | the whole program laid out: equal records folded, ordered by profile then call graph, every call in reach a direct `bl`, C names through one GOT, relro parts and data in their regions, every word the loader fixes |
//! | [`start`] | the start records the loader enters (dyld's `LC_MAIN` wrapper; Linux's `_start` into glibc's `__libc_start_main`) |
//! | [`macho`] | the Mach-O writer: `__PAGEZERO`, `__TEXT`, `__DATA_CONST`, `__DATA`, `__LINKEDIT`, chained fixups, `LC_MAIN`, libSystem, `LC_UUID` of the content |
//! | `native_dylib` (feature `native`) | the program's native library record as a Mach-O `MH_DYLIB` around a `blaze_native` image: chained fixups by flat lookup, export trie, one `LC_LOAD_DYLIB` per install name, signed (NATIVE.md W4) |
//! | `native_so` (feature `native`) | the same record as an ELF shared object for arm64 Linux: RELA (RELATIVE, GLOB_DAT/ABS64, TLSDESC, TLS_TPREL64), `.gnu.hash`, one `DT_NEEDED` per soname, `PT_TLS`, `PT_GNU_RELRO` over the Got (NATIVE.md W5) |
//! | [`sign`] | the ad-hoc code signature (one code directory of SHA-256 page hashes) |
//! | [`elf`] | the ELF writer: PIE, `PT_INTERP`, the dynamic section, RELA, `PT_GNU_RELRO`, `PT_GNU_STACK`, a build id of the content |
//! | [`dwarf`] | DWARF 4 source line tables resolved against final function placement |
//! | [`check`] | readers that check a written file against the formats' structures (bounds, alignment, fixups, page hashes) |
//! | [`linker_diff`] | structural inspection and comparison of Mach-O and ELF binaries |
//! | [`export`] | the one entry ([`export::export_records`]) and the command's report ([`export::Exported::report`]) |
//! | [`flat_pic`] | headerless flat position-independent image exporter with a 16-byte entry stub and 4 KiB-aligned `rodata` |
//!
//! Sans-IO: records in, bytes out into a vector the caller passes; the command writes the file
//! and marks it executable.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc as test_alloc;

#[cfg(test)]
use tests::TestResult;

mod bytes;
pub mod bundle;
pub mod check;
mod commands;
use blaze_dwarf as dwarf_core;
#[path = "dwarf_adapter.rs"]
pub mod dwarf;
pub mod eh_out;
pub mod elf;
pub mod error;
pub mod export;
/// Function ordering and locality scoring shared by native exports and boot images.
pub mod exttsp {
    pub use blaze_exttsp::{
        CallEdge, MAX_CHAIN_BYTES, exttsp_edge_score, exttsp_score, order_functions,
    };
    pub(crate) use blaze_exttsp::{MAX_CHAIN_LEN, order_functions_with_cap};
}
/// Headerless flat position-independent image exporter with caller-supplied function layout order.
pub mod flat_pic;
use blaze_icf as icf_core;
#[path = "icf_adapter.rs"]
pub mod icf;
pub mod input;
pub mod layout;
pub mod linker_diff;
pub mod macho;
mod macho_format;
mod synthetic;
#[cfg(feature = "native")]
pub mod native_dylib;
#[cfg(feature = "native")]
pub mod native_so;
#[cfg(feature = "native")]
pub mod native_merge;
pub mod overlay;
pub mod par;
mod inplace_patch;
pub mod pe;
mod plant;
use blaze_codesign as sign_core;
#[path = "sign_adapter.rs"]
pub mod sign;
pub mod start;

pub use blaze_tier::record::{
    Declare as RecordDeclare, DeclaredKind as RecordDeclaredKind, Declares as RecordDeclares,
    Emitted as TierEmitted, FormError, MAGIC as RECORD_MAGIC, RecordView, Reloc as TierReloc,
    RelocKind as TierRelocKind, declare as declare_record, encoded as encode_record,
    read as read_record, seal as seal_record, seal_x86_64 as seal_x86_64_record,
};
pub use error::{ExportError, RunnerError, RunnerErrorKind};
pub use flat_pic::{ENTRY_STUB_LEN, FLAT_PIC_PAGE, FlatPicArch, FlatPicError, FlatPicExported, export_flat_pic};
pub use dwarf::{DebugFunctionLines, DebugLineFile, DebugLineInfo, DebugLineRow};
pub use export::{
    DeltaRefusal, DeltaResult, Exported, MaterializeRecordError, MaterializedRecord, Panics,
    export_records, export_records_dylib, export_records_dylib_par, export_records_par_vec,
    export_records_dylib_par_with_sections, export_records_dylib_with_sections,
    export_records_macho_delta, export_records_par, export_records_par_into_sink_with_slots,
    export_records_par_into_sink_with_slots_and_link_mode, export_records_par_into_slices_with_slots,
    export_records_par_into_slices_with_slots_and_link_mode, export_records_par_macho_delta,
    export_records_par_with_link_mode, export_records_par_with_pinned_symbols, export_records_par_with_sections,
    export_records_par_with_debug_lines, export_records_with_debug_lines,
    export_records_par_with_slots, export_records_with_link_mode, export_records_with_sections,
    export_records_with_slots, export_records_with_padding, export_records_par_with_padding,
    materialize_record_bytes, materialize_sealed_record, raw_record_digest, read_macho_uuid,
    read_producer, records_delta_inputs_digest, summarize_records_incremental, summarize_records_macho_delta,
};
pub use icf::{IcfStats, ParamMergeGroup};
pub use layout::{
    DeltaPlan, FileStamp, FreeHole, GotSlot, IncrementalLayoutConfig, IncrementalPatchResult,
    PatchBatch, PatchCommitState, PatchOutcome, PatchSkipReason, PatchSpan, PatchedSlot, PlacedSection,
    SLOT_TABLE_MAGIC, SlotEntry, SlotMeta, SlotPadding, SlotTable, SlotTableCodecError, apply_patch_batch_to_slice,
    compute_record_abi_hash, parse_link_section,
};
pub use overlay::{
    GotSwap, OVERLAY_MAGIC, OVERLAY_VERSION, OverlayApplyError, OverlayCodecError, OverlayEntryIn,
    OverlayEntryRef, OverlayManifest, OverlayPlan, OverlaySlabMeasure, encode_overlay,
    executable_matches_slots_identity, measure_overlay_slab, plan_overlay_application,
};
pub use par::{
    BulkIoBackend, BulkSliceWriter, ExportLinkTimes, ExportRunner, ImageSink, MemSliceSink,
    MemSliceWriter, SequentialExportRunner, SliceOutOfBounds, SliceOutputSink, VecImageSink,
    flush_patch_batch_to_writer,
};
pub use inplace_patch::{
    CodeSignatureLayout, InPlacePatchOps, RelinkRequired, RelocSpan, SlotDirectory, SlotRecord,
    SlotUpdate, plan_inplace_patch, plan_inplace_patch_par,
    PatchEdit, plan_records_par_activate_got_stubs, plan_records_par_incremental_patch,
    plan_records_par_incremental_patch_checked,
};
pub use input::{
    CExport, DEFAULT_PRODUCER, Data, DataPlace, DataWord, ElfLinkMode, Entry, InitStatic, Panic,
    Platform, Profile, RecordFunction, RecordsProgramIn, SectionStatic, Tier, TlsRuntime,
};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod dwarf_export_tests;
#[cfg(test)]
mod inplace_patch_tests;
#[cfg(test)]
mod optimized_tests;
