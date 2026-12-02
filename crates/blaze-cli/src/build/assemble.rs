//! Phase 3 (`assemble`) of `blaze build --aot-experimental`: symbol formatting, position-free
//! `CodeRecord` materialization, `DatumView` conversion, TLS detection/special emission, and
//! parallel/serial row assembly into `ProgramIn` slices.

use blaze_code::datum::{DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::record::{CodeRecord, CodeView, PositionPart, Space, Symbol as CodeSymbol, Target};
use blaze_export::{Data, DataPlace, DataWord, Function, Tier, TlsRuntime};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_ladder::body_ids::{RowKind, Walk};
use blaze_ladder::code_records::{CodeKey, entry_of, statics};
use blaze_ladder::run::closure::SharedTyping;
use blaze_ladder::run::make_one::export_lto::decode_lto_scc_header;
use blaze_ladder::run::make_one::{Maker, RecordsProgram, Typing};
use blaze_ladder::run::special::{Special, make_special};
use blaze_own::{AString, AVec, Alloc, Bump, Erased, SharedAlloc, String, Vec};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::mem::Frame;

use crate::body_types::TreesSeen;
use crate::code_store::HomeCodeStore;
use crate::phases::Phases;
use crate::{CliError, run_names};

use super::error::*;
use super::lto::steal_next_batch;
use super::report_build_activity;
use super::walk_cache::*;

pub(super) fn crate_name_of_item<'a>(list: &'a blaze_world::crate_list::CrateList<'_>, item: ItemKey) -> &'a str {
    let b = item.0.to_be_bytes();
    let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    for at in 0..blaze_world::crate_list::CrateGraph::len(list) {
        if list.key(at).prefix() == prefix {
            return blaze_world::crate_list::CrateGraph::name(list, at);
        }
    }
    "<unknown>"
}

pub(super) fn crate_of_item(list: &blaze_world::crate_list::CrateList<'_>, item: ItemKey, alloc: Alloc<'static>) -> AString<'static> {
    owned_str(crate_name_of_item(list, item), alloc)
}

pub(super) fn build_crate_name_map<'c, A: core::alloc::Allocator + Copy>(
    list: &'c blaze_world::crate_list::CrateList<'_>,
    alloc: A,
) -> Map<[u8; 8], &'c str, FixedState, A> {
    let n = blaze_world::crate_list::CrateGraph::len(list);
    let mut map: Map<[u8; 8], &'c str, FixedState, A> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(n) });
    for at in 0..n {
        map.entry(list.key(at).prefix())
            .or_insert_with(|| blaze_world::crate_list::CrateGraph::name(list, at));
    }
    map
}

/// Fast, zero-leak deterministic Rust symbol name formatter for one reached function instance
/// into `bump` (for Mach-O local `N_SECT` symbols). Uses an O(1) `crate_names` map, caches
/// `ItemKey -> path` across monomorphizations in `item_paths`, and resets `sym_frame` per row
/// instead of leaking `PortableTys` tables into `Maker`'s allocator.
#[expect(clippy::too_many_arguments, reason = "fast cached symbol formatting helper over maker, records, caches, scratch frame, and output bump")]
pub(super) fn format_symbol_name_fast<'a, 'n, G, T, A>(
    symbol: CodeSymbol,
    tabled: ItemKey,
    instance_name: &[u8],
    maker: &Maker<'n, G, T>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, A>,
    item_paths: &mut Map<ItemKey, Option<&'a str>, FixedState, Alloc<'_>>,
    lib_paths: &mut Map<ItemKey, Option<&'a str>, FixedState, Alloc<'_>>,
    buf: &mut AString<'_>,
    sym_frame: &mut Frame,
    bump: Bump<'a>,
) -> &'a str
where
    G: blaze_ladder::body_ids::Grant,
    T: Typing<RecordsProgram<'n>>,
    A: core::alloc::Allocator + Copy,
{
    use core::fmt::Write as _;
    use blaze_ladder::front2::source::NamesSource as _;

    sym_frame.reset();
    let sym_erased = Erased::new(sym_frame);
    if let Some(formatted) = maker.format_instance_symbol(
        tabled,
        instance_name,
        item_paths,
        buf,
        sym_erased.handle(),
        bump,
    ) {
        return formatted;
    }
    let lib_path = *lib_paths.entry(tabled).or_insert_with(|| {
        let lib = records.key_beginning(tabled.0.to_be_bytes())?;
        let item = blaze_ladder::front2::item_shown::ItemShown::of_lib(records, lib);
        item.path().map(|p| &*bump.alloc_str(p))
    });
    if let Some(path) = lib_path {
        return path;
    }
    let b = tabled.0.to_be_bytes();
    let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    let krate = crate_names.get(&prefix).copied().unwrap_or("<unknown>");
    let short = u64::from_be_bytes([
        symbol.0[0], symbol.0[1], symbol.0[2], symbol.0[3],
        symbol.0[4], symbol.0[5], symbol.0[6], symbol.0[7],
    ]);
    buf.clear();
    let _ = write!(buf, "{krate}::fn_{short:016x}");
    bump.alloc_str(buf.as_str())
}

/// Converts a `blaze_code::datum::DatumView` into a `blaze_export::Data`, allocating its
/// `DataWord` slice in `bump`.
pub(super) fn datum_to_export<'a>(target: Target, view: &DatumView<'a>, bump: Bump<'a>, heap: &'static blaze_own::Heap) -> Result<Data<'a>, ExportCliError> {
    let place = match view.place() {
        DatumPlace::ReadOnly => DataPlace::ReadOnly,
        DatumPlace::Writable => DataPlace::Writable,
        DatumPlace::Zeroed { len } => DataPlace::Zeroed { len },
    };
    let align = u32::try_from(view.align()).map_err(|_| ExportCliError::Decode {
        symbol: target.symbol.0,
        what: "datum alignment",
        shown: owned_str("datum alignment exceeds u32", heap.alloc()),
    })?;
    let word_count = view.words();
    let mut words: Vec<DataWord, Bump<'a>> = Vec::with_capacity_in(word_count, bump);
    let mut outside: Vec<(CodeSymbol, &'a str), Bump<'a>> = Vec::new_in(bump);
    for w in 0..word_count {
        let word = view.word(w);
        let word_target = if word.target == OWN_DATUM {
            None
        } else {
            let idx = usize::try_from(word.target).map_err(|_| ExportCliError::Decode {
                symbol: target.symbol.0,
                what: "datum word target index",
                shown: owned_str("word target index exceeds usize", heap.alloc()),
            })?;
            let t = view.target(idx);
            if t.space.is_outside()
                && let Some(name) = view.name(t.symbol)
                && !outside.iter().any(|(s, _)| *s == t.symbol)
            {
                outside.push((t.symbol, name));
            }
            Some(t)
        };
        words.push(DataWord { at: word.at, target: word_target, addend: word.addend });
    }
    Ok(Data {
        target,
        bytes: view.bytes(),
        align,
        words: words.into_bump_slice(),
        outside: outside.into_bump_slice(),
        place,
    })
}

/// Materializes a `CodeView` into a position-free `CodeView`. When `view.positions() == 0`,
/// returns `view` directly with zero copies. Otherwise resolves every item-relative position row
/// against `source` and encodes a fresh canonical position-free `CodeRecord` in `bump`.
pub(super) fn materialize_positionless<'a>(
    symbol: CodeSymbol,
    view: CodeView<'a>,
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    frame: &Frame,
    bump: Bump<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<CodeView<'a>, ExportCliError> {
    let pos_count = view.positions();
    if pos_count == 0 {
        return Ok(view);
    }
    // Keep temporary `CodeRecord` builder and staging encode buffer in `heap.alloc()` so only the
    // exact final sealed bytes enter `bump` (never leaking 3x-4x scratch into `export_frame`).
    let scratch = heap.alloc();
    let mut rec = CodeRecord::new_in(scratch);
    rec.code.extend_from_slice(view.code());
    rec.relro.extend_from_slice(view.relro());
    rec.frame = view.frame();
    rec.code_align = view.code_align();
    rec.relro_align = view.relro_align();

    let mut previous: Option<((ItemKey, u32), (u32, u32))> = None;
    for i in 0..pos_count {
        let row = view.position(i);
        let site = (ItemKey(row.item), row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            _ => {
                let answer = source(site.0, site.1).map_err(|why| ExportCliError::Position {
                    symbol: symbol.0,
                    shown: owned_fmt(format_args!("{row:?}: {why}"), frame, heap.alloc()),
                })?;
                previous = Some((site, answer));
                answer
            }
        };
        let resolved = row.field.value(answer);
        if resolved == 0 {
            return Err(ExportCliError::Position {
                symbol: symbol.0,
                shown: owned_fmt(format_args!("{row:?}: resolved to 0"), frame, heap.alloc()),
            });
        }
        let dst = match row.part {
            PositionPart::Code => rec.code.as_mut_slice(),
            PositionPart::Relro => rec.relro.as_mut_slice(),
        };
        let start = usize::try_from(row.at).map_err(|_| ExportCliError::Position {
            symbol: symbol.0,
            shown: owned_str("position offset exceeds usize", heap.alloc()),
        })?;
        let Some(end) = start.checked_add(4) else {
            return Err(ExportCliError::Position {
                symbol: symbol.0,
                shown: owned_str("position offset overflow", heap.alloc()),
            });
        };
        let Some(slot) = dst.get_mut(start..end) else {
            return Err(ExportCliError::Position {
                symbol: symbol.0,
                shown: owned_fmt(format_args!("position offset {start} out of bounds"), frame, heap.alloc()),
            });
        };
        slot.copy_from_slice(&resolved.to_le_bytes());
    }

    for i in 0..view.targets() {
        let t = view.target(i);
        if t.space.is_outside() {
            let Some(name) = view.name(t.symbol) else {
                return Err(ExportCliError::Materialize {
                    symbol: symbol.0,
                    shown: owned_fmt(format_args!("missing outside name for {}", t.symbol), frame, heap.alloc()),
                });
            };
            if t.space == Space::WeakOutside {
                rec.weak_outside(name);
            } else {
                rec.outside(name);
            }
        } else {
            rec.target(t);
        }
    }
    for i in 0..view.sites() {
        rec.sites.push(view.site(i));
    }
    for i in 0..view.words() {
        rec.words.push(view.word(i));
    }
    for i in 0..view.pads() {
        rec.pads.push(view.pad(i));
    }
    for i in 0..view.traps() {
        rec.traps.push(view.trap(i));
    }
    let sealed = rec.seal().map_err(|why| ExportCliError::Materialize {
        symbol: symbol.0,
        shown: owned_fmt(format_args!("seal: {why}"), frame, heap.alloc()),
    })?;
    let mut encoded: AVec<'_, u8> = Vec::new_in(scratch);
    sealed.encode(&mut encoded);
    let bytes: &'a [u8] = bump.alloc_slice_copy(encoded.as_slice());
    CodeView::read(bytes).map_err(|why| ExportCliError::Materialize {
        symbol: symbol.0,
        shown: owned_fmt(format_args!("read back: {why}"), frame, heap.alloc()),
    })
}

/// Decodes `datum_bytes` and appends it to `data` if `target` has not been seen yet (O(1) set
/// deduplication, fixing the quadratic `binary_search` + `insert_shift` bottleneck).
#[expect(clippy::too_many_arguments, reason = "datum deduplication helper over caller-owned vectors, hash set, and allocators")]
pub(super) fn push_datum<'a>(
    data: &mut AVec<'_, Data<'a>>,
    seen_data: &mut Set<Target, FixedState, Alloc<'_>>,
    tls_count: &mut usize,
    target: Target,
    datum_bytes: &'a [u8],
    frame: &Frame,
    bump: Bump<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    if seen_data.insert(target) {
        let view = DatumView::read(datum_bytes)
            .map_err(|why| box_err(ExportCliError::Decode { symbol: target.symbol.0, what: "datum record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
        let datum = datum_to_export(target, &view, bump, heap).map_err(|e| box_err(e, heap))?;
        data.push(datum);
        if target.space == Space::Tls {
            *tls_count += 1;
        }
    }
    Ok(())
}

/// Minimum row count to fan out `assemble` work across parallel workers (avoids thread/frame
/// overhead on tiny hello-world binaries).
const ASSEMBLE_PAR_MIN_ROWS: usize = 256;
/// Contiguous rows claimed per work-stealing chunk during parallel `assemble`.
const ASSEMBLE_CHUNK_SIZE: usize = 64;
/// Virtual reservation for each parallel `assemble` worker's names frame (untouched pages cost
/// zero RSS, bounded per worker; Rule 18).
const ASSEMBLE_WORKER_FRAME: usize = 256 << 20;
/// Virtual reservation for each parallel `assemble` worker's per-row scratch frame (reset every
/// row, trimmed above [`ASSEMBLE_ROW_TRIM`]; Rule 18).
const ASSEMBLE_ROW_FRAME: usize = 256 << 20;
const ASSEMBLE_ROW_TRIM: usize = 8 << 20;
const ASSEMBLE_ROW_KEEP: usize = 2 << 20;

/// Pre-resolved immutable input slice for one walked row handed to parallel `assemble` workers
/// (`Copy + Send + Sync`, borrowing directly from `lent`, `codes`, and `outcomes` with zero copies).
#[derive(Clone, Copy)]
pub(super) enum AssemblePayload<'a> {
    LtoCached {
        raw_lto_bytes: &'a [u8],
    },
    LtoInline {
        record: &'a [u8],
        vtable_data: &'a [(CodeSymbol, Vec<u8, SharedAlloc<'static>>)],
    },
    UnbuiltStub {
        stub_bytes: &'a [u8],
    },
    Entry {
        entry_bytes: &'a [u8],
    },
}

impl AssemblePayload<'_> {
    #[inline]
    pub(super) fn byte_len(&self) -> usize {
        match self {
            AssemblePayload::LtoCached { raw_lto_bytes } => raw_lto_bytes.len(),
            AssemblePayload::LtoInline { record, vtable_data } => {
                let mut total = record.len();
                for (_, v) in vtable_data.iter() {
                    total = total.saturating_add(v.len());
                }
                total
            }
            AssemblePayload::UnbuiltStub { stub_bytes } => stub_bytes.len(),
            AssemblePayload::Entry { entry_bytes } => entry_bytes.len(),
        }
    }
}

/// Computes a deterministic Longest-Processing-Time-first (LPT) row dispatch permutation over
/// `inputs` (largest payload bytes first, tie-broken ascending by `(symbol, row_idx)`, Rule 25)
/// so straggler functions and vtable-heavy records launch at `t = 0 ms`.
pub(super) fn lpt_assemble_dispatch_order<'a>(
    inputs: &[AssembleRowInput<'_>],
    alloc: Alloc<'a>,
) -> AVec<'a, usize> {
    let mut order: AVec<'a, usize> = Vec::with_capacity_in(inputs.len(), alloc);
    for idx in 0..inputs.len() {
        order.push(idx);
    }
    order.sort_unstable_by(|&a, &b| {
        let ia = inputs.get(a);
        let ib = inputs.get(b);
        match (ia, ib) {
            (Some(la), Some(lb)) => lb
                .payload
                .byte_len()
                .cmp(&la.payload.byte_len())
                .then_with(|| la.symbol.0.cmp(&lb.symbol.0))
                .then_with(|| a.cmp(&b)),
            _ => a.cmp(&b),
        }
    });
    order
}

#[derive(Clone, Copy)]
pub(super) struct AssembleRowInput<'a> {
    pub(super) symbol: CodeSymbol,
    pub(super) tabled: ItemKey,
    pub(super) kind: RowKind,
    pub(super) payload: AssemblePayload<'a>,
}

/// Decoded/materialized code record produced by one `assemble` worker: zero-copy when
/// `positions() == 0`, otherwise freshly encoded canonical positionless bytes in `SharedAlloc`.
pub(super) enum AssembledRecord<'a> {
    Borrowed(CodeView<'a>),
    Materialized(Vec<u8, SharedAlloc<'static>>),
}

/// Decoded datum produced by one `assemble` worker, borrowing payload bytes and outside names
/// zero-copy from the underlying store slice.
pub(super) struct AssembledDatum<'a> {
    pub(super) target: Target,
    pub(super) bytes: &'a [u8],
    pub(super) align: u32,
    pub(super) words: Vec<DataWord, SharedAlloc<'static>>,
    pub(super) outside: Vec<(CodeSymbol, &'a str), SharedAlloc<'static>>,
    pub(super) place: DataPlace,
}

/// Per-row output from a parallel `assemble` worker, merged deterministically in ascending `0..N`
/// order on the coordinator thread (Rule 25).
pub(super) struct AssembledRow<'a> {
    pub(super) func: Option<(CodeSymbol, AssembledRecord<'a>, Tier)>,
    pub(super) datums: Vec<AssembledDatum<'a>, SharedAlloc<'static>>,
    pub(super) sym_name: Option<String<SharedAlloc<'static>>>,
}

/// `Send`-safe typed error returned from parallel `assemble` workers (Rule 3, Rule 20).
#[derive(Debug)]
pub(super) enum AssembleWorkerError {
    Frame,
    Decode { symbol: [u8; 32], what: &'static str, shown: String<SharedAlloc<'static>> },
    Position { symbol: [u8; 32], shown: String<SharedAlloc<'static>> },
    Materialize { symbol: [u8; 32], shown: String<SharedAlloc<'static>> },
    Worker(&'static str),
}

impl AssembleWorkerError {
    pub(super) fn into_cli_error(self, heap: &'static blaze_own::Heap) -> CliError {
        let err = match self {
            AssembleWorkerError::Frame => ExportCliError::Frame,
            AssembleWorkerError::Decode { symbol, what, shown } => ExportCliError::Decode {
                symbol,
                what,
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            AssembleWorkerError::Position { symbol, shown } => ExportCliError::Position {
                symbol,
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            AssembleWorkerError::Materialize { symbol, shown } => ExportCliError::Materialize {
                symbol,
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            AssembleWorkerError::Worker(what) => ExportCliError::Materialize {
                symbol: [0; 32],
                shown: owned_str(what, heap.alloc()),
            },
        };
        box_err(err, heap)
    }
}

/// Decodes a `DatumView` into a `Send`-safe [`AssembledDatum`] allocated in `shared` (parallel
/// counterpart to [`datum_to_export`], producing identical `Data` fields).
pub(super) fn datum_to_export_shared<'a>(
    target: Target,
    view: &DatumView<'a>,
    shared: SharedAlloc<'static>,
) -> Result<AssembledDatum<'a>, AssembleWorkerError> {
    let place = match view.place() {
        DatumPlace::ReadOnly => DataPlace::ReadOnly,
        DatumPlace::Writable => DataPlace::Writable,
        DatumPlace::Zeroed { len } => DataPlace::Zeroed { len },
    };
    let align = u32::try_from(view.align()).map_err(|_| AssembleWorkerError::Decode {
        symbol: target.symbol.0,
        what: "datum alignment",
        shown: export_err_string(format_args!("datum alignment exceeds u32"), shared),
    })?;
    let word_count = view.words();
    let mut words: Vec<DataWord, SharedAlloc<'static>> = Vec::with_capacity_in(word_count, shared);
    let mut outside: Vec<(CodeSymbol, &'a str), SharedAlloc<'static>> = Vec::new_in(shared);
    for w in 0..word_count {
        let word = view.word(w);
        let word_target = if word.target == OWN_DATUM {
            None
        } else {
            let idx = usize::try_from(word.target).map_err(|_| AssembleWorkerError::Decode {
                symbol: target.symbol.0,
                what: "datum word target index",
                shown: export_err_string(format_args!("word target index exceeds usize"), shared),
            })?;
            let t = view.target(idx);
            if t.space.is_outside()
                && let Some(name) = view.name(t.symbol)
                && !outside.iter().any(|(s, _)| *s == t.symbol)
            {
                outside.push((t.symbol, name));
            }
            Some(t)
        };
        words.push(DataWord { at: word.at, target: word_target, addend: word.addend });
    }
    Ok(AssembledDatum {
        target,
        bytes: view.bytes(),
        align,
        words,
        outside,
        place,
    })
}

/// Parallel worker counterpart to [`materialize_positionless`]: zero-copy when `view.positions() == 0`,
/// otherwise resolves item-relative source positions using `source` inside `scratch` and returns
/// the canonical sealed position-free record bytes in `shared` (bit-identical to serial).
pub(super) fn materialize_positionless_shared<'a>(
    symbol: CodeSymbol,
    view: CodeView<'a>,
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<AssembledRecord<'a>, AssembleWorkerError> {
    let pos_count = view.positions();
    if pos_count == 0 {
        return Ok(AssembledRecord::Borrowed(view));
    }
    let mut rec = CodeRecord::new_in(scratch);
    rec.code.extend_from_slice(view.code());
    rec.relro.extend_from_slice(view.relro());
    rec.frame = view.frame();
    rec.code_align = view.code_align();
    rec.relro_align = view.relro_align();

    let mut previous: Option<((ItemKey, u32), (u32, u32))> = None;
    for i in 0..pos_count {
        let row = view.position(i);
        let site = (ItemKey(row.item), row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            _ => {
                let answer = source(site.0, site.1).map_err(|why| AssembleWorkerError::Position {
                    symbol: symbol.0,
                    shown: export_err_string(format_args!("{row:?}: {why}"), shared),
                })?;
                previous = Some((site, answer));
                answer
            }
        };
        let resolved = row.field.value(answer);
        if resolved == 0 {
            return Err(AssembleWorkerError::Position {
                symbol: symbol.0,
                shown: export_err_string(format_args!("{row:?}: resolved to 0"), shared),
            });
        }
        let dst = match row.part {
            PositionPart::Code => rec.code.as_mut_slice(),
            PositionPart::Relro => rec.relro.as_mut_slice(),
        };
        let start = usize::try_from(row.at).map_err(|_| AssembleWorkerError::Position {
            symbol: symbol.0,
            shown: export_err_string(format_args!("position offset exceeds usize"), shared),
        })?;
        let Some(end) = start.checked_add(4) else {
            return Err(AssembleWorkerError::Position {
                symbol: symbol.0,
                shown: export_err_string(format_args!("position offset overflow"), shared),
            });
        };
        let Some(slot) = dst.get_mut(start..end) else {
            return Err(AssembleWorkerError::Position {
                symbol: symbol.0,
                shown: export_err_string(format_args!("position offset {start} out of bounds"), shared),
            });
        };
        slot.copy_from_slice(&resolved.to_le_bytes());
    }

    for i in 0..view.targets() {
        let t = view.target(i);
        if t.space.is_outside() {
            let Some(name) = view.name(t.symbol) else {
                return Err(AssembleWorkerError::Materialize {
                    symbol: symbol.0,
                    shown: export_err_string(format_args!("missing outside name for {}", t.symbol), shared),
                });
            };
            if t.space == Space::WeakOutside {
                rec.weak_outside(name);
            } else {
                rec.outside(name);
            }
        } else {
            rec.target(t);
        }
    }
    for i in 0..view.sites() {
        rec.sites.push(view.site(i));
    }
    for i in 0..view.words() {
        rec.words.push(view.word(i));
    }
    for i in 0..view.pads() {
        rec.pads.push(view.pad(i));
    }
    for i in 0..view.traps() {
        rec.traps.push(view.trap(i));
    }
    let sealed = rec.seal().map_err(|why| AssembleWorkerError::Materialize {
        symbol: symbol.0,
        shown: export_err_string(format_args!("seal: {why}"), shared),
    })?;
    let mut encoded_tmp: AVec<'_, u8> = Vec::new_in(scratch);
    sealed.encode(&mut encoded_tmp);
    let mut encoded: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(encoded_tmp.len(), shared);
    encoded.extend_from_slice(encoded_tmp.as_slice());
    Ok(AssembledRecord::Materialized(encoded))
}

/// Worker-local symbol formatter used when `maker.program()` is `None` (warm incremental builds):
/// exact match to [`format_symbol_name_fast`]'s `lib_paths` + `{krate}::fn_{short:016x}` path.
pub(super) fn format_symbol_name_lib_shared<'n>(
    symbol: CodeSymbol,
    tabled: ItemKey,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    lib_paths: &mut Map<ItemKey, Option<String<SharedAlloc<'static>>>, FixedState, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
) -> String<SharedAlloc<'static>> {
    use core::fmt::Write as _;
    use blaze_ladder::front2::source::NamesSource as _;

    let cached = lib_paths.entry(tabled).or_insert_with(|| {
        let lib = records.key_beginning(tabled.0.to_be_bytes())?;
        let item = blaze_ladder::front2::item_shown::ItemShown::of_lib(records, lib);
        item.path().map(|p| {
            let mut s = String::with_capacity_in(p.len(), shared);
            s.push_str(p);
            s
        })
    });
    if let Some(path) = cached.as_ref() {
        let mut s = String::with_capacity_in(path.len(), shared);
        s.push_str(path.as_str());
        return s;
    }
    let b = tabled.0.to_be_bytes();
    let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    let krate = crate_names.get(&prefix).copied().unwrap_or("<unknown>");
    let short = u64::from_be_bytes([
        symbol.0[0], symbol.0[1], symbol.0[2], symbol.0[3],
        symbol.0[4], symbol.0[5], symbol.0[6], symbol.0[7],
    ]);
    let mut s = String::with_capacity_in(krate.len() + 21, shared);
    let _ = write!(s, "{krate}::fn_{short:016x}");
    s
}

/// Decodes, materializes, and extracts datums (and optionally formats symbol names) for one
/// pre-resolved [`AssembleRowInput`] inside a parallel `assemble` worker.
#[expect(clippy::too_many_arguments, reason = "per-row parallel assemble helper over worker-owned caches and scratch allocator")]
pub(super) fn assemble_one_row<'a, 'n>(
    input: &AssembleRowInput<'a>,
    format_symbol: bool,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    lib_paths: &mut Map<ItemKey, Option<String<SharedAlloc<'static>>>, FixedState, SharedAlloc<'static>>,
    pos_cache: &mut Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>,
    row_alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<AssembledRow<'a>, AssembleWorkerError> {
    let symbol = input.symbol;
    let sym_name = if format_symbol && input.kind == RowKind::Instance {
        Some(format_symbol_name_lib_shared(symbol, input.tabled, records, crate_names, lib_paths, shared))
    } else {
        None
    };
    let mut datums: Vec<AssembledDatum<'a>, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut resolve_pos = |item: ItemKey, site: u32| -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
        if let Some(&ans) = pos_cache.get(&(item, site)) {
            return Ok(ans);
        }
        let ans = records.source_position(item, site, row_alloc)?;
        pos_cache.insert((item, site), ans);
        Ok(ans)
    };
    let decode_datum = |target: Target, datum_bytes: &'a [u8], datums: &mut Vec<AssembledDatum<'a>, SharedAlloc<'static>>| -> Result<(), AssembleWorkerError> {
        let view = DatumView::read(datum_bytes).map_err(|why| AssembleWorkerError::Decode {
            symbol: target.symbol.0,
            what: "datum record",
            shown: export_err_string(format_args!("{why}"), shared),
        })?;
        datums.push(datum_to_export_shared(target, &view, shared)?);
        Ok(())
    };

    let func = match input.payload {
        AssemblePayload::LtoCached { raw_lto_bytes } => {
            let hdr = decode_lto_scc_header(raw_lto_bytes).ok_or_else(|| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "BLZOLT01 header",
                shown: export_err_string(format_args!("corrupt BLZOLT01 record"), shared),
            })?;
            let raw_view = CodeView::read(hdr.record).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "LTO code record",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            let rec = materialize_positionless_shared(symbol, raw_view, &mut resolve_pos, row_alloc, shared)?;
            hdr.each_vtable(|vtable_sym, datum_bytes| {
                decode_datum(Target { space: Space::Vtable, symbol: vtable_sym }, datum_bytes, &mut datums)
            })?;
            Some((symbol, rec, Tier::Optimized))
        }
        AssemblePayload::LtoInline { record, vtable_data } => {
            let raw_view = CodeView::read(record).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "LTO code record",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            let rec = materialize_positionless_shared(symbol, raw_view, &mut resolve_pos, row_alloc, shared)?;
            for (vtable_sym, datum_bytes) in vtable_data.iter() {
                decode_datum(Target { space: Space::Vtable, symbol: *vtable_sym }, datum_bytes.as_slice(), &mut datums)?;
            }
            Some((symbol, rec, Tier::Optimized))
        }
        AssemblePayload::UnbuiltStub { stub_bytes } => {
            let view = CodeView::read(stub_bytes).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "stub code record",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            Some((symbol, AssembledRecord::Borrowed(view), Tier::Fast))
        }
        AssemblePayload::Entry { entry_bytes } => {
            let rec_bytes = statics::entry_record(entry_bytes).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "code entry",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            let func_opt = match input.kind {
                RowKind::Instance => {
                    let raw_view = CodeView::read(rec_bytes).map_err(|why| AssembleWorkerError::Decode {
                        symbol: symbol.0,
                        what: "code record",
                        shown: export_err_string(format_args!("{why}"), shared),
                    })?;
                    let rec = materialize_positionless_shared(symbol, raw_view, &mut resolve_pos, row_alloc, shared)?;
                    Some((symbol, rec, Tier::Fast))
                }
                RowKind::Static => {
                    decode_datum(Target { space: Space::Static, symbol }, rec_bytes, &mut datums)?;
                    None
                }
                RowKind::ThreadLocal => {
                    decode_datum(Target { space: Space::Tls, symbol }, rec_bytes, &mut datums)?;
                    None
                }
            };
            statics::each_vtable_datum(
                entry_bytes,
                |vtable_sym, datum_bytes| {
                    decode_datum(Target { space: Space::Vtable, symbol: vtable_sym }, datum_bytes, &mut datums)
                },
                |why| AssembleWorkerError::Decode {
                    symbol: symbol.0,
                    what: "vtable entry",
                    shown: export_err_string(format_args!("{why}"), shared),
                },
            )?;
            func_opt
        }
    };
    Ok(AssembledRow { func, datums, sym_name })
}

/// Checks whether a `CodeView` references any Rust thread-local symbol (`Space::Tls`,
/// `tls_getter_symbol`, or `tls_desc_symbol`).
pub(super) fn code_touches_tls(view: &CodeView<'_>, getter: CodeSymbol, descriptor: CodeSymbol) -> bool {
    for i in 0..view.targets() {
        let t = view.target(i);
        match t.space {
            Space::Tls => return true,
            Space::Func if t.symbol == getter => return true,
            Space::Static if t.symbol == descriptor => return true,
            _ => {}
        }
    }
    false
}

/// Assembled `ProgramIn` slices produced by [`assemble_export_rows`].
pub(super) struct AssembledProgram<'p> {
    pub(super) functions: AVec<'static, Function<'p>>,
    pub(super) symbol_names: AVec<'static, (CodeSymbol, &'p str)>,
    pub(super) data: AVec<'static, Data<'p>>,
    pub(super) tls_count: usize,
    pub(super) tls_runtime: Option<TlsRuntime>,
}

/// Detects whether any walked row or emitted code record references Rust thread-local storage and,
/// when present, emits the `Special::Getter` and `Special::Ender` runtime records into `codes`.
#[inline(never)]
pub(super) fn detect_and_emit_tls_specials<D: blaze_core::Driver>(
    walk: &Walk<'_>,
    outcomes: &[RowOutcome],
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &mut HomeCodeStore<'_, D>,
    builder: &blaze_ladder::code_records::Builder,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<Option<(CodeKey, CodeKey)>, CliError> {
    // Fast path: check `RowKind::ThreadLocal` across walked rows first (0 store reads!).
    let tls_getter_sym = blaze_ladder::symbols::tls_getter_symbol();
    let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol();
    let mut has_tls = (0..outcomes.len()).any(|row| walk.kind(row) == RowKind::ThreadLocal);
    if !has_tls {
        for (row, outcome) in outcomes.iter().enumerate() {
            if walk.kind(row) != RowKind::Instance {
                continue;
            }
            let symbol = walk.symbol(row);
            let rec_bytes = match outcome {
                RowOutcome::Keyed(key) => {
                    let entry_bytes = entry_of(&*codes, *key)
                        .map_err(|why| box_err(ExportCliError::Store { symbol: symbol.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                    statics::entry_record(entry_bytes)
                        .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                }
                RowOutcome::Unkeyed(bytes) => statics::entry_record(bytes.as_slice())
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?,
                RowOutcome::LirStub { .. } | RowOutcome::LirStubKeyed(_) => {
                    return Err(box_err(
                        ExportCliError::Decode {
                            symbol: symbol.0,
                            what: "unemitted LIR-only walk stub",
                            shown: owned_str("BLZLRS01 stub remained after all-crate LTO", heap.alloc()),
                        },
                        heap,
                    ));
                }
                RowOutcome::Lto { record, .. } => record.as_slice(),
                RowOutcome::LtoCached(cas_key) => {
                    let rec = lent
                        .get(cas_key)
                        .map_err(|why| box_err(ExportCliError::StoreRead { symbol: symbol.0, why }, heap))?
                        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                    let hdr = decode_lto_scc_header(rec.bytes)
                        .ok_or_else(|| box_err(ExportCliError::Decode { symbol: symbol.0, what: "BLZOLT01 header", shown: owned_str("corrupt BLZOLT01 record", heap.alloc()) }, heap))?;
                    hdr.record
                }
                RowOutcome::UnbuiltStub(bytes) => bytes.as_slice(),
            };
            let view = CodeView::read(rec_bytes)
                .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
            if code_touches_tls(&view, tls_getter_sym, tls_desc_sym) {
                has_tls = true;
                break;
            }
        }
    }

    // Emit TLS getter + ender special records into `codes` before borrowing `&codes` immutably.
    if has_tls {
        let getter = make_special(Special::Getter, builder, codes, heap.alloc()).map_err(|why| {
            box_err(
                ExportCliError::Special { what: "TLS getter", shown: owned_fmt(format_args!("{why:?}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        let ender = make_special(Special::Ender, builder, codes, heap.alloc()).map_err(|why| {
            box_err(
                ExportCliError::Special { what: "TLS ender", shown: owned_fmt(format_args!("{why:?}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        Ok(Some((getter.key, ender.key)))
    } else {
        Ok(None)
    }
}

/// Parallel `Cx::scope` chunk-stealing row assembly path with deterministic linear merge in exact
/// ascending `0..N` order (Rule 25).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "parallel row assembly fans out across workers and merges into ProgramIn vectors")]
pub(super) fn assemble_rows_parallel<'p, 'n>(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource>,
    walk: &Walk<'_>,
    maker: &Maker<'n, crate::code_pool::PoolGrant<crate::run_ids::Runnable>, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    assemble_inputs: &[AssembleRowInput<'p>],
    assemble_workers: usize,
    assemble_began: bstd::clock::Instant,
    watch: &(dyn blaze_screen::Watch + Sync),
    bin_label: &str,
    functions: &mut AVec<'static, Function<'p>>,
    symbol_names: &mut AVec<'static, (CodeSymbol, &'p str)>,
    data: &mut AVec<'static, Data<'p>>,
    seen_data: &mut Set<Target, FixedState, Alloc<'static>>,
    tls_count: &mut usize,
    export_bump: Bump<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let _assemble_span = cx.span("export: parallel assemble");
    let shared = heap.shared();
    let inputs_slice = assemble_inputs;
    let row_count = inputs_slice.len();
    let dispatch_order = lpt_assemble_dispatch_order(inputs_slice, heap.alloc());
    let dispatch_slice = dispatch_order.as_slice();
    let format_symbols_in_workers = maker.program().is_none();
    let num_chunks = row_count.div_ceil(ASSEMBLE_CHUNK_SIZE);
    let worker_count = assemble_workers.min(num_chunks).max(1);
    let next = bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0));
    let next_ref = &next;
    let assemble_done = core::sync::atomic::AtomicUsize::new(0);
    let assemble_done_ref = &assemble_done;
    let assemble_last_ms = core::sync::atomic::AtomicU64::new(0);
    let assemble_last_ms_ref = &assemble_last_ms;
    let assemble_clock = clock;
    let assemble_bin = bin_label;
    let crate_names_ref = crate_names;

    let mut sym_frame = if !format_symbols_in_workers {
        Some(Frame::with_reserve(16 << 20, bstd::mem::Tag::Other).map_err(|_| box_err(ExportCliError::Frame, heap))?)
    } else {
        None
    };

    let scope = cx.scope();
    scope.narrow_workers(workers, bstd::task::Class::Foreground);
    let mut handles = Vec::with_capacity_in(worker_count, shared);
    let est_per_worker = (row_count / worker_count).saturating_add(ASSEMBLE_CHUNK_SIZE);
    for _ in 0..worker_count {
        handles.push(scope.may_overlap(
            "export: assemble worker",
            4 << 20,
            move |wcx: &Cx| -> Result<_, core::convert::Infallible> {
                let worker_frame = match Frame::with_reserve(ASSEMBLE_WORKER_FRAME, bstd::mem::Tag::Other) {
                    Ok(f) => f,
                    Err(_) => return Ok(Err(AssembleWorkerError::Frame)),
                };
                let seen: &TreesSeen = worker_frame.alloc(TreesSeen::default());
                let worker_names = match run_names::names_in(
                    wcx,
                    root,
                    crates,
                    crate::job_texts::Procs::None,
                    seen,
                    impl_shelf,
                    &worker_frame,
                ) {
                    Ok(n) => n,
                    Err(_) => return Ok(Err(AssembleWorkerError::Worker("assemble worker names_in failed"))),
                };
                let mut row_frame = match Frame::with_reserve(ASSEMBLE_ROW_FRAME, bstd::mem::Tag::Other) {
                    Ok(f) => f,
                    Err(_) => return Ok(Err(AssembleWorkerError::Frame)),
                };
                let mut lib_paths: Map<ItemKey, Option<String<SharedAlloc<'static>>>, FixedState, SharedAlloc<'static>> =
                    Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(256) });
                let mut pos_cache: Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>> =
                    Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(128) });
                let mut local: Vec<(usize, Result<AssembledRow<'p>, AssembleWorkerError>), SharedAlloc<'static>> =
                    Vec::with_capacity_in(est_per_worker, shared);

                while let Some((start, end)) = steal_next_batch(next_ref, ASSEMBLE_CHUNK_SIZE, row_count) {
                    if wcx.check().is_err() {
                        return Ok(Err(AssembleWorkerError::Worker("assemble worker cancelled or timed out")));
                    }
                    for slot_idx in start..end {
                        row_frame.reset();
                        if row_frame.committed() > ASSEMBLE_ROW_TRIM {
                            row_frame.trim(ASSEMBLE_ROW_KEEP);
                        }
                        let row_erased = Erased::new(&row_frame);
                        let Some(&row_idx) = dispatch_slice.get(slot_idx) else {
                            continue;
                        };
                        let Some(input) = inputs_slice.get(row_idx) else {
                            continue;
                        };
                        let res = assemble_one_row(
                            input,
                            format_symbols_in_workers,
                            worker_names.records,
                            crate_names_ref,
                            &mut lib_paths,
                            &mut pos_cache,
                            row_erased.handle(),
                            shared,
                        );
                        local.push((row_idx, res));
                    }
                    let chunk_n = end.saturating_sub(start);
                    let done_n = assemble_done_ref
                        .fetch_add(chunk_n, core::sync::atomic::Ordering::Relaxed)
                        .saturating_add(chunk_n);
                    if watch.paths() {
                        let now_ms = u64::try_from(
                            assemble_clock.now().since(assemble_began).unwrap_or_default().as_millis(),
                        )
                        .unwrap_or(u64::MAX);
                        let prev = assemble_last_ms_ref.load(core::sync::atomic::Ordering::Relaxed);
                        if now_ms >= prev.saturating_add(blaze_screen::RUN_EVERY_MS)
                            && assemble_last_ms_ref
                                .compare_exchange(
                                    prev,
                                    now_ms,
                                    core::sync::atomic::Ordering::AcqRel,
                                    core::sync::atomic::Ordering::Relaxed,
                                )
                                .is_ok()
                        {
                            report_build_activity(
                                watch,
                                "assembling",
                                assemble_bin,
                                Some((done_n.min(row_count), row_count)),
                                worker_count,
                                "records",
                                now_ms,
                            );
                        }
                    }
                }
                Ok(Ok(local))
            },
        ));
    }

    // When `maker.program()` was constructed during this run, format instance symbol names on
    // the coordinator thread CONCURRENTLY while the parallel workers decode/materialize records
    // and datums, preserving 100% bit-identical symbol names for trait/impl members and locals.
    if let Some(ref mut sym_frame) = sym_frame {
        let mut sym_name_buf: AString<'_> = String::new_in(heap.alloc());
        let mut item_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(row_count / 4) });
        let mut lib_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(row_count / 8) });
        for row in 0..row_count {
            if walk.kind(row) == RowKind::Instance {
                let symbol = walk.symbol(row);
                let tabled = walk.tabled(row);
                let sym_name = format_symbol_name_fast(
                    symbol,
                    tabled,
                    walk.name(row),
                    maker,
                    records,
                    crate_names,
                    &mut item_paths,
                    &mut lib_paths,
                    &mut sym_name_buf,
                    sym_frame,
                    export_bump,
                );
                symbol_names.push((symbol, sym_name));
            }
        }
    }

    // Join all workers with panic isolation (Rule 20) and scatter results into exact `0..N` order.
    let mut assembled_slots: Vec<Option<Result<AssembledRow<'p>, AssembleWorkerError>>, SharedAlloc<'static>> =
        Vec::with_capacity_in(row_count, shared);
    for _ in 0..row_count {
        assembled_slots.push(None);
    }
    let mut infra_err: Option<AssembleWorkerError> = None;
    for handle in handles {
        match handle.join(cx) {
            Ok(Ok(part)) => {
                for (row_idx, res) in part {
                    let Some(slot) = assembled_slots.get_mut(row_idx) else {
                        infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker row index out of range"));
                        continue;
                    };
                    if slot.is_some() {
                        infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker duplicated row index"));
                        continue;
                    }
                    *slot = Some(res);
                }
            }
            Ok(Err(err)) => {
                if infra_err.is_none() {
                    infra_err = Some(err);
                }
            }
            Err(_) => {
                infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker task panicked or stopped"));
            }
        }
    }
    if scope.join(cx).is_err() {
        infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker scope join failed"));
    }
    if let Some(err) = infra_err {
        return Err(err.into_cli_error(heap));
    }

    // Fast deterministic linear merge in exact ascending `0..N` order (Rule 25).
    for (row_idx, slot) in assembled_slots.into_iter().enumerate() {
        let Some(res) = slot else {
            return Err(AssembleWorkerError::Worker("assemble worker missed row").into_cli_error(heap));
        };
        let assembled = res.map_err(|err| err.into_cli_error(heap))?;
        if let Some(name) = assembled.sym_name {
            let sym = inputs_slice.get(row_idx).map_or(CodeSymbol([0; 32]), |i| i.symbol);
            symbol_names.push((sym, export_bump.alloc_str(name.as_str())));
        }
        if let Some((sym, rec, tier)) = assembled.func {
            let view = match rec {
                AssembledRecord::Borrowed(v) => v,
                AssembledRecord::Materialized(bytes) => {
                    let copied: &'p [u8] = export_bump.alloc_slice_copy(bytes.as_slice());
                    CodeView::read(copied).map_err(|why| {
                        box_err(
                            ExportCliError::Materialize {
                                symbol: sym.0,
                                shown: owned_fmt(format_args!("read back: {why}"), frame, heap.alloc()),
                            },
                            heap,
                        )
                    })?
                }
            };
            functions.push(Function { symbol: sym, record: view, tier });
        }
        for d in assembled.datums {
            if seen_data.insert(d.target) {
                let words = export_bump.alloc_slice_copy(d.words.as_slice());
                let outside = export_bump.alloc_slice_copy(d.outside.as_slice());
                data.push(Data {
                    target: d.target,
                    bytes: d.bytes,
                    align: d.align,
                    words,
                    outside,
                    place: d.place,
                });
                if d.target.space == Space::Tls {
                    *tls_count += 1;
                }
            }
        }
    }
    Ok(())
}

/// Serial row assembly path for small binaries or single-worker invocations.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "serial row assembly decodes and materializes rows directly into ProgramIn vectors")]
pub(super) fn assemble_rows_serial<'p, 'n>(
    walk: &Walk<'_>,
    maker: &Maker<'n, crate::code_pool::PoolGrant<crate::run_ids::Runnable>, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    assemble_inputs: &[AssembleRowInput<'p>],
    assemble_began: bstd::clock::Instant,
    phases: &Phases,
    watch: &dyn blaze_screen::Watch,
    bin_label: &str,
    functions: &mut AVec<'static, Function<'p>>,
    symbol_names: &mut AVec<'static, (CodeSymbol, &'p str)>,
    data: &mut AVec<'static, Data<'p>>,
    seen_data: &mut Set<Target, FixedState, Alloc<'static>>,
    tls_count: &mut usize,
    export_bump: Bump<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let mut sym_name_buf: AString<'_> = String::new_in(heap.alloc());
    let mut item_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(assemble_inputs.len() / 4) });
    let mut lib_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(assemble_inputs.len() / 8) });
    let mut sym_frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;

    for (row, input) in assemble_inputs.iter().enumerate() {
        if row.is_multiple_of(256) {
            let elapsed_ms = phases.since(assemble_began) / 1_000_000;
            report_build_activity(
                watch,
                "assembling",
                bin_label,
                Some((row, assemble_inputs.len())),
                1,
                "records",
                elapsed_ms,
            );
        }
        let symbol = input.symbol;
        if input.kind == RowKind::Instance {
            let sym_name = format_symbol_name_fast(
                symbol,
                input.tabled,
                walk.name(row),
                maker,
                records,
                crate_names,
                &mut item_paths,
                &mut lib_paths,
                &mut sym_name_buf,
                &mut sym_frame,
                export_bump,
            );
            symbol_names.push((symbol, sym_name));
        }
        match input.payload {
            AssemblePayload::LtoCached { raw_lto_bytes } => {
                let hdr = decode_lto_scc_header(raw_lto_bytes)
                    .ok_or_else(|| box_err(ExportCliError::Decode { symbol: symbol.0, what: "BLZOLT01 header", shown: owned_str("corrupt BLZOLT01 record", heap.alloc()) }, heap))?;
                let raw_view = CodeView::read(hdr.record)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "LTO code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                let view = materialize_positionless(
                    symbol,
                    raw_view,
                    |item, site| records.source_position(item, site, heap.alloc()),
                    frame,
                    export_bump,
                    heap,
                )
                .map_err(|e| box_err(e, heap))?;
                functions.push(Function { symbol, record: view, tier: Tier::Optimized });
                hdr.each_vtable(|vtable_sym, datum_bytes| {
                    push_datum(
                        data,
                        seen_data,
                        tls_count,
                        Target { space: Space::Vtable, symbol: vtable_sym },
                        datum_bytes,
                        frame,
                        export_bump,
                        heap,
                    )
                })?;
            }
            AssemblePayload::LtoInline { record, vtable_data } => {
                let raw_view = CodeView::read(record)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "LTO code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                let view = materialize_positionless(
                    symbol,
                    raw_view,
                    |item, site| records.source_position(item, site, heap.alloc()),
                    frame,
                    export_bump,
                    heap,
                )
                .map_err(|e| box_err(e, heap))?;
                functions.push(Function { symbol, record: view, tier: Tier::Optimized });
                for (vtable_sym, datum_bytes) in vtable_data.iter() {
                    push_datum(
                        data,
                        seen_data,
                        tls_count,
                        Target { space: Space::Vtable, symbol: *vtable_sym },
                        datum_bytes.as_slice(),
                        frame,
                        export_bump,
                        heap,
                    )?;
                }
            }
            AssemblePayload::UnbuiltStub { stub_bytes } => {
                let view = CodeView::read(stub_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "stub code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                functions.push(Function { symbol, record: view, tier: Tier::Fast });
            }
            AssemblePayload::Entry { entry_bytes } => {
                let rec_bytes = statics::entry_record(entry_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                match input.kind {
                    RowKind::Instance => {
                        let raw_view = CodeView::read(rec_bytes)
                            .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                        let view = materialize_positionless(
                            symbol,
                            raw_view,
                            |item, site| records.source_position(item, site, heap.alloc()),
                            frame,
                            export_bump,
                            heap,
                        )
                        .map_err(|e| box_err(e, heap))?;
                        functions.push(Function { symbol, record: view, tier: Tier::Fast });
                        statics::each_vtable_datum(
                            entry_bytes,
                            |vtable_sym, datum_bytes| {
                                push_datum(
                                    data,
                                    seen_data,
                                    tls_count,
                                    Target { space: Space::Vtable, symbol: vtable_sym },
                                    datum_bytes,
                                    frame,
                                    export_bump,
                                    heap,
                                )
                            },
                            |why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "vtable entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap),
                        )?;
                    }
                    RowKind::Static => {
                        push_datum(
                            data,
                            seen_data,
                            tls_count,
                            Target { space: Space::Static, symbol },
                            rec_bytes,
                            frame,
                            export_bump,
                            heap,
                        )?;
                        statics::each_vtable_datum(
                            entry_bytes,
                            |vtable_sym, datum_bytes| {
                                push_datum(
                                    data,
                                    seen_data,
                                    tls_count,
                                    Target { space: Space::Vtable, symbol: vtable_sym },
                                    datum_bytes,
                                    frame,
                                    export_bump,
                                    heap,
                                )
                            },
                            |why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "vtable entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap),
                        )?;
                    }
                    RowKind::ThreadLocal => {
                        push_datum(
                            data,
                            seen_data,
                            tls_count,
                            Target { space: Space::Tls, symbol },
                            rec_bytes,
                            frame,
                            export_bump,
                            heap,
                        )?;
                        statics::each_vtable_datum(
                            entry_bytes,
                            |vtable_sym, datum_bytes| {
                                push_datum(
                                    data,
                                    seen_data,
                                    tls_count,
                                    Target { space: Space::Vtable, symbol: vtable_sym },
                                    datum_bytes,
                                    frame,
                                    export_bump,
                                    heap,
                                )
                            },
                            |why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "vtable entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap),
                        )?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Phase 3 of `export_program`: pre-resolves store slices once on the coordinator, assembles
/// `ProgramIn` functions, datums, and symbol names (parallel or serial), and appends any TLS
/// getter/ender runtime records.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "export assemble phase pre-resolves store slices and delegates to parallel or serial row assembly")]
pub(super) fn assemble_export_rows<'p, 'n, D: blaze_core::Driver>(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource>,
    list: &blaze_world::crate_list::CrateList<'_>,
    walk: &Walk<'_>,
    maker: &Maker<'n, crate::code_pool::PoolGrant<crate::run_ids::Runnable>, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    lent: &'p blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &'p HomeCodeStore<'_, D>,
    outcomes: &'p [RowOutcome],
    tls_keys: Option<(CodeKey, CodeKey)>,
    assemble_began: bstd::clock::Instant,
    phases: &Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    bin_label: &str,
    export_bump: Bump<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<AssembledProgram<'p>, CliError> {
    let mut functions: AVec<'static, Function<'p>> = Vec::with_capacity_in(outcomes.len() + 2, heap.alloc());
    let mut symbol_names: AVec<'static, (CodeSymbol, &'p str)> = Vec::with_capacity_in(outcomes.len() + 2, heap.alloc());
    let crate_names = build_crate_name_map(list, heap.shared());
    let mut data: AVec<'static, Data<'p>> = Vec::new_in(heap.alloc());
    let mut seen_data: Set<Target, FixedState, Alloc<'static>> =
        Set::new(SetOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(outcomes.len() / 4) });
    let mut tls_count = 0usize;

    let mut assemble_inputs: AVec<'_, AssembleRowInput<'p>> = Vec::with_capacity_in(outcomes.len(), heap.alloc());
    for (row, outcome) in outcomes.iter().enumerate() {
        let symbol = walk.symbol(row);
        let tabled = walk.tabled(row);
        let kind = walk.kind(row);
        let payload = match outcome {
            RowOutcome::LtoCached(cas_key) => {
                let rec = lent
                    .get(cas_key)
                    .map_err(|why| box_err(ExportCliError::StoreRead { symbol: symbol.0, why }, heap))?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                AssemblePayload::LtoCached { raw_lto_bytes: rec.bytes }
            }
            RowOutcome::Lto { record, vtable_data } => AssemblePayload::LtoInline {
                record: record.as_slice(),
                vtable_data: vtable_data.as_slice(),
            },
            RowOutcome::UnbuiltStub(stub_bytes) => AssemblePayload::UnbuiltStub { stub_bytes: stub_bytes.as_slice() },
            RowOutcome::Keyed(key) => {
                let entry_bytes = entry_of(codes, *key)
                    .map_err(|why| box_err(ExportCliError::Store { symbol: symbol.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                AssemblePayload::Entry { entry_bytes }
            }
            RowOutcome::Unkeyed(bytes) => AssemblePayload::Entry { entry_bytes: bytes.as_slice() },
            RowOutcome::LirStub { .. } | RowOutcome::LirStubKeyed(_) => {
                return Err(box_err(
                    ExportCliError::Decode {
                        symbol: symbol.0,
                        what: "unemitted LIR-only walk stub",
                        shown: owned_str("BLZLRS01 stub remained at assemble time", heap.alloc()),
                    },
                    heap,
                ));
            }
        };
        assemble_inputs.push(AssembleRowInput { symbol, tabled, kind, payload });
    }

    let assemble_workers = usize::try_from(workers.get().min(cx.workers())).unwrap_or(1);
    if assemble_inputs.len() >= ASSEMBLE_PAR_MIN_ROWS && assemble_workers > 1 {
        assemble_rows_parallel(
            cx,
            workers,
            clock,
            root,
            crates,
            impl_shelf,
            walk,
            maker,
            records,
            &crate_names,
            assemble_inputs.as_slice(),
            assemble_workers,
            assemble_began,
            watch,
            bin_label,
            &mut functions,
            &mut symbol_names,
            &mut data,
            &mut seen_data,
            &mut tls_count,
            export_bump,
            frame,
            heap,
        )?;
    } else {
        assemble_rows_serial(
            walk,
            maker,
            records,
            &crate_names,
            assemble_inputs.as_slice(),
            assemble_began,
            phases,
            watch,
            bin_label,
            &mut functions,
            &mut symbol_names,
            &mut data,
            &mut seen_data,
            &mut tls_count,
            export_bump,
            frame,
            heap,
        )?;
    }
    drop(assemble_inputs);
    drop(seen_data);

    let tls_runtime = match tls_keys {
        Some((getter_key, ender_key)) => {
            let tls_getter_sym = blaze_ladder::symbols::tls_getter_symbol();
            let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol();
            let tls_ender_sym = blaze_ladder::tls_index::tls_ender_symbol();
            for (sym, key, what, sym_name) in [
                (tls_getter_sym, getter_key, "TLS getter", "__blaze_tls_getter"),
                (tls_ender_sym, ender_key, "TLS ender", "__blaze_tls_ender"),
            ] {
                let entry_bytes = entry_of(codes, key)
                    .map_err(|why| box_err(ExportCliError::Store { symbol: sym.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: sym.0 }, heap))?;
                let rec_bytes = statics::entry_record(entry_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: sym.0, what, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                let view = CodeView::read(rec_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: sym.0, what, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                functions.push(Function { symbol: sym, record: view, tier: Tier::Fast });
                symbol_names.push((sym, sym_name));
            }
            Some(TlsRuntime { descriptor: tls_desc_sym, ender: tls_ender_sym })
        }
        None => None,
    };

    Ok(AssembledProgram { functions, symbol_names, data, tls_count, tls_runtime })
}
