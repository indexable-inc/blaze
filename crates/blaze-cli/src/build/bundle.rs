//! Assemble a closed JIT boot image from the same records as `--compile-all`.

use blaze_code::record::{Space, Symbol};
use blaze_ladder::body_ids::RowKind;
use blaze_ladder::code_records::{Builder, CodeKey, entry_of, statics};
use blaze_ladder::run::make_one::NamesRecords;
use blaze_ladder::run::special::{EntryForm, Roots, Special, make_special};
use blaze_own::{AVec, Heap, Vec};
use blaze_text::Writes as _;
use blaze_text::adapt::PutDisplay as _;
use bstd::Cx;
use bstd::fs::Fs;
use bstd::mem::Frame;

use crate::boot_image::{DatumInput, Geometry, GroupInput, ImageView, NONE_U32, build_image};
use crate::code_store::HomeCodeStore;
use crate::CliError;

use super::error::{ExportCliError, box_err};
use super::walk::WalkState;
use super::walk_cache::RowOutcome;

fn refused(why: impl blaze_text::Show, frame: &Frame, heap: &'static Heap) -> CliError {
    let text = blaze_text::text_in(frame, |out| out.str("JIT bundle: ").show(&why));
    box_err(ExportCliError::JitLauncher { shown: super::error::owned_str(text.as_str(), heap.alloc()) }, heap)
}

fn read_entry<'a>(
    store: &'a dyn blaze_ladder::code_records::CodeStore,
    key: CodeKey,
    symbol: Symbol,
    frame: &Frame,
    heap: &'static Heap,
) -> Result<&'a [u8], CliError> {
    entry_of(store, key)
        .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("reading ").hex_bytes(&symbol.0).str(": ").put_display(&why)), frame, heap))?
        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))
}

pub(super) fn boot_image<D: blaze_core::Driver>(
    state: &WalkState<'_, '_, '_, '_, '_, D>,
    roots: &Roots<'_>,
    builder: &Builder,
    names: NamesRecords<'_>,
    frame: &Frame,
    heap: &'static Heap,
    out: &mut AVec<'_, u8>,
) -> Result<(), CliError> {
    if roots.form == EntryForm::Comptime {
        return Err(CliError::Usage("--bundle cannot launch a comptime entry"));
    }
    let alloc = heap.alloc();
    let mut records = Vec::new_in(alloc);
    let mut datums = Vec::new_in(alloc);
    let mut special_store = HomeCodeStore::new(state.lent);
    let mut specials = Vec::new_in(alloc);
    let descriptor = blaze_ladder::symbols::tls_desc_symbol();
    let getter = blaze_ladder::symbols::tls_getter_symbol();
    let mut has_tls = false;
    for (row, outcome) in state.outcomes.iter().enumerate() {
        let symbol = state.walk.symbol(row);
        let entry = match outcome {
            RowOutcome::Keyed(key) => read_entry(&state.codes, *key, symbol, frame, heap)?,
            RowOutcome::Unkeyed(bytes) => bytes.as_slice(),
            _ => return Err(refused(blaze_text::show_with(|out| _ = out.str("no executable record for ").hex_bytes(&symbol.0)), frame, heap)),
        };
        let malformed = |why| refused(blaze_text::show_with(|out| _ = out.str("decoding ").hex_bytes(&symbol.0).str(": ").put_display(&why)), frame, heap);
        let record = statics::entry_record(entry).map_err(malformed)?;
        match state.walk.kind(row) {
            RowKind::Instance => {
                let view = blaze_tier::record::read(record)
                    .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("decoding ").hex_bytes(&symbol.0).str(": ").put_display(&why)), frame, heap))?;
                has_tls |= (0..view.targets()).any(|i| {
                    let target = view.target(i);
                    target.space == Space::Tls || target.symbol == descriptor || target.symbol == getter
                });
                records.push((symbol, record));
            }
            RowKind::Static | RowKind::ThreadLocal => {
                has_tls |= state.walk.kind(row) == RowKind::ThreadLocal;
                datums.push(DatumInput { symbol: symbol.0, bytes: record });
            }
        }
        statics::each_vtable_datum(entry, |symbol, bytes| {
            datums.push(DatumInput { symbol: symbol.0, bytes });
            Ok(())
        }, malformed)?;
    }
    if let Some(shim) = roots.shim() {
        specials.push(Special::Shim(shim));
    }
    if has_tls {
        specials.extend_from_slice(&[Special::Getter, Special::Ender]);
    }
    let mut made = Vec::new_in(alloc);
    for special in specials.iter().copied() {
        let name = special.name();
        made.push(make_special(special, builder, &mut special_store, alloc)
            .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("generating ").str(name).str(": ").debug(&why)), frame, heap))?);
    }
    for special in made {
        let entry = read_entry(&special_store, special.key, special.symbol, frame, heap)?;
        let record = statics::entry_record(entry)
            .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("decoding generated ").hex_bytes(&special.symbol.0).str(": ").put_display(&why)), frame, heap))?;
        records.push((special.symbol, record));
    }

    let head = roots.head();
    let mut values = Vec::with_capacity_in(records.len(), alloc);
    for &(symbol, record) in records.iter() {
        let mut row = Vec::new_in(alloc);
        let needs_personality = crate::run_parent::record_publication(symbol.0, record, head.personality.is_none(), &mut row, || Ok(names))
            .map_err(|why| box_err(ExportCliError::BundleRecord { symbol: symbol.0, why }, heap))?;
        if needs_personality {
            return Err(refused(blaze_text::show_with(|out| _ = out.hex_bytes(&symbol.0).str(" requires a panic personality")), frame, heap));
        }
        values.push(row);
    }
    let mut groups = Vec::with_capacity_in(records.len(), alloc);
    for ((symbol, code_bytes), values) in records.iter().copied().zip(values.iter()) {
        groups.push(GroupInput {
            symbol: symbol.0,
            record_id: blaze_blake3::hash(code_bytes),
            code_bytes,
            values: values.as_slice(),
            // Datums belong to the image as a whole. Supply their table once.
            datums: if groups.is_empty() { datums.as_slice() } else { &[] },
            names_tls_desc: has_tls,
            slot_flags: 0,
        });
    }
    let image_error = |why| box_err(ExportCliError::BundleImage(why), heap);
    let geometry = Geometry::for_host().map_err(image_error)?;
    build_image(head, groups.as_slice(), geometry, false, alloc, out).map_err(image_error)?;
    crate::boot_image::set_bundle_entry_form(out, roots.form);
    let image = ImageView::read(out.as_slice()).map_err(image_error)?;
    for slot in (0..image.slot_count()).map(|i| image.slot(i)) {
        if slot.code_off == NONE_U32 {
            return Err(refused(blaze_text::show_with(|out| _ = out.str("unplaced BZBI01 slot ").hex_bytes(&slot.symbol)), frame, heap));
        }
    }
    Ok(())
}

pub(super) fn publish(
    cx: &Cx,
    fs: &Fs,
    host: &bstd::host::Host,
    output: &str,
    image: &[u8],
    frame: &Frame,
    heap: &'static Heap,
) -> Result<u64, CliError> {
    let exe = host.exe().map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("finding blaze executable: ").put_display(&why)), frame, heap))?;
    let path = crate::own_process::launcher_beside(&exe, frame)
        .map_err(|why| box_err(ExportCliError::LauncherBeside(why), heap))?;
    let launcher = crate::launcher_stub::read_file_bytes(path.as_str(), heap.alloc())
        .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("reading ").str(path.as_str()).str(": ").put_display(&why)), frame, heap))?;
    let bundle = blaze_export::bundle::assemble(launcher.as_slice(), image, heap.alloc())
        .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("embedding BZBI01 in ").str(path.as_str()).str(": ").show(&why)), frame, heap))?;
    super::link::write_executable(cx, fs, output, bundle.as_slice(), heap)?;
    u64::try_from(bundle.len()).map_err(|_| CliError::Usage("JIT bundle length too large"))
}
