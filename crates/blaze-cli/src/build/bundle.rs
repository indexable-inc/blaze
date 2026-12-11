//! Assemble a standalone boot image from all or hot-only JIT records.

use blaze_code::record::{Space, Symbol};
use blaze_ladder::body_ids::RowKind;
use blaze_ladder::code_records::{Builder, CodeKey, entry_of, statics};
use blaze_ladder::native_links::Platform;
use blaze_ladder::run::make_one::NamesRecords;
use blaze_ladder::run::special::{EntryForm, Roots, Special, make_special};
use blaze_launch::bundle_archive::{NativeArtifactInput, NativeArtifactKind};
use blaze_own::{AVec, Heap, Vec};
use blaze_text::Writes as _;
use blaze_text::adapt::PutDisplay as _;
use bstd::Cx;
use bstd::fs::Fs;
use bstd::mem::Frame;

use crate::boot_image::{DatumInput, Geometry, GroupInput, ImageView, NONE_U32, build_image};
use crate::code_store::HomeCodeStore;
use crate::engine_native::{NativeAsk, NativeLoadMode, NativeSend};
use crate::graph::TargetTriple;
use crate::CliError;

use super::error::{ExportCliError, box_err};
use super::walk::WalkState;
use super::walk_cache::RowOutcome;

pub(super) const TLS_SPECIALS: [Special<'static>; 2] = [Special::Getter, Special::Ender];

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

/// Deterministic, host-path-free embedded archive filename for a `BNL2` native library.
fn native_archive_name<'f>(hex: &str, platform: Platform, frame: &'f Frame) -> blaze_own::String<&'f Frame> {
    let ext = match platform {
        Platform::MacosArm64 => ".dylib",
        Platform::LinuxArm64 | Platform::LinuxX86_64 => ".so",
    };
    blaze_text::text_in(frame, |out| out.str("lib").str(hex).str(ext))
}

#[expect(clippy::too_many_arguments, reason = "assembles a BZBI01 boot image plus optional embedded BNL2 native library into BZBA01")]
pub(super) fn boot_image<D: blaze_core::Driver>(
    cx: &Cx,
    native_ask: &NativeAsk<'_>,
    target: TargetTriple,
    native_send: Option<NativeSend<'_>>,
    state: &WalkState<'_, '_, '_, D>,
    roots: &Roots<'_>,
    bundle_scope: super::BundleScope,
    builder: &Builder,
    names: NamesRecords<'_>,
    frame: &Frame,
    heap: &'static Heap,
    out: &mut AVec<'_, u8>,
) -> Result<(), CliError> {
    if roots.form == EntryForm::Comptime {
        return Err(CliError::Usage("--bundle cannot launch a comptime entry"));
    }
    let _link_phase = crate::code_pool::enter_active_phase(
        crate::code_pool::BuildPhase::Link,
        1,
        "bundle::boot_image",
    );
    let alloc = heap.alloc();
    let mut records = Vec::new_in(alloc);
    let mut skipped = Vec::new_in(alloc);
    let mut datums = Vec::new_in(alloc);
    let mut special_store = HomeCodeStore::new(state.lent);
    let mut specials = Vec::new_in(alloc);
    let descriptor = blaze_ladder::symbols::tls_desc_symbol();
    let getter = blaze_ladder::symbols::tls_getter_symbol();
    let mut has_tls = false;
    for (row, outcome) in state.outcomes.iter().enumerate() {
        let symbol = state.walk.symbol(row);
        let kind = state.walk.kind(row);
        let entry = match outcome {
            RowOutcome::Keyed(key) => read_entry(&state.codes, *key, symbol, frame, heap)?,
            RowOutcome::Unkeyed(bytes) => bytes.as_slice(),
            RowOutcome::SkippedColdLazy => match (bundle_scope, kind) {
                (super::BundleScope::Hot, RowKind::Instance) => {
                    skipped.push(symbol.0);
                    continue;
                }
                (super::BundleScope::All, RowKind::Instance | RowKind::Static | RowKind::ThreadLocal)
                | (super::BundleScope::Hot, RowKind::Static | RowKind::ThreadLocal) => {
                    return Err(refused(blaze_text::show_with(|out| _ = out.str("unexpected cold skip for ").hex_bytes(&symbol.0)), frame, heap));
                }
            },
            RowOutcome::LirStub { .. }
            | RowOutcome::LirStubKeyed(_)
            | RowOutcome::Lto { .. }
            | RowOutcome::LtoCached(_)
            | RowOutcome::UnbuiltStub(_)
            | RowOutcome::DeadStripped
            | RowOutcome::Failed => {
                return Err(refused(blaze_text::show_with(|out| _ = out.str("no executable record for ").hex_bytes(&symbol.0)), frame, heap));
            }
        };
        let malformed = |why| refused(blaze_text::show_with(|out| _ = out.str("decoding ").hex_bytes(&symbol.0).str(": ").put_display(&why)), frame, heap);
        let record = statics::entry_record(entry).map_err(malformed)?;
        match kind {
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
                has_tls |= kind == RowKind::ThreadLocal;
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
        specials.extend_from_slice(&TLS_SPECIALS);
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
    let mut boot_bytes = Vec::new_in(alloc);
    build_image(head, groups.as_slice(), geometry, false, alloc, &mut boot_bytes).map_err(image_error)?;
    crate::boot_image::set_bundle_entry_form(&mut boot_bytes, roots.form);
    match bundle_scope {
        super::BundleScope::All => {}
        super::BundleScope::Hot => crate::boot_image::set_bundle_hot_flag(&mut boot_bytes),
    }
    let image = ImageView::read(boot_bytes.as_slice()).map_err(image_error)?;
    skipped.as_mut_slice().sort_unstable();
    for i in 0..image.slot_count() {
        let slot = image.slot(i);
        if slot.code_off != NONE_U32 {
            continue;
        }
        let permitted = match bundle_scope {
            super::BundleScope::All => false,
            super::BundleScope::Hot => {
                i != 0
                    && i != image.header.personality_slot as usize
                    && i != image.header.tls_ender_slot as usize
                    && slot.symbol != getter.0
                    && skipped.as_slice().binary_search(&slot.symbol).is_ok()
            }
        };
        if !permitted {
            return Err(refused(blaze_text::show_with(|out| _ = out.str("unplaced BZBI01 slot ").hex_bytes(&slot.symbol)), frame, heap));
        }
    }

    if let Some(send) = native_send {
        if !send.words.is_empty() {
            let mut found = Vec::with_capacity_in(send.words.len(), alloc);
            found.resize(send.words.len(), false);
            for slot in (0..image.slot_count()).map(|i| image.slot(i)) {
                for (wi, word) in send.words.iter().enumerate() {
                    if slot.code_off != NONE_U32 && slot.symbol == word.0 {
                        found[wi] = true;
                    }
                }
            }
            for (wi, &present) in found.iter().enumerate() {
                if !present {
                    return Err(refused(
                        blaze_text::show_with(|out| {
                            _ = out
                                .str("native library export word ")
                                .hex_bytes(&send.words[wi].0)
                                .str(" has no placed body in BZBI01");
                        }),
                        frame,
                        heap,
                    ));
                }
            }
        }
        let platform = crate::native_image::platform_for(target).ok_or_else(|| {
            refused(
                blaze_text::show_with(|out| {
                    _ = out.str("unsupported target for embedded native library: ").str(target.as_str());
                }),
                frame,
                heap,
            )
        })?;
        let home = native_ask.home.ok_or_else(|| {
            refused(
                blaze_text::show_with(|out| _ = out.str("HOME is unset; cannot read native library record")),
                frame,
                heap,
            )
        })?;
        let records_rel = bstd::path::Path::new(crate::run_parent::RECORDS).map_err(|why| {
            refused(blaze_text::show_with(|out| _ = out.str("records folder path: ").put_display(&why)), frame, heap)
        })?;
        let dir = native_ask.fs.home(cx, home, &records_rel).map_err(|why| {
            refused(blaze_text::show_with(|out| _ = out.str("opening native records folder: ").put_display(&why)), frame, heap)
        })?;
        let file_rel = bstd::path::Path::new(send.hex).map_err(|why| {
            refused(blaze_text::show_with(|out| _ = out.str("native record filename: ").put_display(&why)), frame, heap)
        })?;
        let mapped = dir.open_map_read(cx, &file_rel).map_err(|why| {
            refused(
                blaze_text::show_with(|out| _ = out.str("reading native library ").str(send.hex).str(": ").put_display(&why)),
                frame,
                heap,
            )
        })?;
        let native_bytes = mapped.bytes();
        let (descriptor, _) = blaze_native::descriptor::read(native_bytes, platform).map_err(|why| {
            refused(
                blaze_text::show_with(|out| _ = out.str("verifying embedded BNL2 descriptor: ").debug(&why)),
                frame,
                heap,
            )
        })?;
        let expected_words = usize::try_from(descriptor.words).unwrap_or(usize::MAX);
        if expected_words != send.words.len() {
            return Err(refused(
                blaze_text::show_with(|out| {
                    _ = out
                        .str("BNL2 descriptor word count (")
                        .int(descriptor.words)
                        .str(") disagrees with NativeSend words (")
                        .int(send.words.len())
                        .str(")");
                }),
                frame,
                heap,
            ));
        }
        let mut word_syms = Vec::with_capacity_in(send.words.len(), alloc);
        for word in send.words {
            word_syms.push(word.0);
        }
        let archive_name = native_archive_name(send.hex, platform, frame);
        let entry = [NativeArtifactInput {
            record_id: send.library.0,
            kind: NativeArtifactKind::Bnl2Dylib,
            eager: send.load_mode == NativeLoadMode::Eager,
            name: archive_name.as_str(),
            target: target.as_str(),
            words: word_syms.as_slice(),
            payload: native_bytes,
        }];
        blaze_launch::bundle_archive::encode(boot_bytes.as_slice(), &entry, out).map_err(|why| {
            refused(blaze_text::show_with(|out| _ = out.str("encoding BZBA01 archive: ").put_display(&why)), frame, heap)
        })?;
    } else {
        blaze_launch::bundle_archive::encode(boot_bytes.as_slice(), &[], out).map_err(|why| {
            refused(blaze_text::show_with(|out| _ = out.str("encoding BZBA01 archive: ").put_display(&why)), frame, heap)
        })?;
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
        .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("embedding BZBA01 in ").str(path.as_str()).str(": ").show(&why)), frame, heap))?;
    super::link::write_executable(cx, fs, output, bundle.as_slice(), heap)?;
    u64::try_from(bundle.len()).map_err(|_| CliError::Usage("JIT bundle length too large"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_archive_name_is_deterministic_and_host_path_free() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let hex = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let mac = native_archive_name(hex, Platform::MacosArm64, &frame);
        let lin_a64 = native_archive_name(hex, Platform::LinuxArm64, &frame);
        let lin_x64 = native_archive_name(hex, Platform::LinuxX86_64, &frame);
        assert_eq!(mac.as_str(), "lib0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef.dylib");
        assert_eq!(lin_a64.as_str(), "lib0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef.so");
        assert_eq!(lin_x64.as_str(), "lib0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef.so");
        assert!(blaze_launch::bundle_archive::validate_archive_name(mac.as_str()));
        assert!(blaze_launch::bundle_archive::validate_archive_name(lin_a64.as_str()));
        assert!(blaze_launch::bundle_archive::validate_archive_name(lin_x64.as_str()));
    }
}
