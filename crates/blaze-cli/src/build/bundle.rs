//! Assemble a standalone boot image from all or hot-only JIT records.

use blaze_cas::plain::Par as _;
use blaze_code::record::{Space, Symbol};
use blaze_hash::{FixedState, Set, SetOpts};
use blaze_ladder::body_ids::RowKind;
use blaze_ladder::code_records::{Builder, CodeKey, CodeStore, EntryError, EntryView, entry_under, statics};
use blaze_ladder::native_links::Platform;
use blaze_ladder::run::make_one::NamesRecords;
use blaze_ladder::run::special::{EntryForm, Roots, Special, make_special};
use blaze_launch::bundle_archive::{NativeArtifactInput, NativeArtifactKind};
use blaze_launch::wire::run::Symbol as ExportWord;
use blaze_own::{Alloc, Heap, Vec};
use blaze_text::Writes as _;
use blaze_text::adapt::PutDisplay as _;
use bstd::Cx;
use bstd::fs::Fs;
use bstd::mem::Frame;

use crate::boot_image::{DatumInput, Geometry, GroupInput, ImageView, NONE_U32, SlotEntry, build_image_par};
use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::engine_native::{NativeAsk, NativeLoadMode, NativeSend};
use crate::graph::TargetTriple;
use crate::store::CxPar;
use crate::CliError;

use super::BundleScope;
use super::error::{ExportCliError, box_err};
use super::walk::WalkState;
use super::walk_cache::RowOutcome;

pub(super) const TLS_SPECIALS: [Special<'static>; 2] = [Special::Getter, Special::Ender];

fn refused(why: impl blaze_text::Show, frame: &Frame, heap: &'static Heap) -> CliError {
    let mut text = blaze_own::String::new_in(frame);
    text.str("JIT bundle: ").show(&why);
    box_err(ExportCliError::JitLauncher { shown: super::error::owned_str(text.as_str(), heap.alloc()) }, heap)
}

fn read_entry<'a>(
    store: &'a dyn blaze_ladder::code_records::CodeStore,
    key: CodeKey,
    symbol: Symbol,
    frame: &Frame,
    heap: &'static Heap,
) -> Result<(CodeKey, &'a [u8]), CliError> {
    entry_under(store, key)
        .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("reading ").hex_bytes(&symbol.0).str(": ").put_display(&why)), frame, heap))?
        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))
}

/// Deterministic, host-path-free embedded archive filename for a `BNL2` native library.
fn native_archive_name<'f>(hex: &str, platform: Platform, frame: &'f Frame) -> blaze_own::String<&'f Frame> {
    let ext = match platform {
        Platform::MacosArm64 => ".dylib",
        Platform::LinuxArm64 | Platform::LinuxX86_64 => ".so",
    };
    let mut name = blaze_own::String::new_in(frame);
    name.str("lib").str(hex).str(ext);
    name
}

/// Only skipped function instances may supply lazy slots. The entry and
/// runtime hooks must have machine code even if listed among the skips.
fn validate_bundle_slots(
    scope: BundleScope,
    slots: impl Iterator<Item = SlotEntry>,
    personality_slot: u32,
    tls_ender_slot: u32,
    skipped_instances: &mut [[u8; 32]],
) -> Result<(), [u8; 32]> {
    skipped_instances.sort_unstable();
    let getter = blaze_ladder::symbols::tls_getter_symbol().0;
    let ender = blaze_ladder::tls_index::tls_ender_symbol().0;
    for (index, slot) in slots.enumerate() {
        if slot.code_off != NONE_U32 {
            continue;
        }
        let number = u32::try_from(index).map_err(|_| slot.symbol)?;
        if scope == BundleScope::All
            || number == NONE_U32
            || number == 0
            || number == personality_slot
            || number == tls_ender_slot
            || slot.symbol == getter
            || slot.symbol == ender
            || skipped_instances.binary_search(&slot.symbol).is_err()
        {
            return Err(slot.symbol);
        }
    }
    Ok(())
}

/// Scan the image once, preserving descriptor order for missing-word errors.
fn validate_native_exports(
    slots: impl Iterator<Item = SlotEntry>,
    words: &[ExportWord],
    alloc: Alloc<'_>,
) -> Result<(), [u8; 32]> {
    if words.is_empty() {
        return Ok(());
    }
    let mut missing = Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(words.len()) });
    for word in words {
        missing.insert(word.0);
    }
    for slot in slots {
        if slot.code_off != NONE_U32 && missing.remove(&slot.symbol) && missing.is_empty() {
            return Ok(());
        }
    }
    for word in words {
        if missing.contains(&word.0) {
            return Err(word.0);
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct BundleRecord<'a> {
    symbol: Symbol,
    proof: blaze_tier::record::VerifiedRecordBytes<'a>,
    id: [u8; 32],
    // None means the caller must resolve position slots with its NamesRecords.
    publication: Option<Result<bool, blaze_code::unwind::UnwindError>>,
}

impl<'a> BundleRecord<'a> {
    fn new(symbol: Symbol, entry: &EntryView<'a>, no_personality: bool) -> Self {
        let view = &entry.record;
        let bytes = view.bytes();
        // Position-free record_publication needs only the checked unwind rows.
        // Keep errors until publication so earlier stages still take precedence.
        let publication = if view.position_slots() != 0 {
            None
        } else if no_personality {
            Some(view.unwind().map(|rows| rows.lands()))
        } else {
            Some(Ok(false))
        };
        Self { symbol, proof: view.verified_bytes(), id: blaze_blake3::hash(bytes), publication }
    }
}

fn datum_input<'a>(symbol: Symbol, datum: &blaze_code::datum::DatumView<'a>) -> DatumInput<'a> {
    DatumInput { symbol: symbol.0, bytes: datum.encoded() }
}

#[expect(clippy::too_many_arguments, reason = "assembles a BZEX01 boot image plus optional embedded BNL2 native library into BZBA01")]
pub(super) fn boot_image<D: blaze_core::Driver>(
    cx: &Cx,
    native_ask: &NativeAsk<'_>,
    target: TargetTriple,
    native_send: Option<NativeSend<'_>>,
    state: &WalkState<'_, '_, '_, D>,
    roots: &Roots<'_>,
    bundle_scope: BundleScope,
    builder: &Builder,
    names: NamesRecords<'_>,
    frame: &Frame,
    heap: &'static Heap,
    // bundle_archive::encode writes directly into the publication buffer.
    out: &mut Vec<u8, Alloc<'_>>,
) -> Result<(), CliError> {
    if roots.form == EntryForm::Comptime {
        return Err(CliError::Usage("--bundle cannot launch a comptime entry"));
    }
    let _link_phase = crate::code_pool::enter_active_phase(
        crate::code_pool::BuildPhase::Link,
        cx.workers().max(1),
        "bundle::boot_image",
    );
    let alloc = heap.alloc();
    let shared = heap.shared();
    let par = CxPar::new(cx);
    // Only the command thread touches the walk and the store's RefCell-backed
    // index. Workers receive only borrowed entry bytes and plain row metadata.
    let mut entries = Vec::with_capacity_in(state.outcomes.len(), alloc);
    let mut skipped = Vec::new_in(alloc);
    // Decode the collected prefix before reporting a later read or walk error.
    let mut walk_error = None;
    for (row, outcome) in state.outcomes.iter().enumerate() {
        let symbol = state.walk.symbol(row);
        let kind = state.walk.kind(row);
        let (entry, proof) = match outcome {
            RowOutcome::Keyed(key) => match read_entry(&state.codes, *key, symbol, frame, heap) {
                Ok((under, bytes)) => (bytes, state.codes.pinned_record(under, bytes)),
                Err(why) => {
                    walk_error = Some(why);
                    break;
                }
            },
            RowOutcome::Unkeyed(bytes) => (bytes.as_slice(), None),
            RowOutcome::SkippedColdLazy => match (bundle_scope, kind) {
                (BundleScope::Hot, RowKind::Instance) => {
                    skipped.push(symbol.0);
                    continue;
                }
                (BundleScope::All, RowKind::Instance | RowKind::Static | RowKind::ThreadLocal)
                | (BundleScope::Hot, RowKind::Static | RowKind::ThreadLocal) => {
                    walk_error = Some(refused(blaze_text::show_with(|out| _ = out.str("unexpected cold skip for ").hex_bytes(&symbol.0)), frame, heap));
                    break;
                }
            },
            RowOutcome::LirStub { .. }
            | RowOutcome::LirStubKeyed(_)
            | RowOutcome::Lto { .. }
            | RowOutcome::LtoCached(_)
            | RowOutcome::UnbuiltStub(_)
            | RowOutcome::DeadStripped
            | RowOutcome::Failed => {
                walk_error = Some(refused(blaze_text::show_with(|out| _ = out.str("no executable record for ").hex_bytes(&symbol.0)), frame, heap));
                break;
            }
        };
        entries.push((symbol, kind, entry, proof));
    }
    let tls_descriptor = blaze_ladder::symbols::tls_desc_symbol();
    let getter = blaze_ladder::symbols::tls_getter_symbol();
    let head = roots.head();
    let no_personality = head.personality.is_none();
    let rows = entries.as_slice();
    let decoded = par.map_range(rows.len(), 64, alloc, |lo, hi| {
        let mut records = Vec::with_capacity_in(hi - lo, shared);
        let mut datums = Vec::new_in(shared);
        let mut has_tls = false;
        for &(symbol, kind, bytes, proof) in rows.iter().skip(lo).take(hi - lo) {
            // One checked entry view supplies both the record and its vtables.
            let malformed = |why| (symbol, why);
            match kind {
                RowKind::Instance => {
                    let entry = EntryView::read_pinned(bytes, proof).map_err(malformed)?;
                    let view = &entry.record;
                    has_tls |= (0..view.targets()).any(|i| {
                        let reference = view.target(i);
                        reference.space == Space::Tls || reference.symbol == tls_descriptor || reference.symbol == getter
                    });
                    records.push(BundleRecord::new(symbol, &entry, no_personality));
                    entry.each_vtable(|s, d| {
                        datums.push(datum_input(s, &d));
                        Ok(())
                    }, malformed)?;
                }
                RowKind::Static | RowKind::ThreadLocal => {
                    let entry = statics::StaticEntryView::read(bytes).map_err(malformed)?;
                    has_tls |= kind == RowKind::ThreadLocal;
                    datums.push(datum_input(symbol, &entry.datum));
                    entry.each_vtable(|s, d| {
                        datums.push(datum_input(s, &d));
                        Ok(())
                    }, malformed)?;
                }
            }
        }
        Ok::<_, (Symbol, EntryError)>((records, datums, has_tls))
    });
    let mut records = Vec::with_capacity_in(entries.len(), alloc);
    drop(entries);
    let mut datums = Vec::new_in(alloc);
    let mut has_tls = false;
    for chunk in decoded {
        let (code, data, tls) = match chunk {
            Ok(decoded) => decoded,
            Err((symbol, why)) => {
                if let Some(later) = walk_error {
                    bstd::error::ignored(later, super::error::Ignore::AfterFailure);
                }
                let failure = refused(
                    blaze_text::show_with(|out| _ = out.str("decoding ").hex_bytes(&symbol.0).str(": ").put_display(&why)), frame, heap,
                );
                bstd::error::ignored(why, crate::Ignore::ReturnedAsText);
                return Err(failure);
            }
        };
        records.extend_from_slice(code.as_slice());
        datums.extend_from_slice(data.as_slice());
        has_tls |= tls;
    }
    if let Some(why) = walk_error {
        return Err(why);
    }
    let mut special_store = HomeCodeStore::new(state.lent);
    let mut specials = Vec::new_in(alloc);
    if let Some(shim) = roots.shim() {
        specials.push(Special::Shim(shim));
    }
    if has_tls {
        specials.extend_from_slice(&TLS_SPECIALS);
    }
    let mut made = Vec::new_in(alloc);
    for special in specials {
        let name = special.name();
        made.push(make_special(special, builder, &mut special_store, alloc)
            .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("generating ").str(name).str(": ").debug(&why)), frame, heap))?);
    }
    for special in made {
        let (under, entry) = read_entry(&special_store, special.key, special.symbol, frame, heap)?;
        let view = special_store.read_entry(under, entry)
            .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("decoding generated ").hex_bytes(&special.symbol.0).str(": ").put_display(&why)), frame, heap))?;
        records.push(BundleRecord::new(special.symbol, &view, no_personality));
    }

    let mut values = Vec::with_capacity_in(records.len(), alloc);
    for record in records.iter() {
        let symbol = record.symbol;
        let mut row = with alloc = alloc { crate::guarded::Scratch::new() };
        let needs_personality = match record.publication {
            Some(result) => result.map_err(|why| crate::run_parent::ParentError::Unwind { symbol: symbol.0, why }),
            None => with alloc = alloc {
                crate::run_parent::verified_publication(symbol.0, record.proof, no_personality, &mut row, || Ok(names))
            },
        }.map_err(|why| box_err(ExportCliError::BundleRecord { symbol: symbol.0, why }, heap))?;
        if needs_personality {
            return Err(refused(blaze_text::show_with(|out| _ = out.hex_bytes(&symbol.0).str(" requires a panic personality")), frame, heap));
        }
        values.push(row);
    }
    let mut groups = Vec::with_capacity_in(records.len(), alloc);
    for (record, row_values) in records.iter().zip(values.iter()) {
        groups.push(GroupInput {
            symbol: record.symbol.0,
            record_id: record.id,
            code_bytes: record.proof.bytes(),
            proof: Some(record.proof),
            values: row_values.as_slice(),
            // Datums belong to the image as a whole. Supply their table once.
            datums: if groups.is_empty() { datums.as_slice() } else { &[] },
            names_tls_desc: has_tls,
            slot_flags: 0,
        });
    }
    let image_error = |why| box_err(ExportCliError::BundleImage(why), heap);
    let geometry = Geometry::for_host().map_err(image_error)?;
    let mut boot_bytes = with alloc = shared.local() { crate::guarded::Scratch::new() };
    build_image_par(head, groups.as_slice(), geometry, false, shared, cx, &mut boot_bytes).map_err(image_error)?;
    crate::boot_image::set_bundle_flags(
        boot_bytes.as_mut_slice(), roots.form, bundle_scope == BundleScope::Hot,
    ).map_err(image_error)?;
    let image = ImageView::read(boot_bytes.as_slice()).map_err(image_error)?;
    let slots = || (0..image.slot_count()).map(|i| image.slot(i));
    validate_bundle_slots(
        bundle_scope, slots(), image.header.personality_slot, image.header.tls_ender_slot,
        skipped.as_mut_slice(),
    ).map_err(|symbol| refused(
        blaze_text::show_with(|out| _ = out.str("unplaced BZEX01 slot ").hex_bytes(&symbol)),
        frame,
        heap,
    ))?;

    if let Some(send) = native_send {
        validate_native_exports(slots(), send.words, alloc).map_err(|symbol| refused(
            blaze_text::show_with(|out| {
                _ = out.str("native library export word ").hex_bytes(&symbol)
                    .str(" has no placed body in BZEX01");
            }),
            frame,
            heap,
        ))?;
        let platform = crate::native_image::platform_for(target).ok_or_else(|| {
            refused(
                blaze_text::show_with(|out| {
                    _ = out.str("unsupported target for embedded native library: ").str(target.as_str());
                }),
                frame,
                heap,
            )
        })?;
        let home_root = native_ask.home_root.ok_or_else(|| {
            refused(
                blaze_text::show_with(|out| _ = out.str("BLAZE_HOME and HOME are unset; cannot read native library record")),
                frame,
                heap,
            )
        })?;
        let dir = home_root
            .open_subpath(cx, &native_ask.fs, crate::run_parent::RECORDS, frame)
            .map_err(|why| {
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
        if usize::try_from(descriptor.words) != Ok(send.words.len()) {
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
    let bundle = with alloc = heap.alloc() { blaze_export::bundle::assemble(launcher.as_slice(), image) }
        .map_err(|why| refused(blaze_text::show_with(|out| _ = out.str("embedding BZBA01 in ").str(path.as_str()).str(": ").show(&why)), frame, heap))?;
    let bundle = blaze_ladder::Covariant::new(bundle, heap.alloc());
    super::link::write_executable(cx, fs, output, bundle.as_slice(), heap)?;
    u64::try_from(bundle.len()).map_err(|_| CliError::Usage("JIT bundle length too large"))
}

#[cfg(test)]
mod tests {
    use super::{
        BundleScope, ExportWord, Frame, NONE_U32, Platform, SlotEntry, native_archive_name,
        validate_bundle_slots, validate_native_exports,
    };

    fn slot(symbol: [u8; 32], code_off: u32) -> SlotEntry {
        SlotEntry {
            symbol,
            record_id: [0; 32],
            code_off,
            code_len: if code_off == NONE_U32 { 0 } else { 4 },
            relro_off: 0,
            relro_len: 0,
            flags: 0,
        }
    }

    #[test]
    fn only_hot_accepts_known_skips_in_any_order() {
        let entry = slot([1; 32], 0);
        let a = [2; 32];
        let b = [3; 32];
        let slots = [entry, slot(a, NONE_U32), slot(b, NONE_U32)];
        let validate = |scope, skipped: &mut [[u8; 32]]| {
            validate_bundle_slots(scope, slots.iter().copied(), NONE_U32, NONE_U32, skipped)
        };
        assert_eq!(validate(BundleScope::All, &mut [a, b]), Err(a));
        assert_eq!(validate(BundleScope::Hot, &mut [a]), Err(b));
        assert_eq!(validate(BundleScope::Hot, &mut [a, b]), Ok(()));
        assert_eq!(validate(BundleScope::Hot, &mut [b, a]), Ok(()));
        assert_eq!(
            validate_bundle_slots(BundleScope::All, [entry].into_iter(), NONE_U32, NONE_U32, &mut []),
            Ok(())
        );
    }

    #[test]
    fn hot_never_accepts_skipped_entry_personality_or_tls_hooks() {
        let placed = [
            slot([1; 32], 0),
            slot([2; 32], 4),
            slot([3; 32], 8),
            slot(blaze_ladder::symbols::tls_getter_symbol().0, 12),
            slot(blaze_ladder::tls_index::tls_ender_symbol().0, 16),
        ];
        for i in 0..placed.len() {
            let mut slots = placed;
            let symbol = slots[i].symbol;
            slots[i] = slot(symbol, NONE_U32);
            assert_eq!(
                validate_bundle_slots(BundleScope::Hot, slots.into_iter(), 1, 2, &mut [symbol]),
                Err(symbol)
            );
        }
    }

    #[test]
    fn native_exports_require_placed_bodies_in_descriptor_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let slots = [slot([1; 32], 0), slot([2; 32], NONE_U32)];
        let placed = ExportWord([1; 32]);
        let skipped = ExportWord([2; 32]);
        let absent = ExportWord([3; 32]);
        let validate = |words: &[ExportWord]| validate_native_exports(slots.iter().copied(), words, alloc);
        assert_eq!(validate(&[]), Ok(()));
        assert_eq!(validate(&[placed, placed]), Ok(()));
        assert_eq!(validate(&[placed, absent, skipped]), Err(absent.0));
        assert_eq!(validate(&[skipped, absent]), Err(skipped.0));
    }

    #[test]
    fn native_archive_name_is_deterministic_and_host_path_free() -> Result<(), bstd::mem::MemError> {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other)?;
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
        Ok(())
    }
}
