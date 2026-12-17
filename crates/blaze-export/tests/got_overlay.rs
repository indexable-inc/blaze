//! Unit and deterministic simulation tests (DST) for:
//! - Strict `abi_hash` verification in `BLZSLT01` and incremental AOT patching.
//! - On-demand GOT trampoline stub activation (`plan_records_par_activate_got_stubs`).
//! - Startup `CodeRecord` GOT-Overlay (`BZOV01`) codec, integrity checks, ABI enforcement,
//!   64-bit veneer synthesis for far W^X slabs, and compact `--release` refusal.
//! - Crash / torn-write fault-injection DST with planted-bug controls (`blaze-sim`).

#![feature(register_tool)]
#![register_tool(blaze)]

mod common;

use common::{TestResult, guard_bytes};
use core::convert::Infallible;
use core::fmt;

use blaze_code::record::{Space, Symbol, Target};
use blaze_export::{
    DeltaRefusal, Entry, ExportError, ImageSink, IncrementalLayoutConfig, IncrementalPatchResult,
    OVERLAY_MAGIC, OverlayApplyError, OverlayCodecError, OverlayEntryIn, OverlayManifest, Panic,
    PatchCommitState, PatchEdit, Platform, RecordFunction, RecordsProgramIn,
    SequentialExportRunner, SlotTable, Tier, apply_patch_batch_to_slice, compute_record_abi_hash,
    encode_overlay, executable_matches_slots_identity, export_records_par_into_sink_with_slots,
    measure_overlay_slab, plan_overlay_application, plan_records_par_activate_got_stubs,
    plan_records_par_incremental_patch_checked,
};
use blaze_own::Alloc;
use blaze_sim::{Broken, Config, NoPlant, Planted, Tape, check, controls, plants};
use blaze_tier::record::{BasicDeclares, Emitted, RecordBytes, Reloc, RelocKind, declare, encoded, read, seal, seal_x86_64};

const PLATFORMS: [Platform; 3] = [Platform::MacosArm64, Platform::LinuxArm64, Platform::LinuxX86_64];

#[derive(Default)]
struct MemSink {
    image: Vec<u8>,
}

impl ImageSink for MemSink {
    type Error = Infallible;

    fn write_image<R>(
        &mut self,
        len: usize,
        write: impl FnOnce(&mut [u8]) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        self.image.clear();
        self.image.resize(len, 0);
        Ok(write(&mut self.image))
    }
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn encode_rec(platform: Platform, mut rec: Emitted<'static>) -> TestResult<RecordBytes<'static>> {
    declare(&mut rec, &BasicDeclares)?;
    let sealed = if platform.is_x86_64() { seal_x86_64(rec) } else { seal(rec) }?;
    Ok(encoded(&sealed, alloc()))
}

fn make_tail_call(platform: Platform, target: Symbol, value: u8, nops: usize) -> TestResult<RecordBytes<'static>> {
    let mut rec = Emitted::new_in(alloc());
    with alloc = rec.allocator() {
        let (at, kind, addend) = if platform.is_x86_64() {
            for _ in 0..nops {
                rec.code.push(0x90);
            }
            rec.code.push(0xB8); // mov eax, imm32
            rec.code.extend_from_slice(&u32::from(value).to_le_bytes());
            rec.code.push(0xE9); // jmp rel32
            let at = u32::try_from(rec.code.len())?;
            rec.code.extend_from_slice(&[0; 4]);
            (at, RelocKind::Pc32, -4)
        } else {
            for _ in 0..nops {
                rec.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
            }
            let mov = 0x5280_0000u32 | (u32::from(value) << 5);
            rec.code.extend_from_slice(&mov.to_le_bytes());
            let at = u32::try_from(rec.code.len())?;
            rec.code.extend_from_slice(&0x1400_0000u32.to_le_bytes()); // b target
            (at, RelocKind::Branch26, 0)
        };
        let target_idx = rec.target(Target { space: Space::Func, symbol: target });
        rec.relocs.push(Reloc { at, in_relro: false, kind, target: target_idx, addend });
        encode_rec(platform, rec)
    }
}

fn make_leaf(platform: Platform, add: u8) -> TestResult<RecordBytes<'static>> {
    let mut rec = Emitted::new_in(alloc());
    with alloc = rec.allocator() {
        if platform.is_x86_64() {
            rec.code.extend_from_slice(&[0x83, 0xC0, add, 0xC3]); // add eax, imm8; ret
        } else {
            let inst = 0x1100_0000u32 | (u32::from(add) << 10); // add w0, w0, #imm12
            rec.code.extend_from_slice(&inst.to_le_bytes());
            rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
        }
        encode_rec(platform, rec)
    }
}

fn link_three(
    platform: Platform,
    symbols: [Symbol; 3],
    config: IncrementalLayoutConfig,
) -> TestResult<(Vec<u8>, SlotTable<'static>)> {
    let [main, helper, leaf] = symbols;
    let recs = [
        make_tail_call(platform, helper, 1, 0)?,
        make_tail_call(platform, leaf, 10, 0)?,
        make_leaf(platform, 1)?,
    ];
    let fns: Vec<_> = symbols
        .iter()
        .zip(&recs)
        .map(|(&symbol, raw)| Ok(RecordFunction {
            symbol,
            record: read(raw.as_slice())?,
            tier: Tier::Optimized,
        }))
        .collect::<Result<_, blaze_export::FormError>>()?;
    let prog = RecordsProgramIn {
        name: "got-overlay-test",
        functions: &fns,
        data: &[],
        entry: Entry::CMain { main },
        panic: Panic::Abort,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    };
    let mut sink = MemSink::default();
    let (_, _, slots) = export_records_par_into_sink_with_slots(
        &prog,
        &[],
        platform,
        config,
        &mut sink,
        alloc(),
        &SequentialExportRunner,
    )??;
    Ok((sink.image, slots.ok_or("missing slot table")?))
}

fn verify_image(platform: Platform, image: &[u8]) -> TestResult<()> {
    match platform {
        Platform::MacosArm64 => {
            blaze_export::check::macho(image)?;
        }
        Platform::LinuxArm64 => {
            blaze_export::check::elf(image)?;
        }
        Platform::LinuxX86_64 => {
            blaze_export::check::elf_x86_64(image)?;
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => {
            blaze_export::pe::verify_pe32plus(image)?;
        }
    }
    Ok(())
}

#[test]
fn abi_hash_round_trip_and_strict_in_place_refusal() -> TestResult<()> {
    for platform in PLATFORMS {
        let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
        let [_, helper, leaf] = symbols;
        let (image, mut slots) = link_three(platform, symbols, IncrementalLayoutConfig::PADDED)?;

        let explicit_abi = [0xA5; 32];
        assert!(slots.set_slot_abi_hash(helper, explicit_abi));
        let encoded = guard_bytes(with alloc = alloc() { slots.encode()? });
        let decoded = SlotTable::decode(encoded.as_slice(), alloc())?;
        assert_eq!(decoded.slot_of(helper).ok_or("missing slot")?.abi_hash, explicit_abi);

        let edited = make_tail_call(platform, leaf, 42, 1)?;
        let edited_view = read(edited.as_slice())?;
        let mut wrong_abi = explicit_abi;
        wrong_abi[31] ^= 0x01;

        let refused = plan_records_par_incremental_patch_checked(
            &image,
            &decoded,
            &[PatchEdit { symbol: helper, record: edited_view, abi_hash: wrong_abi }],
            alloc(),
            &SequentialExportRunner,
        )?;
        assert!(matches!(
            refused,
            IncrementalPatchResult::RequiresFullLink(DeltaRefusal::AbiMismatch {
                symbol,
                expected,
                actual,
            }) if symbol == helper && expected == explicit_abi && actual == wrong_abi
        ));

        let ok = plan_records_par_incremental_patch_checked(
            &image,
            &decoded,
            &[PatchEdit { symbol: helper, record: edited_view, abi_hash: explicit_abi }],
            alloc(),
            &SequentialExportRunner,
        )?;
        let IncrementalPatchResult::Patched(batch) = ok else {
            panic!("matching abi_hash must patch in-place on {platform:?}");
        };
        assert_eq!(batch.patched_atoms, 1);
        assert_eq!(batch.relocated_atoms, 0);
        let mut patched_image = image.clone();
        apply_patch_batch_to_slice(&mut patched_image, &batch)?;
        verify_image(platform, &patched_image)?;
    }
    Ok(())
}

#[test]
fn activate_got_stubs_promotes_in_slot_functions_for_zero_disk_overlays() -> TestResult<()> {
    for platform in PLATFORMS {
        let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
        let [_, helper, leaf] = symbols;
        let (mut image, slots) = link_three(platform, symbols, IncrementalLayoutConfig::PADDED)?;
        let before = *slots.slot_of(helper).ok_or("missing slot")?;
        assert_eq!(before.at, before.home_at, "initially executes directly in-slot");

        let v2 = make_tail_call(platform, leaf, 55, 1)?;
        let v2_view = read(v2.as_slice())?;
        let edit = PatchEdit::from_record(helper, v2_view);
        let IncrementalPatchResult::Patched(batch) = plan_records_par_activate_got_stubs(
            &image,
            &slots,
            &[edit],
            alloc(),
            &SequentialExportRunner,
        )?
        else {
            panic!("GOT stub activation refused on {platform:?}");
        };
        assert_eq!(batch.relocated_atoms, 1);
        let after = *batch.updated_slots.slot_of(helper).ok_or("missing slot")?;
        assert_ne!(after.at, after.home_at, "function moved to overflow slab behind GOT stub");
        assert_eq!(after.home_at, before.home_at);
        assert_eq!(after.got_at, before.got_at);
        apply_patch_batch_to_slice(&mut image, &batch)?;
        verify_image(platform, &image)?;

        // Now plan a BZOV01 overlay on top: `has_live_got_stub` must be true!
        let v3 = make_tail_call(platform, leaf, 99, 2)?;
        let v3_view = read(v3.as_slice())?;
        let ov_bytes = guard_bytes(with alloc = alloc() {
            encode_overlay(
                platform,
                batch.updated_slots.binary_uuid(),
                batch.updated_slots.generation(),
                &[OverlayEntryIn::from_record(helper, v3_view)],
            )?
        });
        assert!(executable_matches_slots_identity(&image, &batch.updated_slots));
        let manifest = OverlayManifest::decode(&ov_bytes, alloc())?;
        let image_base = batch.updated_slots.runtime_vaddr(0, 0x0010_0000);
        let exec_base = image_base.wrapping_add(0x0040_0000);
        let plan =
            plan_overlay_application(&manifest, &batch.updated_slots, image_base, exec_base, alloc())?;
        assert_eq!(plan.got_swaps().len(), 1);
        let swap = plan.got_swaps()[0];
        assert_eq!(swap.symbol, helper);
        assert!(swap.has_live_got_stub);
        assert_eq!(swap.got_vm_addr, image_base.wrapping_add(after.got_at));
        assert_eq!(swap.expected_old_addr, image_base.wrapping_add(after.at));
        assert_eq!(swap.new_exec_addr, exec_base);
    }
    Ok(())
}

#[test]
fn bzov01_codec_rejects_corrupt_truncated_and_malformed_inputs() -> TestResult<()> {
    let platform = Platform::MacosArm64;
    let sym_a = Symbol::of_name("alpha");
    let sym_b = Symbol::of_name("beta");
    let rec_a = make_leaf(platform, 1)?;
    let rec_b = make_leaf(platform, 2)?;
    let uuid = [0x3Cu8; 16];

    let entries = [
        OverlayEntryIn::from_record(sym_b, read(rec_b.as_slice())?),
        OverlayEntryIn::from_record(sym_a, read(rec_a.as_slice())?),
    ];
    let encoded = guard_bytes(with alloc = alloc() { encode_overlay(platform, uuid, 7, &entries)? });
    assert_eq!(encoded.get(..6), Some(OVERLAY_MAGIC.as_slice()));

    let decoded = OverlayManifest::decode(&encoded, alloc())?;
    assert_eq!(decoded.platform, platform);
    assert_eq!(decoded.base_binary_uuid, uuid);
    assert_eq!(decoded.base_generation, 7);
    assert_eq!(decoded.entries().len(), 2);
    assert!(decoded.entries()[0].symbol < decoded.entries()[1].symbol);

    // Duplicate symbol refused at encode.
    let dup = [
        OverlayEntryIn::from_record(sym_a, read(rec_a.as_slice())?),
        OverlayEntryIn::from_record(sym_a, read(rec_a.as_slice())?),
    ];
    assert_eq!(
        with alloc = alloc() { encode_overlay(platform, uuid, 1, &dup) }.map(guard_bytes).err(),
        Some(OverlayCodecError::UnsortedOrDuplicate { symbol: sym_a })
    );

    // Arch mismatch refused at encode.
    let x64_rec = make_leaf(Platform::LinuxX86_64, 1)?;
    assert_eq!(
        with alloc = alloc() {
            encode_overlay(
                Platform::MacosArm64,
                uuid,
                1,
                &[OverlayEntryIn::from_record(sym_a, read(x64_rec.as_slice())?)],
            )
        }.map(guard_bytes).err(),
        Some(OverlayCodecError::ArchMismatch { symbol: sym_a })
    );

    // Truncated / empty / bad magic / checksum mismatch.
    assert!(matches!(OverlayManifest::decode(&[], alloc()), Err(OverlayCodecError::Truncated { .. })));
    assert!(matches!(
        OverlayManifest::decode(OVERLAY_MAGIC, alloc()),
        Err(OverlayCodecError::Truncated { .. })
    ));

    let mut bad_magic = encoded.as_slice().to_vec();
    bad_magic[0] = b'X';
    assert_eq!(OverlayManifest::decode(&bad_magic, alloc()).err(), Some(OverlayCodecError::BadMagic));

    let mut flipped = encoded.as_slice().to_vec();
    flipped[16] ^= 0x80;
    assert_eq!(
        OverlayManifest::decode(&flipped, alloc()).err(),
        Some(OverlayCodecError::ChecksumMismatch)
    );

    let truncated = &encoded[..encoded.len() - 1];
    assert!(OverlayManifest::decode(truncated, alloc()).is_err());

    let resign = |payload: &[u8]| -> Vec<u8> {
        let mut buf = payload.to_vec();
        let sum = blaze_ids::Hasher::new("blaze-export overlay bzov01").update(payload).finish().0;
        buf.extend_from_slice(&sum);
        buf
    };
    let base_payload = &encoded[..encoded.len() - 32];

    let mut extra = base_payload.to_vec();
    extra.extend_from_slice(&[1, 2, 3, 4]);
    assert_eq!(
        OverlayManifest::decode(&resign(&extra), alloc()).err(),
        Some(OverlayCodecError::TrailingBytes { extra: 4 })
    );

    let mut bad_ver = base_payload.to_vec();
    bad_ver[6..8].copy_from_slice(&99u16.to_le_bytes());
    assert_eq!(
        OverlayManifest::decode(&resign(&bad_ver), alloc()).err(),
        Some(OverlayCodecError::UnsupportedVersion { version: 99 })
    );

    let mut bad_flags = base_payload.to_vec();
    bad_flags[12..16].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(
        OverlayManifest::decode(&resign(&bad_flags), alloc()).err(),
        Some(OverlayCodecError::InvalidFlags { value: 1 })
    );

    let mut bad_reserved = base_payload.to_vec();
    bad_reserved[44..48].copy_from_slice(&7u32.to_le_bytes());
    assert_eq!(
        OverlayManifest::decode(&resign(&bad_reserved), alloc()).err(),
        Some(OverlayCodecError::InvalidReserved { value: 7 })
    );
    Ok(())
}

#[test]
fn bzov01_overlay_refuses_abi_mismatch_uuid_mismatch_and_compact_release_baseline() -> TestResult<()> {
    for platform in PLATFORMS {
        let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
        let [_, helper, leaf] = symbols;

        // 1. Compact `--release` baseline has 0 GOT slots -> must refuse overlay loudly.
        let (_, compact_slots) = link_three(platform, symbols, IncrementalLayoutConfig::COMPACT)?;
        assert!(!compact_slots.is_incremental_padded());
        assert_eq!(compact_slots.fn_got_at(), 0);
        let v2 = make_tail_call(platform, leaf, 7, 0)?;
        let compact_ov = guard_bytes(with alloc = alloc() {
            encode_overlay(
                platform,
                compact_slots.binary_uuid(),
                compact_slots.generation(),
                &[OverlayEntryIn::from_record(helper, read(v2.as_slice())?)],
            )?
        });
        let compact_manifest = OverlayManifest::decode(&compact_ov, alloc())?;
        assert_eq!(
            measure_overlay_slab(&compact_manifest, &compact_slots),
            Err(OverlayApplyError::BaselineNotPatchable)
        );

        // 2. Padded baseline refuses wrong binary UUID and wrong ABI hash.
        let (_, padded_slots) = link_three(platform, symbols, IncrementalLayoutConfig::PADDED)?;
        let slot = *padded_slots.slot_of(helper).ok_or("missing slot")?;

        let mut wrong_uuid = padded_slots.binary_uuid();
        wrong_uuid[0] ^= 0xFF;
        let bad_uuid_ov = guard_bytes(with alloc = alloc() {
            encode_overlay(
                platform,
                wrong_uuid,
                padded_slots.generation(),
                &[OverlayEntryIn::from_record(helper, read(v2.as_slice())?)],
            )?
        });
        let bad_uuid_manifest = OverlayManifest::decode(&bad_uuid_ov, alloc())?;
        assert!(matches!(
            measure_overlay_slab(&bad_uuid_manifest, &padded_slots),
            Err(OverlayApplyError::BinaryUuidMismatch { .. })
        ));

        let mut wrong_abi = slot.abi_hash;
        wrong_abi[7] ^= 0x42;
        let bad_abi_ov = guard_bytes(with alloc = alloc() {
            encode_overlay(
                platform,
                padded_slots.binary_uuid(),
                padded_slots.generation(),
                &[OverlayEntryIn {
                    symbol: helper,
                    expected_abi_hash: wrong_abi,
                    record: read(v2.as_slice())?,
                }],
            )?
        });
        let bad_abi_manifest = OverlayManifest::decode(&bad_abi_ov, alloc())?;
        assert_eq!(
            measure_overlay_slab(&bad_abi_manifest, &padded_slots),
            Err(OverlayApplyError::AbiHashMismatch {
                symbol: helper,
                expected: wrong_abi,
                actual: slot.abi_hash,
            })
        );
    }
    Ok(())
}

#[test]
fn bzov01_overlay_synthesizes_abs64_veneers_for_far_exec_slabs() -> TestResult<()> {
    for platform in PLATFORMS {
        let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
        let [_, helper, leaf] = symbols;
        let (_, slots) = link_three(platform, symbols, IncrementalLayoutConfig::PADDED)?;
        let v2 = make_tail_call(platform, leaf, 88, 1)?;
        let ov_bytes = guard_bytes(with alloc = alloc() {
            encode_overlay(
                platform,
                slots.binary_uuid(),
                slots.generation(),
                &[OverlayEntryIn::from_record(helper, read(v2.as_slice())?)],
            )?
        });
        let manifest = OverlayManifest::decode(&ov_bytes, alloc())?;

        // Place overlay slab 8 GiB away (exceeding both ARM64 ±128 MiB and x86-64 ±2 GiB direct
        // branch range!) so the planner MUST synthesize a 16-byte 64-bit absolute veneer.
        let image_base = slots.runtime_vaddr(0, 0x0020_0000);
        let far_exec_base = image_base.wrapping_add(0x2_0000_0000);
        let plan =
            plan_overlay_application(&manifest, &slots, image_base, far_exec_base, alloc())?;
        assert_eq!(plan.veneer_count, 1, "far overlay branch must synthesize 1 abs64 veneer on {platform:?}");
        assert_eq!(plan.got_swaps().len(), 1);
        let expected_leaf_addr = image_base.wrapping_add(slots.slot_of(leaf).ok_or("missing slot")?.home_at);
        let code = plan.code_bytes();
        let veneer = &code[code.len() - 16..];
        if platform.is_x86_64() {
            assert_eq!(&veneer[0..6], &[0xFF, 0x25, 0x00, 0x00, 0x00, 0x00]);
            assert_eq!(&veneer[6..14], &expected_leaf_addr.to_le_bytes());
            assert_eq!(&veneer[14..16], &[0xCC, 0xCC]);
        } else {
            assert_eq!(&veneer[0..4], &0x5800_0050u32.to_le_bytes()); // ldr x16, #8
            assert_eq!(&veneer[4..8], &0xD61F_0200u32.to_le_bytes()); // br x16
            assert_eq!(&veneer[8..16], &expected_leaf_addr.to_le_bytes());
        }
    }
    Ok(())
}

#[derive(Debug)]
enum DstViolation {
    Fixture(Box<dyn core::error::Error>),
    AcceptedTornPatch,
    AcceptedCorruptOverlay,
    AcceptedAbiMismatch,
    ImageInvalidAfterRecovery,
}

impl<E: core::error::Error + 'static> From<E> for DstViolation {
    fn from(error: E) -> Self {
        Self::Fixture(Box::new(error))
    }
}

impl fmt::Display for DstViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixture(error) => write!(f, "overlay fixture failed: {error}"),
            Self::AcceptedTornPatch | Self::AcceptedCorruptOverlay | Self::AcceptedAbiMismatch
            | Self::ImageInvalidAfterRecovery => write!(f, "{self:?}"),
        }
    }
}

plants! {
    enum OverlayPlant breaks DstViolation {
        None,
        SkipInProgressSeal => DstViolation::AcceptedTornPatch,
        SkipOverlayChecksum => DstViolation::AcceptedCorruptOverlay,
        SkipAbiCheck => DstViolation::AcceptedAbiMismatch,
    }
}

fn run_overlay_crash_dst(
    tape: &Tape,
    plant: impl Planted<OverlayPlant>,
) -> Result<(), DstViolation> {
    let platform = *tape.one_of(&PLATFORMS, "platform");
    let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
    let [_, helper, leaf] = symbols;
    let config = IncrementalLayoutConfig {
        overflow_pool_bytes: 64 * 1024,
        ..IncrementalLayoutConfig::PADDED
    };
    let (mut disk_image, mut disk_slots) = link_three(platform, symbols, config).map_err(DstViolation::Fixture)?;
    let mut disk_slots_bytes = guard_bytes(with alloc = alloc() { disk_slots.encode()? });
    let mut next_val: u8 = 2;

    let steps = tape.int_in::<usize>(2..=5, "steps");
    for _ in 0..steps {
        let action = tape.int_in::<usize>(0..=3, "action");
        match action {
            // 0: Normal in-place or overflow incremental patch + atomic staging rollback on torn write.
            0 => {
                let grow = tape.bool("grow");
                let nops = if grow { 40 } else { tape.int_in::<usize>(0..=2, "nops") };
                let rec = make_tail_call(platform, leaf, next_val, nops).map_err(DstViolation::Fixture)?;
                next_val = next_val.wrapping_add(1);
                let rec_view = read(rec.as_slice())?;
                let edit = PatchEdit::from_record(helper, rec_view);
                let prev_slots = SlotTable::decode(disk_slots_bytes.as_slice(), alloc())?;
                let IncrementalPatchResult::Patched(mut batch) =
                    plan_records_par_incremental_patch_checked(
                        &disk_image,
                        &prev_slots,
                        &[edit],
                        alloc(),
                        &SequentialExportRunner,
                    )?
                else {
                    continue;
                };

                let inject_crash = tape.bool("inject_crash");
                if inject_crash {
                    // Simulate crash mid-write: seal InProgress first (unless planted bug skips it).
                    let mut in_prog = prev_slots.clone_in(alloc());
                    if !plant.has(OverlayPlant::SkipInProgressSeal) {
                        in_prog.set_commit_state(PatchCommitState::InProgress);
                    }
                    let sealed_sidecar = guard_bytes(with alloc = alloc() { in_prog.encode()? });
                    let mut torn_image = disk_image.clone();
                    if let Some(first_span) = batch.spans().first() {
                        let off = usize::try_from(first_span.file_offset)?;
                        torn_image[off] ^= 0xFF;
                    }
                    let recovered_slots =
                        SlotTable::decode(sealed_sidecar.as_slice(), alloc())?;
                    let next_attempt = plan_records_par_incremental_patch_checked(
                        &torn_image,
                        &recovered_slots,
                        &[edit],
                        alloc(),
                        &SequentialExportRunner,
                    )?;
                    if plant.has(OverlayPlant::SkipInProgressSeal) {
                        if recovered_slots.commit_state() != PatchCommitState::InProgress {
                            return Err(DstViolation::AcceptedTornPatch);
                        }
                    } else if !matches!(
                        next_attempt,
                        IncrementalPatchResult::RequiresFullLink(DeltaRefusal::PatchInProgress)
                    ) {
                        return Err(DstViolation::AcceptedTornPatch);
                    }
                    // Rollback invariant: original committed disk_image remains valid!
                    if match platform {
                        Platform::MacosArm64 => blaze_export::check::macho(&disk_image).is_err(),
                        Platform::LinuxArm64 => blaze_export::check::elf(&disk_image).is_err(),
                        Platform::LinuxX86_64 => blaze_export::check::elf_x86_64(&disk_image).is_err(),
                        Platform::WindowsX86_64 | Platform::WindowsArm64 => blaze_export::pe::verify_pe32plus(&disk_image).is_err(),
                    } {
                        return Err(DstViolation::ImageInvalidAfterRecovery);
                    }
                } else {
                    apply_patch_batch_to_slice(&mut disk_image, &batch)?;
                    batch.updated_slots.set_commit_state(PatchCommitState::Clean);
                    disk_slots = batch.updated_slots;
                    disk_slots_bytes = guard_bytes(with alloc = alloc() { disk_slots.encode()? });
                }
            }
            // 1: Corrupt or torn BZOV01 file must always be refused.
            1 => {
                let rec = make_tail_call(platform, leaf, next_val, 0).map_err(DstViolation::Fixture)?;
                next_val = next_val.wrapping_add(1);
                let ov = guard_bytes(with alloc = alloc() {
                    encode_overlay(
                        platform,
                        disk_slots.binary_uuid(),
                        disk_slots.generation(),
                        &[OverlayEntryIn::from_record(helper, read(rec.as_slice())?)],
                    )?
                });
                let mut torn = ov.as_slice().to_vec();
                let flip_at = tape.int_in::<usize>(0..=torn.len() - 1, "flip_at");
                torn[flip_at] ^= 0x01;
                let decoded_ok = if plant.has(OverlayPlant::SkipOverlayChecksum) {
                    // Planted bug: decoder skips checksum verification and parses unverified bytes.
                    OverlayManifest::decode(&ov, alloc()).is_ok()
                } else {
                    OverlayManifest::decode(&torn, alloc()).is_ok()
                };
                if decoded_ok {
                    return Err(DstViolation::AcceptedCorruptOverlay);
                }
            }
            // 2: ABI mismatch on BZOV01 overlay must always be refused.
            2 => {
                let rec = make_tail_call(platform, leaf, next_val, 0).map_err(DstViolation::Fixture)?;
                next_val = next_val.wrapping_add(1);
                let rec_view = read(rec.as_slice())?;
                let baseline_abi = compute_record_abi_hash(helper, rec_view, None);
                let mut bad_abi = baseline_abi;
                let idx = tape.int_in::<usize>(0..=31, "abi_byte");
                bad_abi[idx] ^= 0xFF;
                let abi_checked = if plant.has(OverlayPlant::SkipAbiCheck) {
                    // Planted bug: substitute baseline ABI so planner skips catching the mismatch.
                    baseline_abi
                } else {
                    bad_abi
                };
                let ov = guard_bytes(with alloc = alloc() {
                    encode_overlay(
                        platform,
                        disk_slots.binary_uuid(),
                        disk_slots.generation(),
                        &[OverlayEntryIn { symbol: helper, expected_abi_hash: abi_checked, record: rec_view }],
                    )?
                });
                let manifest = OverlayManifest::decode(&ov, alloc())?;
                if measure_overlay_slab(&manifest, &disk_slots).is_ok() {
                    return Err(DstViolation::AcceptedAbiMismatch);
                }
            }
            // 3: Valid BZOV01 overlay planning at arbitrary ASLR slide + far W^X slab.
            _ => {
                let rec = make_tail_call(platform, leaf, next_val, tape.int_in::<usize>(0..=3, "nops")).map_err(DstViolation::Fixture)?;
                next_val = next_val.wrapping_add(1);
                let ov = guard_bytes(with alloc = alloc() {
                    encode_overlay(
                        platform,
                        disk_slots.binary_uuid(),
                        disk_slots.generation(),
                        &[OverlayEntryIn::from_record(helper, read(rec.as_slice())?)],
                    )?
                });
                let manifest = OverlayManifest::decode(&ov, alloc())?;
                let slide = tape.int_in::<u64>(1..=63, "slide") * 0x10_0000;
                let far = tape.bool("far_slab");
                let image_base = disk_slots.runtime_vaddr(0, slide);
                let exec_base = if far {
                    image_base.wrapping_add(0x2_0000_0000)
                } else {
                    image_base.wrapping_add(0x0040_0000)
                };
                let plan =
                    plan_overlay_application(&manifest, &disk_slots, image_base, exec_base, alloc())?;
                assert_eq!(plan.got_swaps().len(), 1);
                if far {
                    assert_eq!(plan.veneer_count, 1);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn dst_overlay_and_torn_write_crash_recovery_with_planted_bugs() {
    let config = Config::cases(48);
    check(config, |tape| run_overlay_crash_dst(tape, NoPlant).map_err(Broken::Oracle));
    controls(config, |tape, plant: OverlayPlant| {
        run_overlay_crash_dst(tape, plant).map_err(Broken::Oracle)
    });
}
