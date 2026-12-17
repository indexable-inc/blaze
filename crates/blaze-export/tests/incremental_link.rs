//! Exercises full and incremental image emission with sealed AOT records.

#![feature(register_tool)]
#![register_tool(blaze)]

mod common;

use common::{TestResult, guard_bytes};
use core::convert::Infallible;

use blaze_code::record::{Space, Symbol, Target};
use blaze_export::{
    DeltaRefusal, Entry, ExportError, ExportLinkTimes, FileStamp, ImageSink,
    IncrementalLayoutConfig, IncrementalPatchResult, Panic, PatchBatch, PatchCommitState,
    Platform, RecordFunction, RecordsProgramIn, SequentialExportRunner, SlotEntry, SlotTable,
    Tier, apply_patch_batch_to_slice, export_records_par_into_sink_with_slots,
    plan_records_par_incremental_patch,
};
use blaze_own::Alloc;
use blaze_tier::record::{BasicDeclares, Emitted, RecordBytes, Reloc, RelocKind, declare, encoded, read, seal, seal_x86_64};

const ARM_NOP: u32 = 0xD503_201F;
const ARM_TRAP: [u8; 4] = 0xD420_0000u32.to_le_bytes();
const ARM_RET: u32 = 0xD65F_03C0;
const ARM_BRANCH: u32 = 0x1400_0000;
const PLATFORMS: [Platform; 3] = [Platform::MacosArm64, Platform::LinuxArm64, Platform::LinuxX86_64];

#[derive(Default)]
struct TestSink {
    image: Vec<u8>,
    writes: usize,
}

impl ImageSink for TestSink {
    type Error = Infallible;

    fn write_image<R>(
        &mut self,
        len: usize,
        write: impl FnOnce(&mut [u8]) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        self.writes += 1;
        self.image.clear();
        self.image.resize(len, 0);
        Ok(write(&mut self.image))
    }
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Tail calls keep the fixture independent of unwind metadata. The leaf adds one to the
/// value placed in the return register by its caller.
fn call(platform: Platform, target: Symbol, value: Option<u8>, nops: usize) -> TestResult<RecordBytes<'static>> {
    let mut record = Emitted::new_in(alloc());
    with alloc = record.allocator() {
        let (at, kind, addend) = if platform.is_x86_64() {
            for _ in 0..nops {
                record.code.push(0x90);
            }
            if let Some(value) = value {
                record.code.push(0xB8); // mov eax, imm32
                record.code.extend_from_slice(&u32::from(value).to_le_bytes());
            }
            record.code.push(0xE9); // jmp rel32
            let at = u32::try_from(record.code.len())?;
            record.code.extend_from_slice(&[0; 4]);
            (at, RelocKind::Pc32, -4)
        } else {
            for _ in 0..nops {
                record.code.extend_from_slice(&ARM_NOP.to_le_bytes());
            }
            if let Some(value) = value {
                let mov = 0x5280_0000 | (u32::from(value) << 5); // mov w0, imm16
                record.code.extend_from_slice(&mov.to_le_bytes());
            }
            let at = u32::try_from(record.code.len())?;
            record.code.extend_from_slice(&ARM_BRANCH.to_le_bytes());
            (at, RelocKind::Branch26, 0)
        };
        let target = record.target(Target { space: Space::Func, symbol: target });
        record.relocs.push(Reloc { at, in_relro: false, kind, target, addend });
        encode_record(platform, record)
    }
}

fn leaf(platform: Platform) -> TestResult<RecordBytes<'static>> {
    let mut record = Emitted::new_in(alloc());
    with alloc = record.allocator() {
        if platform.is_x86_64() {
            record.code.extend_from_slice(&[0x83, 0xC0, 0x01, 0xC3]); // add eax, 1; ret
        } else {
            record.code.extend_from_slice(&0x1100_0400u32.to_le_bytes()); // add w0, w0, #1
            record.code.extend_from_slice(&ARM_RET.to_le_bytes());
        }
        encode_record(platform, record)
    }
}

fn encode_record(platform: Platform, mut record: Emitted<'static>) -> TestResult<RecordBytes<'static>> {
    declare(&mut record, &BasicDeclares)?;
    let sealed = if platform.is_x86_64() { seal_x86_64(record) } else { seal(record) }?;
    Ok(encoded(&sealed, alloc()))
}

fn link(
    platform: Platform,
    symbols: [Symbol; 3],
    incremental: IncrementalLayoutConfig,
) -> TestResult<(Vec<u8>, ExportLinkTimes, SlotTable<'static>)> {
    let [main, helper, leaf_symbol] = symbols;
    let records = [
        call(platform, helper, None, 0)?,
        call(platform, leaf_symbol, Some(20), 0)?,
        leaf(platform)?,
    ];
    let functions: Vec<_> = symbols
        .iter()
        .zip(&records)
        .map(|(&symbol, bytes)| Ok(RecordFunction {
            symbol,
            record: read(bytes.as_slice())?,
            tier: Tier::Optimized,
        }))
        .collect::<Result<_, blaze_export::FormError>>()?;
    let program = RecordsProgramIn {
        name: "incremental-test",
        functions: &functions,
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
    let mut sink = TestSink::default();
    let (exported, times, slots) = export_records_par_into_sink_with_slots(
        &program, &[], platform, incremental, &mut sink, alloc(), &SequentialExportRunner,
    )??;
    assert_eq!(sink.writes, 1);
    let slots = slots.ok_or("missing slot table")?;
    assert_eq!(exported.len, u64::try_from(sink.image.len())?);
    assert_eq!(slots.image_len(), exported.len);
    assert_eq!(slots.platform(), platform);
    Ok((sink.image, times, slots))
}

fn slot_of(slots: &SlotTable<'_>, symbol: Symbol) -> TestResult<SlotEntry> {
    Ok(*slots.slot_of(symbol).ok_or("missing slot")?)
}

fn range(image: &[u8], at: u64, len: u64) -> TestResult<&[u8]> {
    let start = usize::try_from(at)?;
    let end = start.checked_add(usize::try_from(len)?).ok_or("image range overflow")?;
    image.get(start..end).ok_or_else(|| "range outside image".into())
}

fn read_u64(image: &[u8], at: u64) -> TestResult<u64> {
    Ok(u64::from_le_bytes(range(image, at, 8)?.try_into()?))
}

fn slot_bytes(image: &[u8], slot: SlotEntry) -> TestResult<&[u8]> {
    range(image, slot.at, slot.slot_cap)
}

fn assert_traps(platform: Platform, padding: &[u8]) {
    assert!(!padding.is_empty());
    if platform.is_x86_64() {
        assert!(padding.iter().all(|&byte| byte == 0xCC));
    } else {
        assert_eq!(padding.len() % ARM_TRAP.len(), 0);
        assert!(padding.chunks_exact(4).all(|word| word == ARM_TRAP));
    }
}

fn assert_branch(platform: Platform, image: &[u8], caller: SlotEntry, callee: SlotEntry) -> TestResult<()> {
    let at = caller.at + caller.code_len - 4;
    let pc = i64::try_from(at)?;
    let bytes = range(image, at, 4)?.try_into()?;
    let target = if platform.is_x86_64() {
        assert_eq!(range(image, at - 1, 1)?, &[0xE9]);
        pc + 4 + i64::from(i32::from_le_bytes(bytes))
    } else {
        let word = u32::from_le_bytes(bytes);
        assert_eq!(word >> 26, ARM_BRANCH >> 26);
        let signed_imm26 = i32::from_le_bytes((word << 6).to_le_bytes()) >> 6;
        pc + 4 * i64::from(signed_imm26)
    };
    assert_eq!(u64::try_from(target)?, callee.home_at);
    Ok(())
}

fn assert_got_target(platform: Platform, image: &[u8], slot: SlotEntry) -> TestResult<()> {
    assert_ne!(slot.got_at, 0);
    if platform == Platform::MacosArm64 {
        assert_eq!(slot.rela_at, 0);
        assert_eq!(read_u64(image, slot.got_at)? & 0x000F_FFFF_FFFF, slot.at);
    } else {
        assert_ne!(slot.rela_at, 0);
        assert_eq!(read_u64(image, slot.rela_at)?, slot.got_at);
        assert_eq!(read_u64(image, slot.rela_at + 8)?, if platform.is_x86_64() { 8 } else { 1027 });
        assert_eq!(read_u64(image, slot.rela_at + 16)?, slot.at);
    }
    Ok(())
}

fn assert_trampoline(platform: Platform, image: &[u8], slot: SlotEntry) -> TestResult<()> {
    let home = range(image, slot.home_at, slot.home_cap)?;
    let displacement = if platform.is_x86_64() {
        assert_eq!(&home[..2], &[0xFF, 0x25]);
        let displacement = i32::from_le_bytes(home[2..6].try_into()?);
        assert_traps(platform, &home[6..]);
        i64::try_from(slot.home_at + 6)? + i64::from(displacement)
    } else {
        let adrp = u32::from_le_bytes(home[..4].try_into()?);
        let ldr = u32::from_le_bytes(home[4..8].try_into()?);
        assert_eq!(adrp & 0x9F00_001F, 0x9000_0010);
        assert_eq!(ldr & 0xFFC0_03FF, 0xF940_0210);
        assert_eq!(&home[8..12], &0xD61F_0200u32.to_le_bytes());
        assert_traps(platform, &home[12..]);
        let imm = ((adrp >> 5) & 0x7_FFFF) << 2 | ((adrp >> 29) & 3);
        let pages = i32::from_le_bytes((imm << 11).to_le_bytes()) >> 11;
        let offset = i64::from((ldr >> 10) & 0xFFF) * 8;
        i64::try_from(slot.home_at & !4095)? + i64::from(pages) * 4096 + offset
    };
    assert_eq!(u64::try_from(displacement)?, slot.got_at);
    Ok(())
}

fn verify_image(platform: Platform, image: &[u8]) -> TestResult<()> {
    match platform {
        Platform::MacosArm64 => { blaze_export::check::macho(image)?; }
        Platform::LinuxArm64 => { blaze_export::check::elf(image)?; }
        Platform::LinuxX86_64 => { blaze_export::check::elf_x86_64(image)?; }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => { blaze_export::pe::verify_pe32plus(image)?; }
    }
    Ok(())
}

fn patch(image: &[u8], slots: &SlotTable<'_>, symbol: Symbol, record: &[u8]) -> TestResult<PatchBatch<'static>> {
    Ok(match plan_records_par_incremental_patch(
        image, slots, &[(symbol, read(record)?)], alloc(), &SequentialExportRunner,
    )? {
        IncrementalPatchResult::Patched(batch) => batch,
        IncrementalPatchResult::RequiresFullLink(reason) => return Err(reason.into()),
    })
}

#[test]
fn incremental_patches_in_place_then_relocates_through_canonical_home() -> TestResult<()> {
    let config = IncrementalLayoutConfig {
        // The two AArch64 moves need 2 KiB and 64 KiB of padded overflow space.
        overflow_pool_bytes: 128 * 1024,
        ..IncrementalLayoutConfig::PADDED
    };
    for platform in PLATFORMS {
        let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
        let [main, helper, leaf] = symbols;
        let (mut image, times, initial) = link(platform, symbols, config)?;
        assert_eq!(times.aot_full_relink_count, 1);
        assert_eq!(times.aot_parallel_mmap_atoms, u64::try_from(initial.slots().len())?);
        assert!(initial.is_incremental_padded());
        assert_eq!(initial.commit_state(), PatchCommitState::Clean);
        assert_eq!(initial.overflow_remaining(), config.overflow_pool_bytes);
        verify_image(platform, &image)?;
        for pair in initial.slots().windows(2) {
            assert!(pair[0].symbol < pair[1].symbol);
            assert_eq!(pair[0].got_at + 8, pair[1].got_at);
            if platform.is_linux() {
                assert_eq!(pair[0].rela_at + 24, pair[1].rela_at);
            }
        }

        for symbol in symbols {
            let slot = slot_of(&initial, symbol)?;
            assert_eq!(slot.at, slot.home_at);
            assert_eq!(slot.slot_cap, (slot.code_len * 2).max(64).next_power_of_two());
            assert_eq!(slot.slot_cap, slot.home_cap);
            assert_got_target(platform, &image, slot)?;
            assert_traps(platform, &slot_bytes(&image, slot)?[usize::try_from(slot.code_len)?..]);
        }
        let before = slot_of(&initial, helper)?;
        let main_before = slot_of(&initial, main)?;
        let unchanged_main = slot_bytes(&image, main_before)?.to_vec();
        let unchanged_header = range(&image, 0, initial.text_at)?.to_vec();

        let in_place = patch(&image, &initial, helper, call(platform, leaf, Some(41), 1)?.as_slice())?;
        assert_eq!(in_place.patched_atoms, 1);
        assert_eq!(in_place.relocated_atoms, 0);
        assert_eq!(in_place.link_times.aot_in_place_patched_atoms, 1);
        assert_eq!(in_place.link_times.aot_full_relink_count, 0);
        assert_eq!(in_place.updated_slots.generation(), initial.generation() + 1);
        let after = slot_of(&in_place.updated_slots, helper)?;
        assert_eq!((after.at, after.slot_cap), (before.at, before.slot_cap));
        assert!(after.code_len > before.code_len);
        assert_ne!(after.code_digest, before.code_digest);
        let expected_pages = if platform == Platform::MacosArm64 {
            (after.at + after.slot_cap - 1) / 4096 - after.at / 4096 + 1
        } else {
            0
        };
        assert_eq!(u64::try_from(in_place.rehashed_pages)?, expected_pages);
        apply_patch_batch_to_slice(&mut image, &in_place)?;
        verify_image(platform, &image)?;
        assert_branch(platform, &image, after, slot_of(&in_place.updated_slots, leaf)?)?;

        let nops = usize::try_from(before.slot_cap * 2)?;
        let moved = patch(&image, &in_place.updated_slots, helper, call(platform, leaf, Some(62), nops)?.as_slice())?;
        assert_eq!(moved.patched_atoms, 1);
        assert_eq!(moved.relocated_atoms, 1);
        assert_eq!(moved.link_times.aot_full_relink_count, 0);
        assert_eq!(moved.updated_slots.generation(), initial.generation() + 2);
        let grown = slot_of(&moved.updated_slots, helper)?;
        assert_ne!(grown.at, before.at);
        assert_eq!((grown.home_at, grown.home_cap, grown.got_at), (before.home_at, before.home_cap, before.got_at));
        apply_patch_batch_to_slice(&mut image, &moved)?;
        verify_image(platform, &image)?;
        assert_eq!(range(&image, 0, initial.text_at)?, unchanged_header.as_slice());
        assert_eq!(slot_bytes(&image, main_before)?, unchanged_main.as_slice());
        assert_branch(platform, &image, main_before, grown)?;
        assert_branch(platform, &image, grown, slot_of(&moved.updated_slots, leaf)?)?;
        assert_trampoline(platform, &image, grown)?;
        assert_got_target(platform, &image, grown)?;
        assert_traps(platform, &slot_bytes(&image, grown)?[usize::try_from(grown.code_len)?..]);

        let nops = usize::try_from(grown.slot_cap * 2)?;
        let moved_again = patch(&image, &moved.updated_slots, helper, call(platform, leaf, Some(79), nops)?.as_slice())?;
        assert_eq!(moved_again.relocated_atoms, 1);
        assert!(moved_again.updated_slots.free_holes().iter().any(|hole| hole.at == grown.at && hole.cap == grown.slot_cap));
        apply_patch_batch_to_slice(&mut image, &moved_again)?;
        verify_image(platform, &image)?;
        assert_traps(platform, slot_bytes(&image, grown)?);
        let newest = slot_of(&moved_again.updated_slots, helper)?;
        assert!(initial.overflow_range().contains(&newest.at));
        assert_trampoline(platform, &image, newest)?;
        assert_got_target(platform, &image, newest)?;
    }
    Ok(())
}

#[test]
fn incremental_refuses_invalid_baselines_and_exhausted_arena() -> TestResult<()> {
    for platform in PLATFORMS {
        let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
        let [_, helper, leaf] = symbols;
        let config = IncrementalLayoutConfig {
            min_slot_cap: 128,
            overflow_pool_bytes: 15,
            ..IncrementalLayoutConfig::PADDED
        };
        let (mut image, _, mut slots) = link(platform, symbols, config)?;
        let IncrementalPatchResult::Patched(empty) = plan_records_par_incremental_patch(
            &image, &slots, &[], alloc(), &SequentialExportRunner,
        )? else { panic!("no-op patch refused a valid baseline") };
        assert!(empty.spans().is_empty());
        assert_eq!((empty.patched_atoms, empty.relocated_atoms, empty.rehashed_pages), (0, 0, 0));
        assert_eq!(empty.link_times.aot_full_relink_count, 0);
        assert_eq!(empty.updated_slots, slots);
        assert_eq!(slot_of(&slots, helper)?.slot_cap, 128);
        assert_eq!(slots.overflow_remaining(), 16);
        let edit = call(platform, leaf, Some(42), 200)?;
        let changed = [(helper, read(edit.as_slice())?)];
        assert!(matches!(
            plan_records_par_incremental_patch(
                &image, &slots, &[changed[0], changed[0]], alloc(), &SequentialExportRunner,
            )?,
            IncrementalPatchResult::RequiresFullLink(DeltaRefusal::RelocLayoutChanged { symbol }) if symbol == helper
        ));
        let plan = |image: &[u8], slots: &SlotTable<'_>| {
            plan_records_par_incremental_patch(image, slots, &changed, alloc(), &SequentialExportRunner)
        };
        assert!(matches!(plan(&image, &slots)?, IncrementalPatchResult::RequiresFullLink(DeltaRefusal::SlotOverflow { symbol, .. }) if symbol == helper));
        assert!(matches!(plan(&image[..image.len() - 1], &slots)?, IncrementalPatchResult::RequiresFullLink(_)));
        image[0] ^= 1;
        assert!(matches!(plan(&image, &slots)?, IncrementalPatchResult::RequiresFullLink(_)));
        image[0] ^= 1;

        slots.set_commit_state(PatchCommitState::InProgress);
        assert!(slots.bump_generation());
        slots.set_file_stamp(FileStamp {
            dev: 1, ino: 2, len: slots.image_len(), mtime: -3, mtime_nsec: 4, ctime: 5, ctime_nsec: 6,
        });
        let mut encoded = guard_bytes(with alloc = alloc() { slots.encode()? });
        let restored = SlotTable::decode(&encoded, alloc())?;
        assert_eq!(restored, slots);
        assert!(matches!(plan(&image, &restored)?, IncrementalPatchResult::RequiresFullLink(_)));
        encoded[20] ^= 1;
        assert!(SlotTable::decode(&encoded, alloc()).is_err());
    }
    Ok(())
}
