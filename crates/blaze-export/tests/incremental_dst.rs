//! Exercises cold slice emission and incremental patching against a two-file crash model.

#![feature(register_tool)]
#![register_tool(blaze)]

mod common;

use common::guard_bytes;
use core::fmt;
use std::sync::Mutex;

use blaze_code::record::Symbol;
use blaze_export::{
    BulkIoBackend, BulkSliceWriter, DeltaRefusal, Entry, ExportError, FileStamp, IncrementalLayoutConfig,
    IncrementalPatchResult, Panic, PatchBatch, PatchCommitState, Platform, RecordFunction,
    RecordsProgramIn, SequentialExportRunner, SliceOutputSink, SlotEntry, SlotTable, SlotTableCodecError, Tier,
    export_records_par_into_slices_with_slots, flush_patch_batch_to_writer,
    plan_records_par_incremental_patch,
};
use blaze_own::Alloc;
use blaze_sim::{
    Broken, Config, NoPlant, Planted, Point, StorageFault, StorageFaultPoint, StorageFaultState,
    StorageFaultSwarm, StorageFaultTarget, Tape, TearGranularity, check, controls, plants,
};
use blaze_tier::record::{BasicDeclares, Emitted, RecordBytes, declare, encoded, read, seal, seal_x86_64};

const PLATFORMS: [Platform; 3] = [Platform::MacosArm64, Platform::LinuxArm64, Platform::LinuxX86_64];
const CONFIG: Config = Config::cases(64).must_reach_points(<StorageFaultPoint as Point>::IDS);
const TORN_WRITE_BYTES: usize = 4;

#[derive(Debug)]
enum Violation {
    Fixture(Box<dyn core::error::Error>),
    CausalPath,
    AcceptedPartialCommit,
    GotTarget,
    Neighbor,
    Signature,
    WrongBody,
}

impl fmt::Display for Violation {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Self::Fixture(error) = self {
            return write!(out, "incremental fixture failed: {error}");
        }
        write!(out, "{self:?}")
    }
}

impl<E: core::error::Error + 'static> From<E> for Violation {
    fn from(error: E) -> Self {
        Self::Fixture(Box::new(error))
    }
}

plants! {
    enum PatchPlant breaks Violation {
        None,
        SkipInProgressSeal => Violation::AcceptedPartialCommit,
        SkipGotUpdate => Violation::GotTarget,
        CorruptNeighborByte => Violation::Neighbor,
        SkipDirtyPageRehash => Violation::Signature,
    }
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn record(platform: Platform, value: u8, min_len: usize) -> Result<RecordBytes<'static>, Violation> {
    let mut emitted = Emitted::new_in(alloc());
    with alloc = emitted.allocator() {
        if platform.is_x86_64() {
            emitted.code.extend_from_slice(&[0xB8, value, 0, 0, 0]); // mov eax, imm32
            emitted.code.resize(min_len.saturating_sub(1).max(5), 0x90);
            emitted.code.push(0xC3);
        } else {
            emitted.code.extend_from_slice(&(0x5280_0000u32 | (u32::from(value) << 5)).to_le_bytes());
            while emitted.code.len() + 4 < min_len {
                emitted.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
            }
            emitted.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        }
    }
    declare(&mut emitted, &BasicDeclares)?;
    let sealed = if platform.is_x86_64() { seal_x86_64(emitted) } else { seal(emitted) }?;
    Ok(encoded(&sealed, alloc()))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Executable {
    image: Vec<u8>,
    stamp: FileStamp,
}

#[derive(Debug, PartialEq, Eq)]
enum WriteFailure {
    Torn,
    Poisoned,
    Bounds,
}

struct FaultWriter<'a> {
    image: Mutex<&'a mut [u8]>,
    keep_bytes: Option<usize>,
}

impl BulkSliceWriter for FaultWriter<'_> {
    type Error = WriteFailure;

    fn backend(&self) -> BulkIoBackend {
        BulkIoBackend::InMemory
    }

    fn write_slice_at(&self, offset: u64, bytes: &[u8]) -> Result<(), WriteFailure> {
        let len = self.keep_bytes.map_or(bytes.len(), |keep| keep.min(bytes.len()));
        let start = usize::try_from(offset).map_err(|_| WriteFailure::Bounds)?;
        self.image.lock().map_err(|_| WriteFailure::Poisoned)?
            .get_mut(start..).and_then(|tail| tail.get_mut(..len))
            .ok_or(WriteFailure::Bounds)?.copy_from_slice(&bytes[..len]);
        match self.keep_bytes {
            Some(_) => Err(WriteFailure::Torn),
            None => Ok(()),
        }
    }

    fn read_slice_at(&self, offset: u64, dst: &mut [u8]) -> Result<(), WriteFailure> {
        let start = usize::try_from(offset).map_err(|_| WriteFailure::Bounds)?;
        let image = self.image.lock().map_err(|_| WriteFailure::Poisoned)?;
        dst.copy_from_slice(image.get(start..).and_then(|tail| tail.get(..dst.len())).ok_or(WriteFailure::Bounds)?);
        Ok(())
    }
}

struct StagingSink<'a> {
    executable: &'a mut Executable,
    keep_bytes: Option<usize>,
}

impl SliceOutputSink for StagingSink<'_> {
    type Error = WriteFailure;
    type Writer<'w> = FaultWriter<'w> where Self: 'w;

    fn write_slices<T>(
        &mut self, len: usize, emit: impl FnOnce(&Self::Writer<'_>) -> Result<T, ExportError>,
    ) -> Result<Result<T, ExportError>, WriteFailure> {
        let mut staging = vec![0; len];
        let result = emit(&FaultWriter { image: Mutex::new(&mut staging), keep_bytes: self.keep_bytes });
        if result.is_ok() {
            self.executable.image = staging;
        }
        Ok(result)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Files {
    executable: Option<Executable>,
    sidecar: Option<Vec<u8>>,
}

fn encode_slots(slots: &SlotTable<'_>) -> Result<Vec<u8>, Violation> {
    Ok(guard_bytes(with alloc = alloc() { slots.encode()? }).as_slice().to_vec())
}

impl Files {
    fn clean_slots(&self) -> Result<Option<SlotTable<'static>>, Violation> {
        let (Some(exe), Some(sidecar)) = (&self.executable, self.sidecar.as_deref()) else {
            return Ok(None);
        };
        // A torn sidecar is a modeled fault. Allocation and planner errors are not.
        let slots = match SlotTable::decode(sidecar, alloc()) {
            Ok(slots) => slots,
            Err(SlotTableCodecError::Truncated { .. } | SlotTableCodecError::ChecksumMismatch) => return Ok(None),
            Err(error) => return Err(error.into()),
        };
        if slots.commit_state() != PatchCommitState::Clean
            || slots.image_len() != u64::try_from(exe.image.len())?
            || slots.file_stamp() != exe.stamp
        {
            return Ok(None);
        }
        // The production planner also verifies the native header and UUID/build ID
        // with no edits pending.
        match plan_records_par_incremental_patch(&exe.image, &slots, &[], alloc(), &SequentialExportRunner)? {
            IncrementalPatchResult::Patched(_) => Ok(Some(slots)),
            IncrementalPatchResult::RequiresFullLink(_) => Ok(None),
        }
    }
}

fn full_link(
    platform: Platform, symbols: [Symbol; 3], config: IncrementalLayoutConfig, records: &[Vec<u8>; 3],
    generation: u64, cold_keep_bytes: Option<usize>,
) -> Result<(Files, u64), Violation> {
    let functions = symbols.iter().zip(records).map(|(&symbol, bytes)| Ok(RecordFunction {
        symbol, record: read(bytes)?, tier: Tier::Optimized,
    })).collect::<Result<Vec<_>, blaze_export::FormError>>()?;
    let program = RecordsProgramIn {
        name: "incremental-dst", functions: &functions, data: &[], entry: Entry::CMain { main: symbols[0] },
        panic: Panic::Abort, personality: None, tls: None, profile: None, natives: None, exports: &[],
        inits: &[], bootstrap_init: None, symbol_names: &[], producer: None,
    };
    let mut executable = Executable::default();
    let export = |executable: &mut Executable, keep_bytes| {
        export_records_par_into_slices_with_slots(
            &program, &[], platform, config, &mut StagingSink { executable, keep_bytes },
            alloc(), &SequentialExportRunner,
        )
    };
    if cold_keep_bytes.is_some()
        && (!matches!(export(&mut executable, cold_keep_bytes), Err(WriteFailure::Torn))
            || executable != Executable::default())
    {
        return Err(Violation::AcceptedPartialCommit);
    }
    let (_, times, slots) = export(&mut executable, None).map_err(|failure| Violation::Fixture(format!("{failure:?}").into()))??;
    assert_eq!(times.aot_full_relink_count, 1);
    assert_eq!(times.aot_io_backend, BulkIoBackend::InMemory);
    let mut slots = slots.ok_or(Violation::CausalPath)?;
    executable.stamp = FileStamp { ino: generation, len: u64::try_from(executable.image.len())?, ..FileStamp::default() };
    slots.set_file_stamp(executable.stamp);
    let files = Files { executable: Some(executable), sidecar: Some(encode_slots(&slots)?) };
    Ok((files, times.aot_full_relink_count))
}

fn link(
    platform: Platform, symbols: [Symbol; 3], config: IncrementalLayoutConfig, cold_keep_bytes: usize,
) -> Result<Store, Violation> {
    let [a, b, c] = [9, 10, 11].map(|value| record(platform, value, 0));
    let records = [a?, b?, c?].map(|bytes| bytes.as_slice().to_vec());
    let (files, aot_full_relink_count) = full_link(platform, symbols, config, &records, 1, Some(cold_keep_bytes))?;
    let store = Store { platform, symbols, config, records, files, prior_sidecar: None, pending: None, aot_full_relink_count };
    store.check_reference()?;
    Ok(store)
}

struct Pending {
    executable: Executable,
    clean_sidecar: Vec<u8>,
}

struct Store {
    platform: Platform,
    symbols: [Symbol; 3],
    config: IncrementalLayoutConfig,
    records: [Vec<u8>; 3],
    files: Files,
    prior_sidecar: Option<Vec<u8>>,
    pending: Option<Pending>,
    aot_full_relink_count: u64,
}

fn executable_tear_size(fault: Option<StorageFault>) -> Option<usize> {
    match fault {
        Some(StorageFault::TornTail { artifact_slot: 0, keep_bytes, .. }) => Some(keep_bytes),
        Some(StorageFault::TornTail { .. })
        | Some(StorageFault::MissingArtifact { .. })
        | Some(StorageFault::StaleManifestRoot { .. })
        | Some(StorageFault::ReorderedSync { .. })
        | Some(StorageFault::CrashMidGc { .. })
        | None => None,
    }
}

impl Store {
    fn begin(
        &mut self, batch: &PatchBatch<'_>, fault: Option<StorageFault>, plant: &impl Planted<PatchPlant>,
    ) -> Result<(), Violation> {
        let mut executable = self.files.executable.clone().ok_or(Violation::CausalPath)?;
        if self.platform == Platform::MacosArm64 {
            executable.stamp.ino += 1;
        }
        executable.stamp.mtime += 1;
        let mut clean_slots = batch.updated_slots.clone_in(alloc());
        clean_slots.set_file_stamp(executable.stamp);
        let clean_sidecar = encode_slots(&clean_slots)?;
        if self.platform.is_linux() && !plant.has(PatchPlant::SkipInProgressSeal) {
            let mut in_progress = self.files.clean_slots()?.ok_or(Violation::CausalPath)?;
            in_progress.set_commit_state(PatchCommitState::InProgress);
            self.files.sidecar = Some(encode_slots(&in_progress)?);
        }
        let keep_bytes = executable_tear_size(fault);
        let written = flush_patch_batch_to_writer(
            &FaultWriter { image: Mutex::new(&mut executable.image), keep_bytes }, batch,
        );
        if !matches!((written, keep_bytes), (Err(WriteFailure::Torn), Some(_)) | (Ok(()), None)) {
            return Err(Violation::CausalPath);
        }
        self.pending = Some(Pending { executable, clean_sidecar });
        Ok(())
    }

    fn publish(&mut self) -> Result<(), Violation> {
        let pending = self.pending.take().ok_or(Violation::CausalPath)?;
        self.files.executable = Some(pending.executable);
        self.files.sidecar = Some(pending.clean_sidecar);
        Ok(())
    }

    fn relink(&mut self, generation: u64) -> Result<(), Violation> {
        let (files, count) = full_link(self.platform, self.symbols, self.config, &self.records, generation, None)?;
        self.files = files;
        self.aot_full_relink_count += count;
        Ok(())
    }

    fn check_reference(&self) -> Result<(), Violation> {
        let exe = self.files.executable.as_ref().ok_or(Violation::WrongBody)?;
        let slots = self.files.clean_slots()?.ok_or(Violation::WrongBody)?;
        validate_image(self.platform, &exe.image)?;
        for (&symbol, expected) in self.symbols.iter().zip(&self.records) {
            let slot = slots.slot_of(symbol).ok_or(Violation::WrongBody)?;
            if exe.image.get(range(slot.at, slot.code_len)) != Some(read(expected)?.code()) {
                return Err(Violation::WrongBody);
            }
        }
        Ok(())
    }
}

impl StorageFaultTarget for Store {
    type Error = Violation;

    fn inject_storage_fault(&mut self, fault: StorageFault) -> Result<(), Violation> {
        let pending = self.pending.take().ok_or(Violation::CausalPath)?;
        match fault {
            StorageFault::MissingArtifact { artifact_slot: 0 } => self.files.executable = None,
            StorageFault::MissingArtifact { .. } => self.files.sidecar = None,
            StorageFault::TornTail { artifact_slot: 0, .. } => {
                if self.platform.is_linux() {
                    // A partial pwrite can survive before the new file stamp is sealed.
                    self.files.executable.as_mut().ok_or(Violation::CausalPath)?.image = pending.executable.image;
                }
                // Mach-O staging is discarded before rename, so no partial bytes reach the name.
            }
            StorageFault::TornTail { keep_bytes, .. } => {
                self.files.sidecar.as_mut().ok_or(Violation::CausalPath)?.truncate(keep_bytes);
            }
            StorageFault::StaleManifestRoot { .. } => {
                self.files.executable = Some(pending.executable);
                self.files.sidecar = self.prior_sidecar.clone();
            }
            StorageFault::ReorderedSync { promote_slot, .. } => {
                // The sidecar synced first, while the named executable remained at its old stamp.
                assert_eq!(promote_slot, 1);
                self.files.sidecar = Some(pending.clean_sidecar);
            }
            StorageFault::CrashMidGc { phase } => {
                if phase == 0 {
                    self.prior_sidecar = None;
                } else {
                    // The new image survived rename/write, but the clean seal did not.
                    self.files.executable = Some(pending.executable);
                }
            }
        }
        Ok(())
    }
}

fn validate_image(platform: Platform, image: &[u8]) -> Result<(), Violation> {
    let valid = match platform {
        Platform::MacosArm64 => blaze_export::check::macho(image).is_ok(),
        Platform::LinuxArm64 => blaze_export::check::elf(image).is_ok(),
        Platform::LinuxX86_64 => blaze_export::check::elf_x86_64(image).is_ok(),
        Platform::WindowsX86_64 | Platform::WindowsArm64 => blaze_export::pe::verify_pe32plus(image).is_ok(),
    };
    if valid { Ok(()) } else { Err(Violation::Signature) }
}

fn range(at: u64, len: u64) -> core::ops::Range<usize> {
    let (Ok(start), Ok(size)) = (usize::try_from(at), usize::try_from(len)) else {
        panic!("fixture range {at:#x}+{len:#x} exceeds the host address space");
    };
    start..start + size
}

fn got_offset(platform: Platform, slot: &SlotEntry) -> u64 {
    if platform.is_linux() { slot.rela_at + 16 } else { slot.got_at }
}

fn trampoline_target(platform: Platform, image: &[u8], slot: &SlotEntry) -> Option<u64> {
    let home = &image[range(slot.home_at, slot.home_cap)];
    if platform.is_x86_64() {
        if home.get(..2)? != [0xFF, 0x25] { return None; }
        let disp = i32::from_le_bytes(*home.get(2..)?.first_chunk::<4>()?);
        return (slot.home_at + 6).checked_add_signed(i64::from(disp));
    }
    let adrp = u32::from_le_bytes(*home.first_chunk::<4>()?);
    let ldr = u32::from_le_bytes(*home.get(4..)?.first_chunk::<4>()?);
    if adrp & 0x9F00_001F != 0x9000_0010 || ldr & 0xFFC0_03FF != 0xF940_0210
        || home.get(8..12)? != 0xD61F_0200u32.to_le_bytes()
    {
        return None;
    }
    let imm = ((adrp >> 5) & 0x7_FFFF) << 2 | ((adrp >> 29) & 3);
    let pages = i32::from_le_bytes((imm << 11).to_le_bytes()) >> 11;
    (slot.home_at & !4095).checked_add_signed(i64::from(pages) * 4096 + i64::from((ldr >> 10) & 0xFFF) * 8)
}

fn edit(
    store: &mut Store, symbol: Symbol, new_record: &[u8], expected_at: Option<u64>,
    tape: &Tape, fault: Option<StorageFault>, plant: &impl Planted<PatchPlant>,
) -> Result<(), Violation> {
    let old_files = store.files.clone();
    let old_image = &old_files.executable.as_ref().ok_or(Violation::CausalPath)?.image;
    let old_slots = old_files.clean_slots()?.ok_or(Violation::CausalPath)?;
    let old = old_slots.slot_of(symbol).ok_or(Violation::CausalPath)?;
    let record = read(new_record)?;
    let edited = store.symbols.iter().position(|&candidate| candidate == symbol).ok_or(Violation::CausalPath)?;
    let changes = [(symbol, record)];
    let result = plan_records_par_incremental_patch(old_image, &old_slots, &changes, alloc(), &SequentialExportRunner)?;
    let IncrementalPatchResult::Patched(batch) = result else { return Err(Violation::CausalPath); };
    let moved = u64::try_from(record.code().len())? > old.slot_cap;
    if batch.link_times.aot_in_place_patched_atoms != 1 || batch.link_times.aot_full_relink_count != 0
        || batch.patched_atoms != 1 || batch.relocated_atoms != usize::from(moved)
    {
        return Err(Violation::CausalPath);
    }
    let slot = batch.updated_slots.slot_of(symbol).ok_or(Violation::CausalPath)?;
    if (slot.at != old.at) != moved || expected_at.is_some_and(|at| slot.at != at)
        || (slot.home_at, slot.home_cap, slot.got_at) != (old.home_at, old.home_cap, old.got_at)
    {
        return Err(Violation::CausalPath);
    }
    if let Some(fault) = fault {
        store.begin(&batch, Some(fault), plant)?;
        fault.apply(store, tape)?;
        if store.files.clean_slots()?.is_none() {
            store.records[edited] = new_record.to_vec();
            let count = store.aot_full_relink_count;
            // The new inode must differ from both the old name and any staged clone.
            store.relink(old_files.executable.as_ref().ok_or(Violation::CausalPath)?.stamp.ino + 2)?;
            assert_eq!(store.aot_full_relink_count, count + 1);
            store.prior_sidecar = old_files.sidecar;
            return store.check_reference();
        }
        // A crash before publishing a Mach-O clone can leave a valid baseline.
        // Accepting a modified executable under its old clean seal breaks the oracle.
        if store.files != old_files {
            return Err(Violation::AcceptedPartialCommit);
        }
    }
    store.begin(&batch, None, plant)?;
    let pending = store.pending.as_mut().ok_or(Violation::CausalPath)?;
    let image = &mut pending.executable.image;
    let neighbor = old_slots.slots().iter().filter(|s| s.symbol != symbol)
        .min_by_key(|s| s.at.abs_diff(old.at)).ok_or(Violation::CausalPath)?;
    let got = got_offset(store.platform, slot);
    if moved && plant.has(PatchPlant::SkipGotUpdate) {
        image[range(got, 8)].copy_from_slice(&old_image[range(got, 8)]);
    }
    if plant.has(PatchPlant::CorruptNeighborByte) {
        image[usize::try_from(neighbor.at)?] ^= 1;
    }
    if store.platform == Platform::MacosArm64 && plant.has(PatchPlant::SkipDirtyPageRehash) {
        let hash = batch.spans().last().ok_or(Violation::CausalPath)?;
        let hash_range = range(hash.file_offset, u64::from(hash.data_len));
        image[hash_range.clone()].copy_from_slice(&old_image[hash_range]);
    }
    store.publish()?;
    let image = &store.files.executable.as_ref().ok_or(Violation::CausalPath)?.image;
    for untouched in old_slots.slots().iter().filter(|s| s.symbol != symbol) {
        let active = range(untouched.at, untouched.slot_cap);
        let home = range(untouched.home_at, untouched.home_cap);
        if batch.updated_slots.slot_of(untouched.symbol) != Some(untouched)
            || image[active.clone()] != old_image[active] || image[home.clone()] != old_image[home]
        {
            return Err(Violation::Neighbor);
        }
    }
    if moved {
        let word = u64::from_le_bytes(image[range(got, 8)].try_into()?);
        let previous_word = u64::from_le_bytes(old_image[range(got, 8)].try_into()?);
        let expected_word = if store.platform.is_linux() { slot.at } else { previous_word & !0x000F_FFFF_FFFF | slot.at };
        if word != expected_word || trampoline_target(store.platform, image, slot) != Some(slot.got_at) {
            return Err(Violation::GotTarget);
        }
    }
    if &image[range(slot.at, slot.code_len)] != record.code() || store.files.clean_slots()?.is_none() {
        return Err(Violation::WrongBody);
    }
    store.records[edited] = new_record.to_vec();
    store.check_reference()?;
    store.prior_sidecar = old_files.sidecar;
    Ok(())
}

fn exercise(tape: &Tape, plant: impl Planted<PatchPlant>) -> Result<(), Violation> {
    let min_slot_cap = 16u64 << tape.tiny_cap(0u32, 2, "slot capacity exponent");
    let pool = 64u64 << tape.tiny_cap(0u32, 2, "overflow capacity exponent");
    let swarm = StorageFaultSwarm::draw(tape);
    let first_growth = min_slot_cap * 4;
    let [main, a, b] = ["main", "edit-a", "edit-b"].map(Symbol::of_name);
    for platform in PLATFORMS {
        let config = IncrementalLayoutConfig { min_slot_cap, overflow_pool_bytes: pool, ..IncrementalLayoutConfig::PADDED };
        let fault = swarm.draw_fault(tape, StorageFaultState {
            artifacts: 2, unsynced_tail_bytes: 64, prior_generations: 0, pending_syncs: 2, gc_phases: 2,
        });
        let cold_keep_bytes = executable_tear_size(fault).unwrap_or(TORN_WRITE_BYTES);
        let mut tiny = link(platform, [main, a, b], config, cold_keep_bytes)?;
        // Include a crash after writing the first four bytes of the ELF patch in every case.
        let torn = StorageFault::TornTail {
            artifact_slot: 0, keep_bytes: TORN_WRITE_BYTES, granularity: TearGranularity::AnyByte,
        };
        edit(&mut tiny, a, record(platform, 29, 0)?.as_slice(), None, tape, Some(torn), &plant)?;
        for (value, fault) in [
            StorageFault::MissingArtifact { artifact_slot: 0 },
            StorageFault::TornTail { artifact_slot: 1, keep_bytes: TORN_WRITE_BYTES, granularity: TearGranularity::AnyByte },
            StorageFault::StaleManifestRoot { lag_generations: 1 },
            StorageFault::ReorderedSync { promote_slot: 1, defer_slot: 0 },
            StorageFault::CrashMidGc { phase: 1 },
        ].into_iter().enumerate() {
            edit(&mut tiny, a, record(platform, 40 + u8::try_from(value)?, 0)?.as_slice(), None, tape, Some(fault), &plant)?;
        }
        edit(&mut tiny, a, record(platform, 31, 0)?.as_slice(), None, tape, fault, &plant)?;
        if first_growth <= pool {
            edit(&mut tiny, a, record(platform, 32, usize::try_from(min_slot_cap)? + 4)?.as_slice(), None, tape, None, &plant)?;
        }
        let files = &tiny.files;
        let slots = files.clean_slots()?.ok_or(Violation::CausalPath)?;
        let too_large = record(platform, 32, usize::try_from(pool)? + 4)?;
        let changes = [(a, read(too_large.as_slice())?)];
        let image = &files.executable.as_ref().ok_or(Violation::CausalPath)?.image;
        if !matches!(
            plan_records_par_incremental_patch(image, &slots, &changes, alloc(), &SequentialExportRunner)?,
            IncrementalPatchResult::RequiresFullLink(DeltaRefusal::SlotOverflow { symbol, .. }) if symbol == a
        ) {
            return Err(Violation::CausalPath);
        }

        // A second growth needs four times the first allocation. Reserve exactly both
        // allocations so a second function can grow only by taking the retired first slot.
        let mut reuse = link(platform, [main, a, b], IncrementalLayoutConfig {
            overflow_pool_bytes: 5 * first_growth, ..config
        }, cold_keep_bytes)?;
        let start = reuse.files.clean_slots()?.ok_or(Violation::CausalPath)?.overflow_range().start;
        edit(&mut reuse, a, record(platform, 33, usize::try_from(min_slot_cap)? + 4)?.as_slice(), Some(start), tape, None, &plant)?;
        edit(&mut reuse, a, record(platform, 34, usize::try_from(first_growth)? + 4)?.as_slice(), Some(start + first_growth), tape, None, &plant)?;
        edit(&mut reuse, b, record(platform, 35, usize::try_from(min_slot_cap)? + 4)?.as_slice(), Some(start), tape, None, &plant)?;
        let slots = reuse.files.clean_slots()?.ok_or(Violation::CausalPath)?;
        let image = &reuse.files.executable.as_ref().ok_or(Violation::CausalPath)?.image;
        let grow_again = record(platform, 36, usize::try_from(first_growth)? + 4)?;
        let changed = [(b, read(grow_again.as_slice())?)];
        if slots.overflow_remaining() != 0 || !matches!(
            plan_records_par_incremental_patch(image, &slots, &changed, alloc(), &SequentialExportRunner)?,
            IncrementalPatchResult::RequiresFullLink(DeltaRefusal::SlotOverflow { symbol, .. }) if symbol == b
        ) {
            return Err(Violation::CausalPath);
        }
        let fault = swarm.draw_fault(tape, StorageFaultState {
            artifacts: 2, unsynced_tail_bytes: 64, prior_generations: 1, pending_syncs: 2, gc_phases: 2,
        });
        edit(&mut reuse, b, record(platform, 37, usize::try_from(min_slot_cap)? + 4)?.as_slice(), Some(start), tape, fault, &plant)?;
    }
    Ok(())
}

/// The invariant: incremental patch reuse preserves exact output and survives storage faults.
#[test]
fn incremental_patches_survive_storage_faults() {
    check(CONFIG, |tape| exercise(tape, NoPlant).map_err(Broken::Oracle));
}

#[test]
fn the_oracle_catches_missing_seal_got_update_neighbor_and_rehash() {
    controls(CONFIG, |tape, plant: PatchPlant| exercise(tape, plant).map_err(Broken::Oracle));
}
