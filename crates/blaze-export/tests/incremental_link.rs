//! Exercises the public path exporter with sealed AOT records and published files.

#![cfg(unix)]

use std::fs;
use std::io;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
use std::process::Command;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
use std::time::{Duration, Instant};

use blaze_code::record::{Space, Symbol, Target};
use blaze_export::incremental::{IncrementalSlot, read_slots};
use blaze_export::{
    Entry, IncrementalLinkReason, IncrementalLinkStats, Panic, Platform, RecordFunction, RecordsProgramIn, Tier,
    export_to_path_incremental,
};
use blaze_own::{AVec, Alloc};
use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, encode, read, seal, seal_x86_64};

const ARM_NOP: u32 = 0xD503_201F;
const ARM_TRAP: [u8; 4] = 0xD420_0000u32.to_le_bytes();
const ARM_RET: u32 = 0xD65F_03C0;
const ARM_BRANCH: u32 = 0x1400_0000;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "blaze-incremental-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => panic!("{}: {error}", path.display()),
            }
        }
    }

    fn output(&self) -> PathBuf {
        self.0.join("program")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// A tail call keeps the fixture independent of unwind metadata. Set a return value before
/// the call when requested, allowing the callee to leave an observable result in the register.
fn call(platform: Platform, target: Symbol, value: Option<u8>, nops: usize) -> AVec<'static, u8> {
    let mut record = Emitted::new_in(alloc());
    let (at, kind, addend) = if platform.is_x86_64() {
        for _ in 0..nops {
            record.code.push(0x90);
        }
        if let Some(value) = value {
            record.code.push(0xB8); // mov eax, imm32
            record.code.extend_from_slice(&u32::from(value).to_le_bytes());
        }
        record.code.push(0xE9); // jmp rel32
        let at = record.code.len() as u32;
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
        let at = record.code.len() as u32;
        record.code.extend_from_slice(&ARM_BRANCH.to_le_bytes());
        (at, RelocKind::Branch26, 0)
    };
    let target = record.target(Target { space: Space::Func, symbol: target });
    record.relocs.push(Reloc { at, in_relro: false, kind, target, addend });
    encode_record(platform, record)
}

fn leaf(platform: Platform) -> AVec<'static, u8> {
    let mut record = Emitted::new_in(alloc());
    if platform.is_x86_64() {
        record.code.extend_from_slice(&[0x83, 0xC0, 0x01, 0xC3]); // add eax, 1; ret
    } else {
        record.code.extend_from_slice(&0x1100_0400u32.to_le_bytes()); // add w0, w0, #1
        record.code.extend_from_slice(&ARM_RET.to_le_bytes());
    }
    encode_record(platform, record)
}

fn encode_record(platform: Platform, mut record: Emitted<'static>) -> AVec<'static, u8> {
    declare(&mut record, &BasicDeclares).unwrap();
    let sealed = if platform.is_x86_64() { seal_x86_64(record) } else { seal(record) }.unwrap();
    let mut bytes = AVec::new_in(alloc());
    encode(&sealed, &mut bytes);
    bytes
}

fn link(
    output: &Path,
    platform: Platform,
    symbols: &[Symbol],
    records: &[AVec<'_, u8>],
) -> IncrementalLinkStats {
    assert_eq!(symbols.len(), records.len());
    let functions: Vec<_> = symbols
        .iter()
        .zip(records)
        .map(|(&symbol, bytes)| RecordFunction {
            symbol,
            record: read(bytes).unwrap(),
            tier: Tier::Optimized,
        })
        .collect();
    let program = RecordsProgramIn {
        name: "incremental-test",
        functions: &functions,
        data: &[],
        entry: Entry::CMain { main: symbols[0] },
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
    export_to_path_incremental(&program, &[], platform, output, alloc(), &std::time::Instant::now, std::process::id()).unwrap()
}

fn slot_of(slots: &[IncrementalSlot], symbol: Symbol) -> &IncrementalSlot {
    slots.iter().find(|slot| slot.symbol == symbol).unwrap()
}

fn slot_bytes<'a>(image: &'a [u8], slot: &IncrementalSlot) -> &'a [u8] {
    let start = usize::try_from(slot.file_offset).unwrap();
    let capacity = usize::try_from(slot.capacity).unwrap();
    &image[start..start + capacity]
}

fn assert_traps(platform: Platform, image: &[u8], slot: &IncrementalSlot) {
    let padding = &slot_bytes(image, slot)[slot.len as usize..];
    assert!(!padding.is_empty());
    if platform.is_x86_64() {
        assert!(padding.iter().all(|&byte| byte == 0xCC));
    } else {
        assert_eq!(padding.len() % ARM_TRAP.len(), 0);
        assert!(padding.chunks_exact(4).all(|word| word == ARM_TRAP));
    }
}

fn assert_branch(
    platform: Platform,
    image: &[u8],
    caller: &IncrementalSlot,
    callee: &IncrementalSlot,
) {
    // Both encodings place the relocation word at the end of the function.
    let at = caller.len - 4;
    let bytes = slot_bytes(image, caller);
    let word = u32::from_le_bytes(bytes[at as usize..caller.len as usize].try_into().unwrap());
    let pc = (caller.vaddr + at) as i64;
    let target = if platform.is_x86_64() {
        assert_eq!(bytes[at as usize - 1], 0xE9);
        pc + 4 + i64::from(word as i32)
    } else {
        assert_eq!(word >> 26, ARM_BRANCH >> 26);
        let signed_imm26 = ((word << 6) as i32) >> 6;
        pc + 4 * i64::from(signed_imm26)
    };
    assert_eq!(target as u64, callee.vaddr);
}

fn assert_elf_header(platform: Platform, image: &[u8], slot: &IncrementalSlot) {
    let read_u16 = |at| u16::from_le_bytes(image[at..at + 2].try_into().unwrap());
    let read_u32 = |at| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let read_u64 = |at| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    assert_eq!(&image[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(read_u16(16), 3); // ET_DYN (PIE)
    assert_eq!(read_u16(18), if platform.is_x86_64() { 62 } else { 183 });
    let entry = read_u64(24);
    let phoff = read_u64(32) as usize;
    let phentsize = usize::from(read_u16(54));
    let phnum = usize::from(read_u16(56));
    assert_eq!(phentsize, 56);
    assert!(phoff + phentsize * phnum <= image.len());
    assert!((0..phnum).any(|index| {
        let at = phoff + phentsize * index;
        let offset = read_u64(at + 8);
        let vaddr = read_u64(at + 16);
        let file_size = read_u64(at + 32);
        read_u32(at) == 1 // PT_LOAD
            && read_u32(at + 4) & 1 == 1 // PF_X
            && (vaddr..vaddr + file_size).contains(&entry)
            && slot.file_offset >= offset
            && slot.file_offset + slot.capacity <= offset + file_size
            && slot.file_offset - offset == slot.vaddr - vaddr
    }));
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn assert_exit(path: &Path, expected: i32) {
    let verification = Command::new("timeout")
        .args(["10", "codesign", "--verify", "--strict"])
        .arg(path).output().unwrap();
    assert!(verification.status.success(), "codesign: {}", String::from_utf8_lossy(&verification.stderr));
    let mut child = Command::new(path).spawn().unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(expected), "{}: {status}", path.display());
            return;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("{} did not exit within 10 seconds", path.display());
        }
        std::thread::sleep(Duration::from_millis(1));
    }
}

fn verify_image(platform: Platform, output: &Path, image: &[u8], slot: &IncrementalSlot, exit: i32) {
    if platform.is_linux() {
        assert_elf_header(platform, image, slot);
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    if platform == Platform::MacosArm64 {
        blaze_export::check::macho(image).unwrap();
        assert_exit(output, exit);
    }
    #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
    let _ = (output, exit);
}

fn patch_and_overflow(platform: Platform) {
    let scratch = Scratch::new();
    let output = scratch.output();
    let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
    let mut records = [
        call(platform, symbols[1], None, 0),
        call(platform, symbols[2], Some(20), 0),
        leaf(platform),
    ];

    let initial = link(&output, platform, &symbols, &records);
    assert_eq!((initial.relayed_out, initial.patched_in_place), (1, 0));
    assert!(output.with_extension("blaze-ilink").is_file());
    let initial_slots = read_slots(&output, alloc()).unwrap();
    let v1 = fs::read(&output).unwrap();
    let original_inode = fs::metadata(&output).unwrap().ino();
    for symbol in symbols {
        let slot = slot_of(&initial_slots, symbol);
        assert_eq!(slot.capacity, slot.len.saturating_mul(2).max(64).next_power_of_two());
        assert_traps(platform, &v1, slot);
    }
    let before = slot_of(&initial_slots, symbols[1]);
    assert_branch(platform, &v1, before, slot_of(&initial_slots, symbols[2]));
    verify_image(platform, &output, &v1, before, 21);

    // Move the branch by one instruction and change the immediate before it. This requires
    // planting a different displacement against the old addresses, not copying a known word.
    records[1] = call(platform, symbols[2], Some(41), 1);
    let patched = link(&output, platform, &symbols, &records);
    assert_eq!((patched.relayed_out, patched.patched_in_place), (0, 1));
    assert_eq!(patched.untouched_fns, patched.total_fns - 1);
    let patched_slots = read_slots(&output, alloc()).unwrap();
    let v2 = fs::read(&output).unwrap();
    assert_eq!(v2.len(), v1.len());
    assert_eq!(patched_slots.len(), initial_slots.len());
    for old in &initial_slots {
        let new = slot_of(&patched_slots, old.symbol);
        assert_eq!((old.file_offset, old.vaddr, old.capacity), (new.file_offset, new.vaddr, new.capacity));
        if old.symbol != symbols[1] {
            assert_eq!(slot_bytes(&v1, old), slot_bytes(&v2, new));
        }
    }
    let after = slot_of(&patched_slots, symbols[1]);
    if platform == Platform::MacosArm64 {
        let pages = (after.file_offset + after.capacity - 1) / 4096 - after.file_offset / 4096 + 1;
        assert_eq!(patched.rehashed_pages as u64, pages, "only the changed slot's signing pages are hashed");
        assert_ne!(original_inode, fs::metadata(&output).unwrap().ino(), "macOS must publish a fresh inode");
        let text_at = patched_slots.iter().map(|slot| slot.file_offset).min().unwrap() as usize;
        assert_eq!(&v1[..text_at], &v2[..text_at], "load commands, including LC_UUID, stay unchanged");
    }
    assert!(after.len > before.len);
    assert_ne!(after.code_hash, before.code_hash);
    assert_ne!(after.relocs_hash, before.relocs_hash);
    if platform.is_x86_64() {
        assert_eq!(&slot_bytes(&v2, after)[..6], &[0x90, 0xB8, 41, 0, 0, 0]);
    } else {
        assert_eq!(&slot_bytes(&v2, after)[..4], &ARM_NOP.to_le_bytes());
        assert_eq!(&slot_bytes(&v2, after)[4..8], &0x5280_0520u32.to_le_bytes());
    }
    assert_branch(platform, &v2, after, slot_of(&patched_slots, symbols[2]));
    assert_traps(platform, &v2, after);
    verify_image(platform, &output, &v2, after, 42);

    records[1] = call(platform, symbols[2], Some(62), 2 * before.capacity as usize);
    let overflow = link(&output, platform, &symbols, &records);
    assert_eq!((overflow.relayed_out, overflow.patched_in_place), (1, 0));
    let grown_slots = read_slots(&output, alloc()).unwrap();
    let grown = slot_of(&grown_slots, symbols[1]);
    assert_eq!(
        overflow.reason,
        IncrementalLinkReason::SlotOverflow {
            symbol: symbols[1],
            need: grown.len,
            capacity: before.capacity,
        },
    );
    assert!(grown.len > 2 * before.capacity);
    assert_eq!(grown.capacity, grown.len.saturating_mul(2).max(64).next_power_of_two());
    let v3 = fs::read(&output).unwrap();
    assert_branch(platform, &v3, grown, slot_of(&grown_slots, symbols[2]));
    assert_traps(platform, &v3, grown);
    verify_image(platform, &output, &v3, grown, 63);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn incremental_macho_arm64_e2e_patch_and_overflow() {
    patch_and_overflow(Platform::MacosArm64);
}

#[test]
fn incremental_elf_aarch64_and_x86_64_patch_and_overflow() {
    for platform in [Platform::LinuxArm64, Platform::LinuxX86_64] {
        patch_and_overflow(platform);
    }
}

fn reject_stale_files(platform: Platform) {
    let scratch = Scratch::new();
    let output = scratch.output();
    let sidecar = output.with_extension("blaze-ilink");
    let symbols = ["main", "helper", "leaf"].map(Symbol::of_name);
    let mut records = [
        call(platform, symbols[1], None, 0),
        call(platform, symbols[2], Some(20), 0),
        leaf(platform),
    ];
    link(&output, platform, &symbols, &records);
    let stale = fs::read(&sidecar).unwrap();
    records[1] = call(platform, symbols[2], Some(41), 1);
    assert_eq!(link(&output, platform, &symbols, &records).reason, IncrementalLinkReason::Patched);
    let unchanged = link(&output, platform, &symbols, &records);
    assert_eq!(unchanged.reason, IncrementalLinkReason::Unchanged);
    assert_eq!(unchanged.rehashed_pages, 0);

    // An older but checksummed slot table must not authenticate the newer executable.
    fs::write(&sidecar, stale).unwrap();
    assert_eq!(link(&output, platform, &symbols, &records).reason, IncrementalLinkReason::InvalidBaseline);

    // Sidecar corruption is rejected before trusting lengths, offsets, or the file stamp.
    let mut corrupt = fs::read(&sidecar).unwrap();
    corrupt[20] ^= 1;
    fs::write(&sidecar, corrupt).unwrap();
    assert!(read_slots(&output, alloc()).is_err());
    assert_eq!(link(&output, platform, &symbols, &records).reason, IncrementalLinkReason::InvalidBaseline);

    // Even identical bytes at the same path/length/mtime belong to a different inode.
    let metadata = fs::metadata(&output).unwrap();
    let replacement = scratch.0.join("replacement");
    fs::copy(&output, &replacement).unwrap();
    fs::File::open(&replacement).unwrap().set_modified(metadata.modified().unwrap()).unwrap();
    assert_ne!(metadata.ino(), fs::metadata(&replacement).unwrap().ino());
    fs::rename(replacement, &output).unwrap();
    assert_eq!(link(&output, platform, &symbols, &records).reason, IncrementalLinkReason::InvalidBaseline);

    // Same-size edits with restored mtime still change ctime, including nanoseconds.
    let metadata = fs::metadata(&output).unwrap();
    let slot = *slot_of(&read_slots(&output, alloc()).unwrap(), symbols[1]);
    let file = fs::OpenOptions::new().write(true).open(&output).unwrap();
    file.write_all_at(&[0], slot.file_offset).unwrap();
    file.set_modified(metadata.modified().unwrap()).unwrap();
    file.sync_all().unwrap();
    let edited = fs::metadata(&output).unwrap();
    assert_eq!(metadata.len(), edited.len());
    assert_eq!(metadata.modified().unwrap(), edited.modified().unwrap());
    assert_ne!((metadata.ctime(), metadata.ctime_nsec()), (edited.ctime(), edited.ctime_nsec()));
    assert_eq!(link(&output, platform, &symbols, &records).reason, IncrementalLinkReason::InvalidBaseline);

    let slots = read_slots(&output, alloc()).unwrap();
    let image = fs::read(&output).unwrap();
    verify_image(platform, &output, &image, slot_of(&slots, symbols[1]), 42);
}

#[test]
fn incremental_rejects_stale_edited_replaced_and_corrupt_files() {
    for platform in [Platform::LinuxArm64, Platform::LinuxX86_64] {
        reject_stale_files(platform);
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    reject_stale_files(Platform::MacosArm64);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn incremental_link_causal_benchmark() {
    const FUNCTIONS: usize = 256;
    const SAMPLES: usize = 5;
    let platform = Platform::MacosArm64;
    let symbols: Vec<_> = (0..FUNCTIONS)
        .map(|index| Symbol::of_name(&format!("bench_function_{index}")))
        .collect();
    let mut records: Vec<_> = symbols[1..]
        .iter()
        .enumerate()
        .map(|(index, &target)| call(platform, target, (index == 0).then_some(20), index % 12))
        .collect();
    records.push(leaf(platform));

    let changed = FUNCTIONS / 2;
    let mut alternate = call(platform, symbols[changed + 1], Some(41), changed % 12);
    let full_link = |output: &Path, records: &[AVec<'_, u8>]| {
        let full = link(output, platform, &symbols, records);
        assert_eq!((full.relayed_out, full.patched_in_place), (1, 0));
        assert_exit(output, 21);
        full.elapsed_ns
    };
    let patch = |output: &Path, records: &[AVec<'_, u8>], expected| {
        let patch = link(output, platform, &symbols, records);
        assert_eq!((patch.relayed_out, patch.patched_in_place), (0, 1));
        assert_eq!(patch.untouched_fns, patch.total_fns - 1);
        let slots = read_slots(output, alloc()).unwrap();
        let slot = slot_of(&slots, symbols[changed]);
        let pages = (slot.file_offset + slot.capacity - 1) / 4096 - slot.file_offset / 4096 + 1;
        assert_eq!(patch.rehashed_pages as u64, pages);
        blaze_export::check::macho(&fs::read(output).unwrap()).unwrap();
        assert_exit(output, expected);
        patch.elapsed_ns
    };

    let warmup = Scratch::new();
    let warmup_output = warmup.output();
    let warmup_full_ns = full_link(&warmup_output, &records);
    std::mem::swap(&mut records[changed], &mut alternate);
    let warmup_patch_ns = patch(&warmup_output, &records, 42);
    std::mem::swap(&mut records[changed], &mut alternate);

    let scratch = Scratch::new();
    let output = scratch.output();
    let full_ns = full_link(&output, &records);
    let mut patch_ns = [0; SAMPLES];
    for (sample, ns) in patch_ns.iter_mut().enumerate() {
        std::mem::swap(&mut records[changed], &mut alternate);
        *ns = patch(&output, &records, if sample % 2 == 0 { 42 } else { 21 });
    }
    let mut sorted = patch_ns;
    sorted.sort_unstable();
    let median_ns = sorted[SAMPLES / 2];
    assert!(median_ns > 0 && full_ns > 0);
    if let Some(bench_out) = std::env::var_os("BLAZE_ILINK_BENCH_OUT") {
        fs::write(bench_out, format!(
            "Mach-O ARM64 incremental linking ({FUNCTIONS} functions)\n\
             Warmup full padded link: {warmup_full_ns} ns\n\
             Warmup one-function mmap patch: {warmup_patch_ns} ns\n\
             Fresh full padded link: {full_ns} ns\n\
             One-function mmap patch median ({SAMPLES} samples): {median_ns} ns\n\
             Patch samples in run order (ns): {patch_ns:?}\n\
             Both binary versions passed codesign verification and ran successfully.\n"
        )).unwrap();
    }
}
