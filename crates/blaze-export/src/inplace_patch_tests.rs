//! Exercise real sealed records, exported images and the persisted slot table.

use blaze_code::record::{Space, Symbol, Target};
use blaze_code::a64::branch_target;
use blaze_own::{Alloc, cap::Vec as CapVec};
use crate::tests::{TestBytes, guard_bytes};
use blaze_tier::record::{BasicDeclares, Emitted, RecordBytes, Reloc, RelocKind, declare, encoded, read, seal, seal_x86_64};

use crate::{
    ElfLinkMode, Entry, IncrementalLayoutConfig, Panic, PatchCommitState, PatchEdit, PatchSpan, Platform, RecordFunction,
    RecordsProgramIn, RelinkRequired, SequentialExportRunner, SlotDirectory, SlotPadding,
    SlotRecord, SlotTable, Tier, VecImageSink, check, export_records_par_into_sink_with_slots,
    export_records_par_with_padding, export_records_with_padding, export_records_with_slots,
    plan_inplace_patch, plan_inplace_patch_par, sign, tests::ThreadExportRunner,
};

const MAC: Platform = Platform::MacosArm64;
const SMALL: SlotPadding = SlotPadding::Pow2 { min_bytes: 64 };
const DYNAMIC: ElfLinkMode = ElfLinkMode::DynamicGlibc;
const ARM_TRAP: [u8; 4] = 0xd420_0000u32.to_le_bytes();

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn snapshot(bytes: &[u8]) -> TestBytes {
    guard_bytes(with alloc = alloc() { CapVec::from_slice(bytes) })
}

fn symbols() -> [Symbol; 3] {
    ["main", "middle", "leaf"].map(Symbol::of_name)
}

fn finish(platform: Platform, mut body: Emitted<'static>) -> RecordBytes<'static> {
    declare(&mut body, &BasicDeclares).unwrap();
    let sealed = if platform.is_x86_64() { seal_x86_64(body) } else { seal(body) }.unwrap();
    encoded(&sealed, alloc())
}

// The final four bytes of each tail call are the relocated field on either ISA.
fn function(platform: Platform, nops: usize, callee: Option<Symbol>) -> RecordBytes<'static> {
    let mut body = Emitted::new_in(alloc());
    let x86 = platform.is_x86_64();
    with alloc = alloc() {
        for _ in 0..nops {
            if x86 {
                body.code.push(0x90);
            } else {
                body.code.extend_from_slice(&0xd503_201fu32.to_le_bytes());
            }
        }
        if let Some(symbol) = callee {
            let target = body.target(Target { space: Space::Func, symbol });
            if x86 {
                body.code.push(0xe9);
            }
            let at = u32::try_from(body.code.len()).unwrap();
            let (kind, word, addend) = if x86 {
                (RelocKind::Pc32, 0u32, -4)
            } else {
                (RelocKind::Branch26, 0x1400_0000u32, 0)
            };
            body.code.extend_from_slice(&word.to_le_bytes());
            body.relocs.push(Reloc { at, kind, target, in_relro: false, addend });
        } else if x86 {
            body.code.push(0xc3);
        } else {
            body.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        }
    }
    finish(platform, body)
}

fn edit(symbol: Symbol, bytes: &[u8]) -> PatchEdit<'_> {
    PatchEdit::from_record(symbol, read(bytes).unwrap())
}

fn program<T>(platform: Platform, run: impl FnOnce(&RecordsProgramIn<'_>) -> T) -> T {
    let [main, middle, leaf] = symbols();
    let records = [
        function(platform, 1, Some(middle)),
        function(platform, 4, Some(leaf)),
        function(platform, 0, None),
    ];
    let functions = [0, 1, 2].map(|i| RecordFunction {
        symbol: [main, middle, leaf][i],
        record: read(records[i].as_slice()).unwrap(),
        tier: Tier::Optimized,
    });
    run(&RecordsProgramIn {
        name: "slot-test",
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
    })
}

fn traps(platform: Platform, image: &[u8], slot: SlotRecord) {
    let start = usize::try_from(slot.file_offset).expect("image offset");
    let used = usize::try_from(slot.code_len).expect("code length");
    let capacity = usize::try_from(slot.slot_capacity).expect("slot capacity");
    let tail = &image[start + used..start + capacity];
    assert!(!tail.is_empty());
    if platform.is_x86_64() {
        assert!(tail.iter().all(|&byte| byte == 0xcc));
    } else {
        assert_eq!(tail.len() % 4, 0);
        assert!(tail.chunks_exact(4).all(|word| word == ARM_TRAP));
    }
}

fn tail_target(platform: Platform, image: &[u8], slot: SlotRecord) -> u64 {
    let end = slot.file_offset + u64::from(slot.code_len);
    let field = usize::try_from(end).expect("slot end") - 4;
    let pc = slot.vaddr + u64::from(slot.code_len) - 4;
    let bytes = image[field..field + 4].try_into().unwrap();
    if platform.is_x86_64() {
        assert_eq!(image[field - 1], 0xe9);
        (pc + 4).checked_add_signed(i64::from(i32::from_le_bytes(bytes))).unwrap()
    } else {
        branch_target(u32::from_le_bytes(bytes), pc).unwrap()
    }
}

fn link(platform: Platform, mode: ElfLinkMode, padding: SlotPadding) -> (TestBytes, SlotTable<'static>) {
    let mut image = guard_bytes(CapVec::new());
    let (summary, table) = program(platform, |input| {
        with alloc = alloc() { export_records_with_padding(input, platform, mode, padding, &mut image) }.unwrap()
    });
    assert_eq!(summary.len, crate::par::usize_to_u64(image.len()));
    assert_eq!(table.overflow_remaining(), 0);
    assert_eq!(table.fn_got_at(), 0);
    let dir = SlotDirectory::new(&table).unwrap();
    for symbol in symbols() {
        let slot = dir.lookup(symbol).unwrap();
        assert_eq!(dir.lookup_hash(symbol.0), Some(slot));
        assert_eq!(slot.symbol_hash, symbol.0);
        assert_eq!(slot.vaddr, table.image_base_vaddr() + slot.file_offset);
        assert_eq!(slot.file_offset % 16, 0);
        assert_eq!(Some(u64::from(slot.slot_capacity)), padding.capacity(u64::from(slot.code_len)));
        traps(platform, &image, slot);
    }
    (image, table)
}

#[test]
fn capacity_checks_rounding_minima_and_overflow() {
    assert_eq!(SlotPadding::None.capacity(17), Some(17));
    let pow = SlotPadding::Pow2 { min_bytes: 0 };
    assert_eq!(pow.capacity(0), Some(16));
    assert_eq!(pow.capacity(8), Some(16));
    assert_eq!(pow.capacity(9), Some(32));
    assert_eq!(SlotPadding::Pow2 { min_bytes: 65 }.capacity(2), Some(128));
    assert_eq!(pow.capacity(u64::MAX), None);
    let extra = SlotPadding::HeadroomPercent { percent: 1, min_bytes: 17 };
    assert_eq!(extra.capacity(0), Some(32));
    assert_eq!(extra.capacity(32), Some(48));
    assert_eq!(extra.capacity(111), Some(128));
    assert_eq!(extra.capacity(u64::MAX), None);
}

#[test]
fn no_headroom_and_empty_edits_have_no_hidden_reservations_or_writes() {
    let mut image = guard_bytes(CapVec::new());
    let (_, mut table) = program(MAC, |input| {
        with alloc = alloc() { export_records_with_padding(input, MAC, DYNAMIC, SlotPadding::None, &mut image) }.unwrap()
    });
    let dir = SlotDirectory::new(&table).unwrap();
    assert!(dir.iter().all(|slot| slot.slot_capacity == slot.code_len));
    let generation = table.generation();
    let ops = plan_inplace_patch(&image, &dir, &[], alloc()).unwrap();
    assert_eq!((ops.write_count(), ops.total_bytes(), ops.rehashed_pages()), (0, 0, 0));
    assert_eq!(ops.next_generation(), generation);
    ops.apply_to_slice(&mut image).unwrap();
    ops.apply_slot_updates(&mut table).unwrap();
    assert_eq!(table.generation(), generation);
    check::macho(&image).unwrap();
}

fn assert_spans(dir: &SlotDirectory<'_>) {
    let mut first = 0;
    for slot in dir.iter() {
        assert_eq!(slot.reloc_span.first, first);
        first += slot.reloc_span.count;
        assert_eq!(dir.lookup(Symbol(slot.symbol_hash)), Some(slot));
    }
}

#[test]
fn strong_alignment_and_weak_import_contract_survive_export() {
    let [_, _, leaf] = symbols();
    let make = |weak: bool| {
        let mut body = Emitted::new_in(alloc());
        body.code_align = 6;
        let target = if weak { body.weak_outside("optional_fn") } else { body.outside("optional_fn") };
        with alloc = alloc() {
            body.code.extend_from_slice(&0x1400_0000u32.to_le_bytes());
            body.relocs.push(Reloc { at: 0, kind: RelocKind::Branch26, in_relro: false, target, addend: 0 });
        }
        finish(MAC, body)
    };
    let weak = make(true);
    let strong = make(false);
    let mut image = guard_bytes(CapVec::new());
    let (_, table) = program(MAC, |input| {
        let mut functions = [input.functions[0], input.functions[1], input.functions[2]];
        functions[2].record = read(weak.as_slice()).unwrap();
        let custom = RecordsProgramIn { functions: &functions, ..*input };
        let padding = SlotPadding::HeadroomPercent { percent: 10, min_bytes: 17 };
        with alloc = alloc() { export_records_with_padding(&custom, MAC, DYNAMIC, padding, &mut image) }.unwrap()
    });
    let dir = SlotDirectory::new(&table).unwrap();
    let slot = dir.lookup(leaf).unwrap();
    assert_eq!(slot.file_offset % 64, 0);
    assert_eq!(slot.slot_capacity, 64);
    traps(MAC, &image, slot);
    assert!(matches!(
        plan_inplace_patch(&image, &dir, &[edit(leaf, strong.as_slice())], alloc()),
        Err(RelinkRequired::NewExternalSymbol { symbol }) if symbol == Symbol::of_name("optional_fn")
    ));
}

#[test]
fn directory_round_trips_and_matches_parallel_export() {
    let (image, table) = link(MAC, DYNAMIC, SMALL);
    let facts = check::macho(&image).unwrap();
    let dir = SlotDirectory::new(&table).unwrap();
    let signature = dir.code_signature(&image).unwrap().unwrap();
    assert_eq!(signature.code_slots, facts.pages);
    assert_eq!((signature.hash_size, signature.page_shift), (32, 12));
    assert_eq!(signature.signature_offset + signature.signature_len, crate::par::usize_to_u64(image.len()));
    assert_eq!(signature.code_limit, signature.signature_offset);
    assert_spans(&dir);
    let encoded = guard_bytes(with alloc = alloc() { table.encode().unwrap() });
    let restored = SlotTable::decode(&encoded, alloc()).unwrap();
    assert!(dir.iter().eq(SlotDirectory::new(&restored).unwrap().iter()));
    let mut other = guard_bytes(CapVec::new());
    let (_, _, parallel) = program(MAC, |input| {
        with alloc = alloc() { export_records_par_with_padding(
            input, MAC, DYNAMIC, SMALL, &mut other, &ThreadExportRunner::new_forced(4),
        ) }.unwrap()
    });
    assert_eq!(image.as_slice(), other.as_slice());
    assert!(dir.iter().eq(SlotDirectory::new(&parallel).unwrap().iter()));
}

#[test]
fn same_page_edits_share_one_hash_and_update_sparse_metadata() {
    let (mut image, mut table) = link(MAC, DYNAMIC, SMALL);
    let [main, middle, leaf] = symbols();
    let generation = table.generation();
    let dir = SlotDirectory::new(&table).unwrap();
    let sig = dir.code_signature(&image).unwrap().unwrap();
    let a = dir.lookup(main).unwrap();
    let b = dir.lookup(middle).unwrap();
    let page = a.file_offset / 4096;
    assert_eq!(page, b.file_offset / 4096);
    // Same size with a different branch destination, and a shrink removing a relocation.
    let equal = function(MAC, 1, Some(leaf));
    let short = function(MAC, 0, None);
    let edits = [edit(middle, short.as_slice()), edit(main, equal.as_slice())];
    let ops = plan_inplace_patch_par(&image, &dir, &edits, alloc(), &ThreadExportRunner::new_forced(2)).unwrap();
    let reversed = plan_inplace_patch(&image, &dir, &[edits[1], edits[0]], alloc()).unwrap();
    assert!(ops.iter().eq(reversed.iter()));
    assert_eq!(ops.rehashed_pages(), 1);
    assert_eq!(ops.write_count(), 3);
    assert_eq!(ops.total_bytes(), 64 * 2 + 32);
    assert_eq!(ops.patched_functions(), 2);
    assert_eq!(ops.next_generation(), generation + 1);
    assert_eq!(ops.slot_updates().len(), 2);
    let (at, hash) = ops.iter().last().unwrap();
    assert_eq!(at, sig.hash_table_offset + page * 32);
    assert_eq!(hash.len(), 32);
    let mut end = 0;
    for (offset, bytes) in ops.iter() {
        assert!(offset >= end);
        end = offset + u64::try_from(bytes.len()).unwrap();
    }
    // The first two writes fit but the final hash does not. Neither edit may leak through.
    let mut truncated = snapshot(&image[..usize::try_from(at).expect("image offset") + 31]);
    assert!(matches!(ops.apply_to_slice(&mut truncated), Err(RelinkRequired::InvalidPatchOp)));
    assert_eq!(truncated.as_slice(), &image[..truncated.len()]);
    ops.apply_to_slice(&mut image).unwrap();
    let start = usize::try_from(page).unwrap() * sign::PAGE;
    assert_eq!(hash, sign::page_digest(&image[start..start + sign::PAGE]));
    assert_eq!(tail_target(MAC, &image, a), dir.lookup(leaf).unwrap().vaddr);
    check::macho(&image).unwrap();
    // A stale last update must leave the first slot and generation untouched.
    let mut stale = SlotTable::decode(&guard_bytes(with alloc = alloc() { table.encode().unwrap() }), alloc()).unwrap();
    let last = Symbol(ops.slot_updates().last().unwrap().symbol_hash);
    let mut abi = stale.slot_of(last).unwrap().abi_hash;
    abi[0] ^= 1;
    assert!(stale.set_slot_abi_hash(last, abi));
    let before = guard_bytes(with alloc = alloc() { stale.encode().unwrap() });
    assert_eq!(ops.apply_slot_updates(&mut stale), Err(RelinkRequired::ImageMismatch));
    assert_eq!(guard_bytes(with alloc = alloc() { stale.encode().unwrap() }).as_slice(), before.as_slice());
    ops.apply_slot_updates(&mut table).unwrap();
    assert_eq!(table.generation(), generation + 1);
    assert!(ops.apply_slot_updates(&mut table).is_err());
    assert_eq!(table.generation(), generation + 1);
    let dir = SlotDirectory::new(&table).unwrap();
    assert_spans(&dir);
    let shrunk = dir.lookup(middle).unwrap();
    assert_eq!((shrunk.code_len, shrunk.reloc_span.count), (4, 0));
    let encoded = guard_bytes(with alloc = alloc() { table.encode().unwrap() });
    let restored = SlotTable::decode(&encoded, alloc()).unwrap();
    assert!(dir.iter().eq(SlotDirectory::new(&restored).unwrap().iter()));
    traps(MAC, &image, shrunk);
    let long = function(MAC, 10, Some(leaf));
    let second = plan_inplace_patch(&image, &dir, &[edit(middle, long.as_slice())], alloc()).unwrap();
    second.apply_to_slice(&mut image).unwrap();
    second.apply_slot_updates(&mut table).unwrap();
    assert_eq!(table.generation(), generation + 2);
    let dir = SlotDirectory::new(&table).unwrap();
    let grown = dir.lookup(middle).unwrap();
    assert_eq!((grown.code_len, grown.reloc_span.count), (44, 1));
    assert_spans(&dir);
    traps(MAC, &image, grown);
    check::macho(&image).unwrap();
}

#[test]
fn crossing_pages_hashes_each_intersected_page_exactly_once() {
    let padding = SlotPadding::HeadroomPercent { percent: 10, min_bytes: 8192 };
    let (mut image, table) = link(MAC, DYNAMIC, padding);
    let [_, middle, leaf] = symbols();
    let dir = SlotDirectory::new(&table).unwrap();
    let sig = dir.code_signature(&image).unwrap().unwrap();
    let slot = dir.lookup(middle).unwrap();
    let long = function(MAC, 1100, Some(leaf));
    let ops = plan_inplace_patch_par(
        &image, &dir, &[edit(middle, long.as_slice())], alloc(), &ThreadExportRunner::new_forced(3),
    ).unwrap();
    let first = usize::try_from(slot.file_offset).expect("image offset") / 4096;
    let limit = usize::try_from(slot.file_offset.checked_add(u64::from(slot.slot_capacity)).unwrap()).unwrap();
    let end = limit / 4096 + usize::from(limit % 4096 != 0);
    assert!(end - first >= 2);
    assert_eq!(ops.rehashed_pages(), end - first);
    assert_eq!(ops.write_count(), 1 + end - first);
    ops.apply_to_slice(&mut image).unwrap();
    for (page, (at, bytes)) in (first..end).zip(ops.iter().skip(1)) {
        assert_eq!(at, sig.hash_table_offset + crate::par::usize_to_u64(page) * 32);
        let limit = ((page + 1) * 4096).min(usize::try_from(sig.code_limit).expect("image offset"));
        assert_eq!(bytes, sign::page_digest(&image[page * 4096..limit]));
    }
    check::macho(&image).unwrap();
}

#[test]
fn final_page_overlay_stops_at_the_code_limit() {
    // Executable __text usually ends before the partial __LINKEDIT page. Drive
    // the same signing path with a write straddling the boundary into that page.
    let mut payload = [0x11; 4096 + 23];
    let replacement = [0x22; 16];
    let span = PatchSpan { file_offset: 4092, data_offset: 0, data_len: 16 };
    let mut hashes = [None; 2];
    sign::hash_pages_with_overlay_par(
        &payload, &[span], &replacement, &[0, 1], &mut hashes, &SequentialExportRunner,
    ).unwrap();
    payload[4092..4108].copy_from_slice(&replacement);
    assert_eq!(hashes[0], Some(sign::page_digest(&payload[..4096])));
    assert_eq!(hashes[1], Some(sign::page_digest(&payload[4096..])));
}

fn verify_elf(platform: Platform, mode: ElfLinkMode, image: &[u8]) {
    if mode == ElfLinkMode::StaticPie {
        check::elf_with_mode(image, mode).unwrap();
    } else if platform.is_x86_64() {
        check::elf_x86_64(image).unwrap();
    } else {
        check::elf(image).unwrap();
    }
}

#[test]
fn elf_relocates_at_original_pc_and_preserves_every_byte_outside_the_slot() {
    let [_, middle, leaf] = symbols();
    for platform in [Platform::LinuxArm64, Platform::LinuxX86_64] {
        for mode in [DYNAMIC, ElfLinkMode::StaticPie] {
            let (mut image, mut table) = link(platform, mode, SMALL);
            verify_elf(platform, mode, &image);
            let original = snapshot(&image);
            for nops in [0, 10] {
                let dir = SlotDirectory::new(&table).unwrap();
                assert!(dir.code_signature(&image).unwrap().is_none());
                let caller = dir.lookup(middle).unwrap();
                let callee = dir.lookup(leaf).unwrap();
                let code = function(platform, nops, Some(leaf));
                let replacement = edit(middle, code.as_slice());
                let ops = plan_inplace_patch(&image, &dir, &[replacement], alloc()).unwrap();
                assert_eq!((ops.write_count(), ops.rehashed_pages()), (1, 0));
                let (offset, bytes) = ops.iter().next().unwrap();
                assert_eq!(offset, caller.file_offset);
                assert_eq!(bytes.len(), usize::try_from(caller.slot_capacity).expect("slot capacity"));
                ops.apply_to_slice(&mut image).unwrap();
                let start = usize::try_from(offset).expect("image offset");
                let end = start + bytes.len();
                assert_eq!(&image[..start], &original[..start]);
                assert_eq!(&image[end..], &original[end..]);
                ops.apply_slot_updates(&mut table).unwrap();
                let updated = SlotDirectory::new(&table).unwrap().lookup(middle).unwrap();
                assert_eq!(usize::try_from(updated.code_len).expect("code length"), replacement.record.code().len());
                assert_eq!(tail_target(platform, &image, updated), callee.vaddr);
                traps(platform, &image, updated);
                verify_elf(platform, mode, &image);
            }
        }
    }
}

#[test]
fn incremental_patch_rejects_a_slot_crossing_the_text_end() {
    let platform = Platform::LinuxX86_64;
    let (image, mut table) = link(platform, DYNAMIC, SMALL);
    let [_, middle, leaf] = symbols();
    let body = function(platform, 2, Some(leaf));
    let edits = [edit(middle, body.as_slice())];
    let plan = |slots: &SlotTable<'_>| crate::plan_records_par_incremental_patch_checked(
        &image, slots, &edits, alloc(), &SequentialExportRunner,
    ).unwrap();
    assert!(matches!(plan(&table), crate::IncrementalPatchResult::Patched(_)));
    let slot = table.slot_of(middle).unwrap();
    table.text_len = slot.at + slot.code_len - table.text_at - 1;
    assert!(matches!(
        plan(&table),
        crate::IncrementalPatchResult::RequiresFullLink(crate::DeltaRefusal::ImageMismatch)
    ));
}

#[test]
fn fixed_planning_never_spends_the_overflow_pool() {
    let [_, middle, leaf] = symbols();
    let alloc = alloc();
    with alloc = alloc {
        let mut image = CapVec::new();
        let config = IncrementalLayoutConfig { overflow_pool_bytes: 65536, ..IncrementalLayoutConfig::PADDED };
        let (_, _, slots) = program(MAC, |input| {
            export_records_par_into_sink_with_slots(
                input, &[], MAC, config, &mut VecImageSink::new(&mut image, alloc),
                alloc, &SequentialExportRunner,
            ).unwrap().unwrap()
        });
        let table = slots.unwrap();
        let dir = SlotDirectory::new(&table).unwrap();
        let large = function(MAC, 256, Some(leaf));
        assert!(table.overflow_remaining() >= 4096);
        assert!(matches!(
            plan_inplace_patch(image.as_slice(), &dir, &[edit(middle, large.as_slice())], alloc),
            Err(RelinkRequired::SlotOverflow { symbol, .. }) if symbol == middle
        ));
        image.free();
    }
}

#[test]
fn invalid_edits_and_missing_imports_are_refused_by_name() {
    let (image, table) = link(MAC, DYNAMIC, SMALL);
    let dir = SlotDirectory::new(&table).unwrap();
    let [_, middle, leaf] = symbols();
    let valid = function(MAC, 0, Some(leaf));
    let change = edit(middle, valid.as_slice());
    let refuse = |edits: &[PatchEdit<'_>]| plan_inplace_patch(&image, &dir, edits, alloc()).unwrap_err();
    assert!(matches!(refuse(&[change, change]), RelinkRequired::DuplicateEdit { symbol } if symbol == middle));
    let unknown = Symbol::of_name("absent");
    assert!(matches!(refuse(&[edit(unknown, valid.as_slice())]), RelinkRequired::UnknownSymbol { symbol } if symbol == unknown));
    let mut wrong = change;
    wrong.abi_hash[0] ^= 1;
    assert!(matches!(refuse(&[wrong]), RelinkRequired::AbiMismatch { symbol } if symbol == middle));
    let x86 = function(Platform::LinuxX86_64, 3, None);
    assert!(matches!(refuse(&[edit(middle, x86.as_slice())]), RelinkRequired::ArchitectureMismatch));
    let empty = finish(MAC, Emitted::new_in(alloc()));
    assert_eq!(refuse(&[edit(middle, empty.as_slice())]), RelinkRequired::InvalidPatchOp);
    let mut unaligned = Emitted::new_in(alloc());
    with alloc = alloc() { unaligned.code.push(0); }
    let odd = finish(MAC, unaligned);
    assert!(matches!(refuse(&[edit(middle, odd.as_slice())]), RelinkRequired::UnalignedCode { symbol, len: 1 } if symbol == middle));
    for (kind, word) in [(RelocKind::Branch26, 0x1400_0000u32), (RelocKind::GotPage21, 0x9000_0010)] {
        let mut import = Emitted::new_in(alloc());
        let target = import.outside("new_external");
        with alloc = alloc() {
            import.code.extend_from_slice(&word.to_le_bytes());
            import.relocs.push(Reloc { at: 0, in_relro: false, kind, target, addend: 0 });
        }
        let bytes = finish(MAC, import);
        let reason = refuse(&[edit(middle, bytes.as_slice())]);
        let external = Symbol::of_name("new_external");
        if kind == RelocKind::Branch26 {
            assert!(matches!(reason, RelinkRequired::NewExternalSymbol { symbol } if symbol == external));
        } else {
            assert!(matches!(reason, RelinkRequired::GotEntryRequired { symbol } if symbol == external));
        }
    }
}

#[test]
fn x86_pc32_overflow_requires_a_longer_reach() -> Result<(), RelinkRequired> {
    let platform = Platform::LinuxX86_64;
    let (image, table) = link(platform, DYNAMIC, SMALL);
    let dir = SlotDirectory::new(&table)?;
    let [_, middle, _] = symbols();
    let mut body = Emitted::new_in(alloc());
    with alloc = alloc() {
        body.code.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
        body.relocs.push(Reloc {
            at: 1,
            kind: RelocKind::Pc32,
            target: blaze_code::record::OWN_CODE,
            in_relro: false,
            // The field starts at byte 1, so its displacement is exactly 2^31.
            addend: (1i64 << 31) + 1,
        });
    }
    let bytes = finish(platform, body);
    assert!(matches!(
        plan_inplace_patch(&image, &dir, &[edit(middle, bytes.as_slice())], alloc()),
        Err(RelinkRequired::RelocationOutOfRange { error: crate::ExportError::Displacement { .. } })
    ));
    Ok(())
}

#[test]
fn edits_cannot_change_unwind_relro_data_tls_or_interior_references() {
    let (image, table) = link(MAC, DYNAMIC, SMALL);
    let dir = SlotDirectory::new(&table).unwrap();
    let [_, middle, leaf] = symbols();
    let refuse = |body| {
        let record = finish(MAC, body);
        plan_inplace_patch(&image, &dir, &[edit(middle, record.as_slice())], alloc()).unwrap_err()
    };
    let mut frame = Emitted::new_in(alloc());
    with alloc = alloc() { frame.code.extend_from_slice(&[0; 16]); }
    frame.unwind_frame = Some(blaze_code::unwind::Frame::PLAIN);
    assert_eq!(refuse(frame), RelinkRequired::UnwindChanged { symbol: middle });
    let mut relro = Emitted::new_in(alloc());
    with alloc = alloc() {
        relro.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        relro.relro.extend_from_slice(&[0; 8]);
    }
    assert_eq!(refuse(relro), RelinkRequired::RelroNotSupported { symbol: middle });
    for (space, kind, addend, reason) in [
        (Space::Static, RelocKind::Page21, 0, RelinkRequired::DataLayoutChanged),
        (Space::Tls, RelocKind::GotPage21, 0, RelinkRequired::TlsLayoutChanged),
        (Space::Func, RelocKind::Page21, 4, RelinkRequired::InteriorReference { symbol: leaf }),
    ] {
        let mut body = Emitted::new_in(alloc());
        let target = body.target(Target { space, symbol: leaf });
        with alloc = alloc() {
            body.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
            body.relocs.push(Reloc { at: 0, in_relro: false, kind, target, addend });
        }
        assert_eq!(refuse(body), reason);
    }
}

#[test]
fn folded_body_cannot_be_patched_through_either_symbol() {
    let [_, middle, leaf] = symbols();
    let mut image = guard_bytes(CapVec::new());
    let (_, slots) = program(MAC, |input| {
        let mut functions = [input.functions[0], input.functions[1], input.functions[2]];
        functions[1].record = input.functions[2].record;
        let custom = RecordsProgramIn { functions: &functions, ..*input };
        with alloc = alloc() { export_records_with_slots(&custom, MAC, &mut image) }.unwrap()
    });
    let table = slots.unwrap();
    let dir = SlotDirectory::new(&table).unwrap();
    assert_eq!(dir.lookup(middle).unwrap().file_offset, dir.lookup(leaf).unwrap().file_offset);
    let mut body = Emitted::new_in(alloc());
    with alloc = alloc() { body.code.extend_from_slice(&ARM_TRAP); }
    let replacement = finish(MAC, body);
    for symbol in [middle, leaf] {
        assert_eq!(
            plan_inplace_patch(&image, &dir, &[edit(symbol, replacement.as_slice())], alloc()).unwrap_err(),
            RelinkRequired::SharedFoldedSlot { symbol },
        );
    }
}

#[test]
fn stale_last_slot_or_signature_rejects_all_writes_before_apply() {
    let [main, middle, leaf] = symbols();
    for platform in [MAC, Platform::LinuxArm64, Platform::LinuxX86_64] {
        let (image, table) = link(platform, DYNAMIC, SMALL);
        let dir = SlotDirectory::new(&table).unwrap();
        let replacement = function(platform, 0, Some(leaf));
        let edits = [edit(main, replacement.as_slice()), edit(middle, replacement.as_slice())];
        let ops = plan_inplace_patch(&image, &dir, &edits, alloc()).unwrap();
        let last = dir.lookup(main).unwrap().file_offset.max(dir.lookup(middle).unwrap().file_offset);
        let assert_atomic = |changed: &mut [u8], reason: RelinkRequired| {
            let before = snapshot(changed);
            assert_eq!(ops.apply_to_slice(changed), Err(reason));
            assert_eq!(changed, before.as_slice());
        };
        let corrupt = |at: u64| {
            let mut changed = snapshot(&image);
            changed[usize::try_from(at).unwrap()] ^= 1;
            changed
        };
        assert_atomic(&mut corrupt(last), RelinkRequired::ImageMismatch);
        if let Some(sig) = dir.code_signature(&image).unwrap() {
            assert_atomic(&mut corrupt(0), RelinkRequired::PatchRefused(crate::DeltaRefusal::MachoPatchRefused(
                crate::PatchSkipReason::HeaderOrLoadCommandMismatch,
            )));
            assert_atomic(&mut corrupt(sig.signature_offset), RelinkRequired::InvalidCodeSignature);
            let hash = sig.hash_table_offset + (last >> sig.page_shift) * u64::from(sig.hash_size);
            assert_atomic(&mut corrupt(hash), RelinkRequired::ImageMismatch);
            // A competing patch can leave the page validly signed but stale.
            let other = function(platform, 3, None);
            let rival = plan_inplace_patch(&image, &dir, &[edit(middle, other.as_slice())], alloc()).unwrap();
            let mut changed = snapshot(&image);
            rival.apply_to_slice(&mut changed).unwrap();
            check::macho(&changed).unwrap();
            assert_atomic(&mut changed, RelinkRequired::ImageMismatch);
        }
    }
}

#[test]
fn stale_identity_and_damaged_signature_are_refused() {
    let [_, middle, leaf] = symbols();
    for platform in [MAC, Platform::LinuxArm64, Platform::LinuxX86_64] {
        let (mut image, mut table) = link(platform, DYNAMIC, SMALL);
        let dir = SlotDirectory::new(&table).unwrap();
        let bytes = function(platform, 0, Some(leaf));
        let edits = [edit(middle, bytes.as_slice())];
        let id = image.windows(16).position(|window| window == table.binary_uuid()).unwrap();
        image[id] ^= 1;
        assert!(matches!(plan_inplace_patch(&image, &dir, &edits, alloc()), Err(RelinkRequired::ImageMismatch)));
        image[id] ^= 1;
        if platform == MAC {
            let sig = dir.code_signature(&image).unwrap().unwrap();
            let page = dir.lookup(middle).unwrap().file_offset / 4096;
            for offset in [sig.signature_offset, sig.hash_table_offset + page * 32] {
                let offset = usize::try_from(offset).expect("signature offset");
                image[offset] ^= 1;
                assert!(matches!(
                    plan_inplace_patch(&image, &dir, &edits, alloc()),
                    Err(RelinkRequired::InvalidCodeSignature)
                ));
                assert!(matches!(
                    crate::plan_records_par_incremental_patch_checked(
                        &image, &table, &edits, alloc(), &SequentialExportRunner,
                    ).unwrap(),
                    crate::IncrementalPatchResult::RequiresFullLink(
                        crate::DeltaRefusal::MachoPatchRefused(crate::PatchSkipReason::SignatureMissing)
                    )
                ));
                image[offset] ^= 1;
            }
        }
        table.set_commit_state(PatchCommitState::InProgress);
        let dir = SlotDirectory::new(&table).unwrap();
        assert!(matches!(
            plan_inplace_patch(&image, &dir, &edits, alloc()),
            Err(RelinkRequired::PatchInProgress)
        ));
    }
}
