//! The recorder keeps each read once as it is offered (recorder.rs `Recorder::read`): a
//! repeat is never pushed, so the sort at `finish` is of the distinct reads alone.
//!
//! Rule 23, the cause removed: before this piece every offer was pushed and the whole tape
//! sorted at `finish`, so the first test's 100,000 offers were sorted (at least 99,999
//! compares, and `kept` was the tape's length until the dedup). Removing the recorder's
//! membership check fails the bound on `sort_compares`.

use blaze_id::{ContentId, ItemKey};
use blaze_own::cap::Vec;
use crate::guarded::{Covariant, dedup_sorted};
use blaze_scope::names_cells::NameCell;
use blaze_scope::names_cells::CellSink as _;
use blaze_surface::Namespace;

use super::head_tests::a;
use super::recorder::{
    BodyReadScratch, CoarseRead, MOST_READS, PlacedCell, ReadSink, ReadsFull, Recorder,
    RecorderOpts, Repeats, SharedBindingKeys, TableRead,
};
use super::owned_reads::{OwnedRecorder, OwnedRecorderOpts, Owning, ReadOwners as _};
use super::recorder::NamesInto;
use crate::front2::heads::Want;

const NAMES: [&str; 37] = [
    "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z", "Vec", "Option", "Result", "String", "Box", "Rc", "Arc", "Cell", "RefCell", "HashMap", "Iterator",
];

fn key(n: u32) -> ItemKey {
    let mut bytes = [0u8; 32];
    bytes[..4].copy_from_slice(&n.to_be_bytes());
    ItemKey(ContentId(bytes))
}

/// The `i`th of a pool of distinct reads, of every kind.
fn read_of(i: u32) -> TableRead {
    match i % 4 {
        0 => TableRead::Names(NameCell::Item { key: key(i) }),
        1 => TableRead::Names(NameCell::Module { module: key(i) }),
        2 => {
            let mut item = [0u8; 16];
            item[..4].copy_from_slice(&i.to_be_bytes());
            TableRead::Head { item, part: crate::must_ok(u8::try_from(i % 7), "part below seven") }
        }
        _ => {
            let mut krate = [0u8; 16];
            krate[..4].copy_from_slice(&i.to_be_bytes());
            TableRead::Impls { krate, bucket: [crate::must_ok(u8::try_from(i % 251), "bucket below 251"); 16] }
        }
    }
}

/// 100,000 offers of 50 distinct cells (runs of one cell, then interleaved): 50 kept, every
/// offer counted, and the sort's compares bounded by the distinct reads (50 * 50), not the
/// tape (the old recorder sorted all 100,000).
#[test]
fn a_hundred_thousand_reads_of_fifty_cells_keep_fifty() {
    let r = Recorder::new(RecorderOpts { alloc: a() });
    for i in 0..100_000u32 {
        // Runs of 7 of one cell, cycling through 50 cells.
        r.read(read_of((i / 7) % 50));
    }
    let so_far = r.tally();
    assert_eq!((so_far.offered, so_far.kept), (100_000, 50), "{so_far:?}");
    let (list, tally) = crate::must_ok(r.finish_tallied(), "within the cap");
    assert_eq!(tally.offered, 100_000);
    assert_eq!(tally.kept, 50);
    assert_eq!(list.len(), 50);
    assert!(tally.sort_compares <= 50 * 50, "compares {} past the bound of the distinct reads", tally.sort_compares);
    assert!(list.windows(2).all(|w| w[0] < w[1]), "sorted, each once");
}

/// A NAMES LOOKUP HASHES NOTHING ON A REPEAT (recorder.rs `ReadSink::binding`): 10,000 binding
/// lookups of 37 distinct (module, namespace, name) reads, put through the walk's sink
/// (`NamesInto` over the recorder, as front2 tables/view.rs walks), derive 37 keys, and the list
/// equals the per-read keying's (the trait's default, through a sink that keys each read):
/// byte-equal cells (rule 21). The owned recorder the same. CONTROL (rule 23): the default
/// keying derives a key per lookup, so the counter is the recorder's own.
#[test]
fn ten_thousand_lookups_of_thirty_seven_names_derive_thirty_seven_keys() {
    let read = |i: u32| -> (ItemKey, Namespace, &'static str) {
        let at = blaze_own::blaze_int::idx(i * 7 + i / 5) % NAMES.len();
        // The module and namespace are functions of the name: 37 distinct reads in all.
        let ns = if at % 2 == 0 { Namespace::Types } else { Namespace::Values };
        (key(crate::must_ok(u32::try_from(at % 3), "module below three")), ns, NAMES[at])
    };
    let r = Recorder::new(RecorderOpts { alloc: a() });
    let walk = NamesInto(&r);
    // The per-read keying (the trait's default), the oracle.
    let oracle = Recorder::new(RecorderOpts { alloc: a() });
    for i in 0..10_000u32 {
        let (module, ns, name) = read(i);
        walk.put_binding(module, ns, name);
        oracle.read(TableRead::Names(NameCell::Binding { module, name: blaze_scope::cell_key::cell_key(ns, name) }));
    }
    assert_eq!(r.binding_keys_derived(), 37, "one key a distinct read");
    assert_eq!(oracle.binding_keys_derived(), 0, "CONTROL: keyed by the caller, the recorder derived none");
    let (mine, theirs) = (crate::must_ok(r.finish(), "within the cap"), crate::must_ok(oracle.finish(), "within the cap"));
    assert_eq!(mine.len(), 37);
    assert_eq!(&mine[..], &theirs[..], "byte-equal cells however the key is derived");
    // The owned recorder, through one owner.
    let owned = OwnedRecorder::new(OwnedRecorderOpts { alloc: a(), owning: Owning::Each });
    let owner = Want::Fn(blaze_id::ItemKey(ContentId([9; 32])));
    owned.enter(owner);
    let walk = NamesInto(&owned);
    for i in 0..10_000u32 {
        let (module, ns, name) = read(i);
        walk.put_binding(module, ns, name);
    }
    owned.leave();
    assert_eq!(owned.binding_keys_derived(), 37, "the owned recorder: one key a distinct read");
    let alloc = a();
    let mut kept = Covariant::new(Vec::new(), alloc);
    crate::must_ok(owned.reads_of(owner, &mut |one| with alloc = alloc { kept.push(one) }), "its reads");
    assert_eq!(&kept[..], &mine[..], "the owned recorder's cells equal the recorder's");
}

/// A mixed tape (drawn: lengths, a pool, repeats, every kind) finishes as the old recorder's
/// list: the whole tape sorted and deduplicated. The planted drop is offered too and must be
/// absent from both.
#[test]
fn a_mixed_tape_finishes_as_the_whole_tape_sorted() {
    blaze_sim::check(blaze_sim::Config::DEFAULT, |tape| {
        let pool = crate::must_ok(u32::try_from(tape.below(64, "pool")), "pool below 64") + 1;
        let len = tape.below(2_000, "len");
        let planted = tape.below(2, "plant") == 1;
        let dropped = NameCell::Item { key: key(0) };
        let r = Recorder::new(RecorderOpts { alloc: a() });
        if planted {
            r.plant_drop(dropped);
        }
        let alloc = a();
        let mut oracle = Covariant::new(Vec::new(), alloc);
        for _ in 0..len {
            let read = read_of(crate::must_ok(u32::try_from(tape.below(u64::from(pool), "read")), "read below pool"));
            r.read(read);
            if !(planted && read == TableRead::Names(dropped)) {
                with alloc = alloc {
                    oracle.push(read);
                }
            }
        }
        oracle.sort_unstable();
        dedup_sorted(&mut oracle);
        let (list, tally) = crate::must_ok(r.finish_tallied(), "within the cap");
        assert_eq!(&list[..], &oracle[..], "the old recorder's list");
        assert_eq!(crate::must_ok(usize::try_from(tally.kept), "kept count"), oracle.len());
    });
}

fn upstream_head(n: u32) -> TableRead {
    let mut item = [7; 16];
    // Keep both the crate prefix and the old direct-mapped filter's tail constant.
    item[8..12].copy_from_slice(&n.to_le_bytes());
    TableRead::Head { item, part: 0 }
}

const SCOPE: CoarseRead = CoarseRead {
    slot: 0,
    placed: PlacedCell { kind: 1, subject: [7; 32], cell: [0; 16] },
};

#[test]
fn ten_thousand_upstream_heads_keep_one_cell_and_less_than_a_tenth_the_bytes() {
    let exact = Recorder::new(RecorderOpts { alloc: a() });
    let shared = SharedBindingKeys::new(a());
    let mut scratch = BodyReadScratch::new(a());
    let coarse = Recorder::with_scratch(RecorderOpts { alloc: a() }, &shared, &mut scratch);
    for i in 0..10_000 {
        let read = upstream_head(i);
        exact.read(read);
        coarse.read_coarse(read, SCOPE);
    }
    assert_eq!(exact.tally().kept, 10_000);
    assert_eq!(coarse.tally().kept, 1);
    assert!(coarse.placed_keys().iter().eq([Some(SCOPE.placed)]));
    assert!(10 * coarse.table_bytes() < exact.table_bytes());
}

#[test]
fn worker_scratch_is_clean_between_bodies_and_persistent_across_items() {
    let shared = SharedBindingKeys::new(a());
    let mut scratch = BodyReadScratch::new(a());
    let spill = CoarseRead { slot: 1024, ..SCOPE };
    for count in [4096u32, 1, 4096, 1] {
        let mut r = Recorder::with_scratch(RecorderOpts { alloc: a() }, &shared, &mut scratch);
        assert!(r.recorded_prefix().is_empty());
        assert!(r.placed_keys().is_empty());
        r.read_coarse(upstream_head(0), spill);
        for i in 1..=count {
            r.read(upstream_head(i));
        }
        assert_eq!(r.tally().kept, u64::from(count) + 1);
        assert_eq!(r.placed_keys().iter().next(), Some(Some(spill.placed)));
        assert!(r.placed_keys().iter().skip(1).all(|id| id.is_none()));
        let (batch, _) = crate::must_ok(r.take_item(), "first item");
        assert_eq!(r.transferred_placements().len(), batch.len());
        assert_eq!(r.transferred_placements().iter().next(), Some(Some(spill.placed)));
        r.reuse_item_buffer(batch);
        r.read_coarse(upstream_head(0), spill);
        r.read(upstream_head(1));
        assert!(r.recorded_prefix().is_empty());
        assert!(r.placed_keys().is_empty());
        r.read(upstream_head(count + 1));
        assert!(r.placed_keys().iter().eq([None]));
        assert_eq!(&crate::must_ok(r.finish(), "second item")[..], &[upstream_head(count + 1)]);
    }
}

#[test]
fn reusing_overflow_after_a_clear_migrates_all_inline_keys_again() {
    let r = Recorder::new(RecorderOpts { alloc: a() });
    let filter = &r.filters().head;
    for start in [0u128, 32] {
        for n in start..start + 32 {
            assert!(!filter.contains(n, 0));
            filter.insert(n, 0, a());
        }
        for n in start..start + 32 {
            assert!(filter.contains(n, 0), "lost {n} on spill");
        }
        // The planted-drop hook clears all fast filters but retains overflow capacity.
        r.plant_drop(NameCell::Item { key: key(0) });
        assert!(!filter.contains(start, 0));
    }
}

#[test]
fn at_the_read_limit_a_duplicate_cannot_hide_the_next_new_key() {
    let mut r = Recorder::new(RecorderOpts { alloc: a() });
    let limit = crate::must_ok(u32::try_from(MOST_READS), "read ordinal");
    for i in 0..limit {
        r.read(upstream_head(i));
        if (i + 1) % 4096 == 0 {
            let (batch, _) = crate::must_ok(r.take_item(), "still within the cap");
            r.reuse_item_buffer(batch);
        }
    }
    // These early reads also miss the old recent filter, exposing the bulk early return.
    r.seed_preplaced_one(upstream_head(0), None);
    assert!(r.keys().is_ok());
    r.seed_preplaced(&[(upstream_head(1), None), (upstream_head(limit), None)]);
    assert!(matches!(r.finish(), Err(ReadsFull { most: MOST_READS })));
}

#[test]
fn coarse_masks_and_semantic_dependencies_commute_with_structural_reads() {
    use blaze_scope::names_cells::name_bloom_bits;
    let module = ItemKey(ContentId([7; 32]));
    let structural = TableRead::Names(NameCell::Module { module });
    let root = TableRead::Names(NameCell::Root { krate: module.crate_prefix() });
    let mask = name_bloom_bits(Namespace::Types, "A") | name_bloom_bits(Namespace::Values, "f");
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let r = Recorder::new(RecorderOpts { alloc: a() });
        // A speculative lookup wins the canonical slot before the first semantic read.
        r.read_coarse(root, SCOPE);
        for op in order {
            match op {
                0 => r.read_coarse(structural, SCOPE),
                1 => r.binding_coarse(module, Namespace::Types, "A", SCOPE),
                _ => r.binding_coarse(module, Namespace::Values, "f", SCOPE),
            }
        }
        let mut deps = Covariant::new(Vec::new(), a());
        r.collect_semantic_deps([1; 8], &mut deps);
        assert_eq!(deps.as_slice(), &[module.crate_prefix()]);
        assert!(r.placed_keys().iter().eq([Some(SCOPE.placed)]));
        assert_eq!(&*r.mod_blooms(), &[(module, mask)]);
        r.clear_mod_blooms();
        r.binding_coarse(module, Namespace::Types, "A", SCOPE);
        assert_eq!(&*r.mod_blooms(), &[(module, name_bloom_bits(Namespace::Types, "A"))]);
    }
}

#[test]
fn a_structural_alias_cannot_hide_an_exact_binding_on_the_same_placed_cell() {
    use blaze_scope::names_cells::name_bloom_bits;
    let module = ItemKey(ContentId([7; 32]));
    let structural = TableRead::Names(NameCell::Module { module });
    for structural_first in [false, true] {
        let r = Recorder::new(RecorderOpts { alloc: a() });
        for is_structural in [structural_first, !structural_first] {
            if is_structural {
                r.read_cell(structural, SCOPE.placed);
            } else {
                crate::must_ok(r.binding_mapped(module, Namespace::Types, "A", |_| Ok::<_, ()>(Some(SCOPE.placed))), "placed");
            }
        }
        assert!(r.placed_keys().iter().eq([Some(SCOPE.placed)]));
        assert_eq!(&*r.mod_blooms(), &[(module, name_bloom_bits(Namespace::Types, "A"))]);
    }
}

#[test]
fn replay_of_a_hashed_binding_widens_even_after_an_exact_hit() {
    let module = ItemKey(ContentId([7; 32]));
    let ns = Namespace::Types;
    let raw = TableRead::Names(NameCell::Binding { module, name: blaze_scope::cell_key::cell_key(ns, "A") });
    for raw_first in [false, true] {
        let plain = Recorder::new(RecorderOpts { alloc: a() });
        let placed = Recorder::new(RecorderOpts { alloc: a() });
        let coarse = Recorder::new(RecorderOpts { alloc: a() });
        for replay in [raw_first, !raw_first] {
            if replay {
                plain.replay(Ok(&[raw]));
                placed.seed_preplaced_one(raw, Some(SCOPE.placed));
                coarse.read_coarse(raw, SCOPE);
            } else {
                plain.binding(module, ns, "A");
                crate::must_ok(placed.binding_mapped(module, ns, "A", |_| Ok::<_, ()>(Some(SCOPE.placed))), "placed");
                coarse.binding_coarse(module, ns, "A", SCOPE);
            }
        }
        for r in [&plain, &placed, &coarse] {
            assert_eq!(r.tally().kept, 1);
            assert_eq!(&*r.mod_blooms(), &[(module, u128::MAX)]);
        }
    }
}

#[test]
fn muted_coarse_hits_and_failed_binding_placements_do_not_poison_membership() {
    let module = ItemKey(ContentId([7; 32]));
    let shared = SharedBindingKeys::new(a());
    for r in [
        Recorder::new(RecorderOpts { alloc: a() }),
        Recorder::with_shared_bindings(RecorderOpts { alloc: a() }, &shared),
    ] {
        r.asking(Some(blaze_typeck::Asking { kind: 0, repeat: true }));
        r.read_coarse(upstream_head(0), SCOPE);
        r.binding_coarse(module, Namespace::Types, "A", SCOPE);
        r.asking(None);
        assert!(r.recorded_prefix().is_empty());
        assert!(r.mod_blooms().is_empty());
        r.read_coarse(upstream_head(0), SCOPE);
        assert!(r.placed_keys().iter().eq([Some(SCOPE.placed)]));
        for failure in [1, 2] {
            let result = r.binding_mapped(module, Namespace::Values, "retry", |_| Err(failure));
            assert_eq!(result, Err(failure));
        }
    }
}

#[test]
fn placement_callbacks_can_record_nested_reads_before_the_outer_commit() {
    let module = ItemKey(ContentId([7; 32]));
    let shared = SharedBindingKeys::new(a());
    let mut scratch = BodyReadScratch::new(a());
    let r = Recorder::with_scratch(RecorderOpts { alloc: a() }, &shared, &mut scratch);
    crate::must_ok(r.binding_mapped(module, Namespace::Types, "outer", |_| {
        r.read_mapped(upstream_head(1), || {
            r.binding(module, Namespace::Values, "inner");
            Ok::<_, ()>(Some(SCOPE.placed))
        })?;
        Ok::<_, ()>(Some(SCOPE.placed))
    }), "nested placement");
    assert_eq!(shared.derived(), 2);
    assert!(r.placed_keys().iter().eq([None, Some(SCOPE.placed)]));
    assert_eq!(r.recorded_prefix()[1], upstream_head(1));
}

#[test]
fn an_incomplete_entry_leaves_no_state_in_the_next_worker_recorder() {
    let module = ItemKey(ContentId([7; 32]));
    let shared = SharedBindingKeys::new(a());
    let mut scratch = BodyReadScratch::new(a());
    let batch = [(upstream_head(0), Some(SCOPE.placed))];
    {
        let r = Recorder::with_scratch(RecorderOpts { alloc: a() }, &shared, &mut scratch);
        r.set_repeats(Repeats::Offer);
        r.asking(Some(blaze_typeck::Asking { kind: 0, repeat: true }));
        r.seed_preplaced(&batch);
        r.mark_front_seeded();
        r.binding_coarse(module, Namespace::Types, "A", SCOPE);
        r.plant_drop(NameCell::Module { module });
        r.replay(Err(ReadsFull { most: MOST_READS }));
        assert!(r.keys().is_err());
    }
    let r = Recorder::with_scratch(RecorderOpts { alloc: a() }, &shared, &mut scratch);
    assert!(!r.front_seeded());
    assert!(!r.in_repeat_ask());
    assert!(!r.has_plant_drop());
    assert!(crate::must_ok(r.keys(), "fresh proof").is_empty());
    assert!(r.mod_blooms().is_empty());
    let mut deps = Covariant::new(Vec::new(), a());
    r.collect_semantic_deps([1; 8], &mut deps);
    assert!(deps.is_empty());
    r.asking(Some(blaze_typeck::Asking { kind: 0, repeat: true }));
    assert!(r.is_muted());
    r.asking(None);
    r.seed_preplaced(&batch);
    assert_eq!(&*r.recorded_prefix(), &[upstream_head(0)]);
}

#[test]
fn reusing_a_batch_address_preserves_every_aliased_read_and_its_metadata() {
    let module = ItemKey(ContentId([7; 32]));
    let root = TableRead::Names(NameCell::Root { krate: module.crate_prefix() });
    let structural = TableRead::Names(NameCell::Module { module });
    let binding = TableRead::Names(NameCell::Binding {
        module,
        name: blaze_scope::cell_key::cell_key(Namespace::Types, "A"),
    });
    let bulk = Recorder::new(RecorderOpts { alloc: a() });
    let individual = Recorder::new(RecorderOpts { alloc: a() });
    let mut batch = [(root, Some(SCOPE.placed)); 2];
    for read in [root, structural, binding] {
        batch[1].0 = read;
        bulk.seed_preplaced(&batch);
        individual.read_cell(root, SCOPE.placed);
        individual.read_cell(read, SCOPE.placed);
        assert_eq!(&*bulk.mod_blooms(), &*individual.mod_blooms());
    }
    batch[1] = (TableRead::Signature { key: key(1) }, None);
    bulk.seed_preplaced(&batch);
    individual.read(batch[1].0);
    for r in [&bulk, &individual] {
        assert_eq!(&*r.recorded_prefix(), &[root, batch[1].0]);
        assert!(r.placed_keys().iter().eq([Some(SCOPE.placed), None]));
        assert_eq!(&*r.mod_blooms(), &[(module, u128::MAX)]);
        let mut deps = Covariant::new(Vec::new(), a());
        r.collect_semantic_deps([1; 8], &mut deps);
        assert_eq!(deps.as_slice(), &[key(1).crate_prefix(), module.crate_prefix()]);
    }
}

#[test]
fn reverse_module_order_emits_sorted_masks_and_accepts_updates_after_projection() {
    use blaze_scope::names_cells::name_bloom_bits;
    let mut r = Recorder::new(RecorderOpts { alloc: a() });
    for n in (1..=4096).rev() {
        r.binding(key(n), Namespace::Types, "A");
    }
    let types = name_bloom_bits(Namespace::Types, "A");
    let values = name_bloom_bits(Namespace::Values, "f");
    assert!(r.mod_blooms().iter().copied().eq((1..=4096).map(|n| (key(n), types))));
    for n in (1..=4096).rev() {
        r.binding(key(n), Namespace::Values, "f");
    }
    assert!(r.mod_blooms_slice().iter().copied().eq((1..=4096).map(|n| (key(n), types | values))));
}

/// A changed exact input invalidates the compressed record iff the corresponding
/// certified target is present, or the raw input itself when no certificate exists.
/// The fixture supplies the allowed substitutions independently of the offers.
#[test]
fn every_exact_input_has_a_witness_and_the_oracle_rejects_a_member_collapsed_to_scope() {
    let own = TableRead::Head { item: [1; 16], part: 0 };
    let member = TableRead::Head { item: [2; 16], part: 0 };
    let signature = TableRead::Signature { key: ItemKey(ContentId([2; 32])) };
    let bucket = TableRead::Impls { krate: [7; 16], bucket: [5; 16] };
    let impl_whole = PlacedCell { kind: 2, ..SCOPE.placed };
    let frozen = CoarseRead {
        slot: 1,
        placed: PlacedCell { kind: 3, subject: [8; 32], cell: [0; 16] },
    };
    let names = TableRead::Names(NameCell::Root { krate: [8; 8] });
    let unfrozen_impl = TableRead::Impls { krate: [8; 16], bucket: [6; 16] };
    let reference = [
        (own, None),
        (member, None),
        (signature, None),
        (upstream_head(1), Some(SCOPE.placed)),
        (upstream_head(2), Some(SCOPE.placed)),
        (bucket, Some(impl_whole)),
        (names, Some(frozen.placed)),
        (unfrozen_impl, None),
    ];
    for plant in [false, true] {
        for offset in 0..reference.len() {
            let r = Recorder::new(RecorderOpts { alloc: a() });
            for &(read, _) in reference[offset..].iter().chain(&reference[..offset]) {
                if read == names {
                    r.read_coarse(read, frozen);
                } else if read == bucket {
                    r.read_cell(read, impl_whole);
                } else if read == upstream_head(1) || read == upstream_head(2) || (plant && read == member) {
                    r.read_coarse(read, SCOPE);
                } else {
                    r.read(read);
                }
            }
            let raw = r.recorded_prefix();
            let placed = r.placed_keys();
            assert_eq!(raw.len(), placed.len());
            for &(read, target) in &reference {
                let invalidates = raw.iter().zip(placed.iter()).any(|(&kept, id)| {
                    id == target && (id.is_some() || kept == read)
                });
                assert_eq!(invalidates, !(plant && read == member), "edit to {read:?}");
            }
            assert_eq!(raw.len(), if plant { 6 } else { 7 });
        }
    }
}
