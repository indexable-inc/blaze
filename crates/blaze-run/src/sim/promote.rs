//! [`Promote`] with sampled heat, the optimizing tier modelled as jobs that end in any order, and
//! [`Slots`] publishing each placement.
//!
//! The oracle: a slot is laid out in the hot region at most once, and only once its samples
//! reached the bound; every slot that reached it and whose record was made is laid out by the end;
//! placements never overlap, are aligned and stay inside the region; each is published by exactly
//! one store of its slot word, naming the new optimized body. The control: a batch kept after it
//! was laid out (`Plant::PromoteTwice`) lays a slot out again, and the oracle says "promoted twice".
//! A unit test pins the order: a hot callee follows its heavy caller, whatever order they came in.

use std::collections::BTreeSet;
use std::format;

use blaze_own::{BrandedAlloc, LinearGuard};

use crate::test_support::must_ok;
use crate::guarded::GuardedVec;
use blaze_sim::{Broke, Config, Tape, check, control};

use super::{harness, key, oracle};
use crate::heat::Config as HeatConfig;
use crate::promote::{Config as PromoteConfig, Error, Placement, Promote, SlotEdge, SlotSamples};
use crate::slots::{Names, Slots, Write};
use crate::{CodeRef, Plant, SlotId, Tier};

const SLOTS: u32 = 6;
const BOUND: u32 = 30;
const HOT: PromoteConfig = PromoteConfig { hot_bytes: 1 << 16, align: 16, max_cluster: 1 << 20 };

fn optimized(slot: SlotId) -> CodeRef {
    CodeRef(key(1000 + u64::from(slot.0)))
}

fn fast(slot: SlotId) -> CodeRef {
    CodeRef(key(2000 + u64::from(slot.0)))
}

fn promoted(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let scratch = blaze_own::testing::heap().alloc();
    BrandedAlloc::scope(scratch, |alloc| {
        let mut promote = with alloc = scratch { Promote::new(SLOTS, HeatConfig { bound: BOUND }, HOT).map_err(harness)? };
        promote.plant = plant;
        let mut slots = LinearGuard::new(
            Slots::new(SLOTS, 64, alloc).map_err(harness)?,
            |s| s.free(alloc),
        );
        let mut writes: GuardedVec<'_, Write> = GuardedVec::new_in(scratch);
        // Every slot runs fast code first, its slot word naming the fast body.
        for at in 0..SLOTS {
            slots.publish(SlotId(at), Tier::Fast, fast(SlotId(at)), alloc, &mut writes).map_err(harness)?;
        }
        writes.clear();
        let mut hot: GuardedVec<'_, SlotId> = GuardedVec::new_in(scratch);
        let mut optimizing: GuardedVec<'static, SlotId> = GuardedVec::default();
        let mut made = BTreeSet::new();
        let mut laid: BTreeSet<SlotId> = BTreeSet::new();
        let mut spans: GuardedVec<'static, (u64, u64)> = GuardedVec::default();
        let mut placements: GuardedVec<'_, Placement> = GuardedVec::new_in(scratch);
        let steps = tape.range(1..120, "steps");
        let mut step = 0;
        while step < steps || !optimizing.is_empty() || !made.is_empty() {
            step += 1;
            if step > steps + 1000 {
                return Err(Broke::Oracle(format!("never settled: made {made:?}, optimizing {optimizing:?}")));
            }
            let action = if step < steps { tape.below(3, "action") } else if !optimizing.is_empty() { 1 } else { 2 };
            match action {
                0 => {
                    let mut rows = GuardedVec::default();
                    let mut edges = GuardedVec::default();
                    for at in 0..SLOTS {
                        if tape.coin("sampled") {
                            rows.push(SlotSamples { slot: SlotId(at), samples: u32::try_from(tape.below(12, "samples")).map_err(harness)? });
                        }
                    }
                    for _ in 0..tape.below(4, "edges") {
                        let caller = SlotId(u32::try_from(tape.below(u64::from(SLOTS), "caller")).map_err(harness)?);
                        let callee = SlotId(u32::try_from(tape.below(u64::from(SLOTS), "callee")).map_err(harness)?);
                        edges.push(SlotEdge { caller, callee, samples: u32::try_from(tape.below(12, "edge samples")).map_err(harness)? });
                    }
                    promote.sampled(&rows, &edges, &mut hot).map_err(harness)?;
                    for slot in hot.drain(..) {
                        let samples = promote.samples(slot).unwrap_or(0);
                        oracle(samples >= u64::from(BOUND), || {
                            format!("slot {} was made hot with {samples} samples, under the bound", slot.0)
                        })?;
                        oracle(!optimizing.contains(&slot) && !made.contains(&slot) && !laid.contains(&slot), || {
                            format!("slot {} was made hot twice: promoted twice", slot.0)
                        })?;
                        optimizing.push(slot);
                    }
                }
                1 if !optimizing.is_empty() => {
                    let slot = optimizing.remove_shift(tape.index(optimizing.len(), "ended")).ok_or_else(|| harness("invalid simulation queue index"))?;
                    let len = 4 * tape.range(1..200, "words");
                    promote.ready(slot, optimized(slot), len).map_err(harness)?;
                    made.insert(slot);
                }
                2 => {
                    promote.place(&mut placements).map_err(harness)?;
                    for placement in placements.drain(..) {
                        let slot = placement.slot;
                        oracle(laid.insert(slot), || format!("slot {} was laid out again: promoted twice", slot.0))?;
                        oracle(made.remove(&slot), || format!("slot {} was laid out with no record made", slot.0))?;
                        let end = placement.at + placement.len;
                        oracle(placement.at % HOT.align == 0 && end <= HOT.hot_bytes, || {
                            format!("slot {} at {}..{end}: unaligned or past the region", slot.0, placement.at)
                        })?;
                        for &(low, high) in &spans {
                            oracle(end <= low || placement.at >= high, || {
                                format!("slot {} at {}..{end} overlaps {low}..{high}", slot.0, placement.at)
                            })?;
                        }
                        spans.push((placement.at, end));
                        slots.publish(slot, Tier::Optimized, placement.code, alloc, &mut writes).map_err(harness)?;
                        let stores: GuardedVec<'static, Write> =
                            writes.drain(..).filter(|write| matches!(write, Write::Slot { .. })).collect();
                        let one = match stores[..] {
                            [Write::Slot { slot: at, word }] => {
                                at == slot && matches!(word.names(), Names::Code { tier: Tier::Optimized, .. })
                            }
                            _ => false,
                        };
                        oracle(one, || format!("slot {}'s promotion stored {stores:?}, not one slot word", slot.0))?;
                    }
                }
                _ => continue,
            }
        }
        oracle(made.is_empty(), || format!("records made and never laid out: {made:?}"))?;
        Ok(())
    })
}

/// The invariant: a sampled hot slot is promoted into the hot region at most once, with aligned non-overlapping placement inside the region.
/// Prints `test sim::promote::a_sampled_hot_function_is_promoted_once_into_the_hot_region ... ok`.
#[test]
fn a_sampled_hot_function_is_promoted_once_into_the_hot_region() {
    check(Config::cases(2000), |tape: &Tape| promoted(tape, Plant::None));
}

/// The control (rule 53). Prints
/// `test sim::promote::the_oracle_catches_a_slot_promoted_twice ... ok` and, on standard error,
/// "plant PromoteTwice: caught at case k of 2000".
#[test]
fn the_oracle_catches_a_slot_promoted_twice() {
    control(Config::cases(2000), Plant::None, Plant::PromoteTwice, "promoted twice", promoted);
}

#[test]
fn admission_is_once_across_pending_refused_and_placed_batches() {
    let heap = blaze_own::testing::heap().alloc();
    let config = PromoteConfig { hot_bytes: u64::MAX, ..HOT };
    let mut promote = with alloc = heap { must_ok(Promote::new(3, HeatConfig { bound: 1 }, config), "promotion") };
    let mut out = GuardedVec::new_in(heap);
    let a = SlotId(0);
    let b = SlotId(1);
    must_ok(promote.ready(a, optimized(a), u64::MAX - 1), "first");
    assert_eq!(promote.ready(a, optimized(a), 1), Err(Error::Twice { slot: a }));
    must_ok(promote.place(&mut out), "fits");
    assert_eq!(promote.ready(a, optimized(a), 1), Err(Error::Twice { slot: a }));
    out.clear();
    must_ok(promote.ready(b, optimized(b), 1), "second");
    // One byte remains but aligning its start would wrap to offset zero.
    assert_eq!(promote.place(&mut out), Err(Error::HotFull { want: 1, left: 1 }));
    assert_eq!(promote.ready(b, optimized(b), 1), Err(Error::Twice { slot: b }));
    must_ok(promote.ready(SlotId(2), optimized(SlotId(2)), u64::MAX), "third");
    assert_eq!(promote.place(&mut out), Err(Error::HotFull { want: u64::MAX, left: 1 }));
    assert!(out.is_empty());
    assert_eq!(promote.used(), u64::MAX - 1);
}

/// The hot region's order: a callee whose heaviest caller calls it for more than a tenth of its
/// weight follows that caller, whichever was made ready first; a slot with no such caller keeps
/// its own place by density. Prints
/// `test sim::promote::a_hot_callee_follows_its_caller_in_the_hot_region ... ok`.
#[test]
fn a_hot_callee_follows_its_caller_in_the_hot_region() {
    for callee_first in [true, false] {
        let scratch = blaze_own::testing::heap().alloc();
        let mut promote = with alloc = scratch { must_ok(Promote::new(4, HeatConfig { bound: 1 }, HOT), "a promotion") };
        let mut hot: GuardedVec<'_, SlotId> = GuardedVec::new_in(scratch);
        let rows = [
            SlotSamples { slot: SlotId(0), samples: 10 },
            SlotSamples { slot: SlotId(1), samples: 50 },
            SlotSamples { slot: SlotId(2), samples: 40 },
        ];
        let edges = [SlotEdge { caller: SlotId(0), callee: SlotId(1), samples: 30 }];
        must_ok(promote.sampled(&rows, &edges, &mut hot), "sampled");
        let ready = |promote: &mut Promote<'_>, slot: u32| {
            must_ok(promote.ready(SlotId(slot), optimized(SlotId(slot)), 64), "ready");
        };
        if callee_first {
            ready(&mut promote, 1);
            ready(&mut promote, 2);
            ready(&mut promote, 0);
        } else {
            ready(&mut promote, 0);
            ready(&mut promote, 2);
            ready(&mut promote, 1);
        }
        let mut out: GuardedVec<'_, Placement> = GuardedVec::new_in(scratch);
        must_ok(promote.place(&mut out), "placed");
        let order: GuardedVec<'static, u32> = out.iter().map(|it| it.slot.0).collect();
        // Slot 1 (the densest, 50 over 64 bytes) joins its caller 0's cluster (a call of 30 is
        // more than a tenth of 50), which then holds 60 over 128 bytes; slot 2 alone holds 40 over
        // 64, denser, so it comes first, then the cluster of 0 and 1 in its merge order.
        assert_eq!(order.as_slice(), &[2, 0, 1], "callee first: {callee_first}");
        let offsets: GuardedVec<'static, u64> = out.iter().map(|it| it.at).collect();
        assert_eq!(offsets.as_slice(), &[0, 64, 128]);
    }
}
