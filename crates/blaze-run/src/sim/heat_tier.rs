//! [`Heat`] and [`Tier`] together, and the optimized record on a later run's load.
//!
//! The oracle of the first: a function is optimized exactly once when its count stub reaches
//! zero (however often it fires, and however late the events come), and never otherwise; a job
//! begun before a newer
//! snapshot is never filed or published. Of the second: an optimized record whose inlined
//! callee changed is never published, and the fast record is; one whose callees hold is.

use std::collections::{BTreeMap, BTreeSet};

use blaze_own::{Alloc, BrandedAlloc, LinearGuard, blaze_int::idx};
use blaze_sim::{Broke, Config, Tape, check, control};

use super::{harness, key, oracle};
use crate::test_support::must_ok;
use crate::guarded::GuardedVec;
use crate::heat::{Config as HeatConfig, Heat};
use crate::parent::{Config as ParentConfig, Effect as ParentEffect, Found, FoundOptimized, Function, Parent};
use crate::tier::{self, Callee, Inlined, Job, Optimized, Optimizer};
use crate::{CodeId, CodeRef, InstanceKey, Made, Nanos, Plant, RecordKey, SlotId, Snapshot, Tier, Why};

const SLOTS: u32 = 4;

fn instance(slot: SlotId) -> InstanceKey {
    InstanceKey(key(u64::from(slot.0)))
}

/// Gives each slot made hot to the tier; a second start of one is the oracle's finding.
fn give(hot: &mut GuardedVec<'_, SlotId>, tier: &mut tier::Tier<'_, '_>, effects: &mut GuardedVec<'_, tier::Effect>) -> Result<(), Broke> {
    for slot in hot.drain(..) {
        match tier.hot(slot, instance(slot), effects) {
            Ok(()) => {}
            Err(tier::Error::Twice { slot }) => {
                return Err(Broke::Oracle(format!("slot {} was tiered twice", slot.0)));
            }
            Err(error) => return Err(harness(error)),
        }
    }
    Ok(())
}

fn heated(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let heap = blaze_own::testing::heap().alloc();
    BrandedAlloc::scope(heap, |alloc| {
        let mut heat = with alloc = heap { Heat::new(SLOTS, HeatConfig { bound: 40 }).map_err(harness)? };
        heat.plant = plant;
        let mut tier = LinearGuard::new(
            tier::Tier::new(SLOTS, 2, Snapshot(0), alloc).map_err(harness)?,
            |t| t.free(alloc),
        );
        // Each count stub's counter, as the stub counts it down, while its stub is in.
        let mut counters: [Option<u32>; idx(SLOTS)] = [Some(heat.bound()); idx(SLOTS)];
        let mut crossed = BTreeSet::new();
        let mut hot = GuardedVec::new_in(heap);
        let mut effects = GuardedVec::new_in(heap);
        let mut running: GuardedVec<'static, Job> = GuardedVec::default();
        let mut optimized: BTreeMap<SlotId, u32> = BTreeMap::new();
        let mut snapshot = Snapshot(0);
        // Jobs whose optimizer lacked a record, and the records being made.
        let mut lacked = BTreeSet::new();
        let mut blocked = BTreeSet::new();
        let mut makes: GuardedVec<'static, RecordKey> = GuardedVec::default();
        let steps = tape.range(1..200, "steps");
        let mut step = 0;
        while step < steps || !running.is_empty() || !makes.is_empty() {
            step += 1;
            let action = if step < steps { tape.below(6, "action") } else { 2 + 3 * (step % 2) };
            match action {
                0 | 1 => {
                    let slot = SlotId(u32::try_from(tape.below(u64::from(SLOTS), "slot")).map_err(harness)?);
                    let by = u32::try_from(tape.below(30, "calls")).map_err(harness)?;
                    let Some(left) = counters[slot.index()] else { continue };
                    if by < left {
                        counters[slot.index()] = Some(left - by);
                        continue;
                    }
                    // The stub reached zero; another thread's call may fire it again before the
                    // control thread turns it off.
                    crossed.insert(slot);
                    heat.reached(slot, &mut hot).map_err(harness)?;
                    if tape.coin("fired again") {
                        heat.reached(slot, &mut hot).map_err(harness)?;
                    }
                    if !heat.counted(slot) {
                        counters[slot.index()] = None;
                    }
                    give(&mut hot, &mut tier, &mut effects)?;
                }
                2 if !running.is_empty() => {
                    let job = running.remove_shift(tape.index(running.len(), "ended")).ok_or_else(|| harness("invalid simulation queue index"))?;
                    let mut inlined = GuardedVec::new_in(heap);
                    inlined.push(Inlined { instance: InstanceKey(key(99)), code: CodeId(key(98)) });
                    let lacks = [RecordKey(key(60 + u64::from(job.slot.0)))];
                    let ended = if !lacked.contains(&job.slot) && tape.coin("lacks a record") {
                        lacked.insert(job.slot);
                        blocked.insert(job.slot);
                        tier::Ended::Need(&lacks)
                    } else {
                        tier::Ended::Record(Optimized { code: CodeRef(key(500 + u64::from(job.slot.0))), inlined })
                    };
                    let stale = job.snapshot < snapshot;
                    tier.done(job, ended, &mut effects).map_err(harness)?;
                    for effect in &effects {
                        if let tier::Effect::Publish { slot, .. } | tier::Effect::File { slot } = effect {
                            oracle(!stale, || {
                                format!("slot {}'s job of an older snapshot was filed or published", slot.0)
                            })?;
                        }
                    }
                }
                // An event queued before the stub was off, handed over late.
                3 if !crossed.is_empty() => {
                    let late: GuardedVec<'static, SlotId> = crossed.iter().copied().collect();
                    heat.reached(late[tape.index(late.len(), "late")], &mut hot).map_err(harness)?;
                    give(&mut hot, &mut tier, &mut effects)?;
                }
                4 if tape.one_in(8, "a newer snapshot") => {
                    snapshot = Snapshot(snapshot.0 + 1);
                    tier.newer(snapshot).map_err(harness)?;
                }
                5 if !makes.is_empty() => {
                    let made = makes.remove_shift(tape.index(makes.len(), "made")).ok_or_else(|| harness("invalid simulation queue index"))?;
                    tier.made(made, Ok(()), &mut effects).map_err(harness)?;
                }
                _ => continue,
            }
            for effect in effects.drain(..) {
                match effect {
                    tier::Effect::Make { key } => makes.push(key),
                    // Entered again once what it lacked was made: the same job, not a second.
                    tier::Effect::Optimize(job) if blocked.remove(&job.slot) => running.push(job),
                    tier::Effect::Optimize(job) => {
                        let count = optimized.entry(job.slot).or_insert(0);
                        *count += 1;
                        let count = *count;
                        oracle(count == 1, || format!("slot {} was tiered twice", job.slot.0))?;
                        running.push(job);
                    }
                    tier::Effect::File { .. }
                    | tier::Effect::Publish { .. }
                    | tier::Effect::Failed { .. }
                    | tier::Effect::Dropped { .. } => {}
                }
            }
        }
        // Every function the model saw cross the bound was given to the tier; no other was. Under a
        // newer snapshot a queued one may be dropped before it starts, so only the order is held then.
        for slot in 0..SLOTS {
            let slot = SlotId(slot);
            let started = optimized.contains_key(&slot);
            oracle(!started || crossed.contains(&slot), || {
                format!("slot {} was tiered without reaching the bound", slot.0)
            })?;
            oracle(snapshot.0 > 0 || started == crossed.contains(&slot), || {
                format!("slot {} reached the bound and was never tiered", slot.0)
            })?;
        }
        Ok(())
    })
}

/// The invariant: a hot function is queued for optimization exactly once when its heat reaches the threshold, and an optimized record is used only when its inlined callees still match.
#[test]
fn a_hot_function_is_tiered_exactly_once() {
    check(Config::cases(500), |tape| heated(tape, Plant::None));
}

#[test]
fn the_oracle_catches_a_function_queued_twice() {
    control(Config::cases(4000), Plant::None, Plant::HotTwice, "tiered twice", heated);
}

/// An optimizer that inlines every callee it is given, as the identities it was told.
struct InlinesAll;

impl Optimizer for InlinesAll {
    fn optimize<'a>(
        &mut self,
        instance: InstanceKey,
        callees: &[Callee],
    ) -> Result<Made<'a, Optimized<'a>>, Why> using alloc: Alloc<'a> {
        let mut inlined = GuardedVec::with_capacity(callees.len());
        inlined.extend(callees.iter().map(|callee| Inlined { instance: callee.instance, code: callee.code }));
        let mut code = instance.0;
        code[31] = 0xee;
        Ok(Made::Done(Optimized { code: CodeRef(code), inlined }))
    }
}

/// Run one tiers `f`, which calls `g` and `h`; run two loads `f` with `g` and `h` edited or not.
fn reloaded(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let heap = blaze_own::testing::heap().alloc();
    BrandedAlloc::scope(heap, |alloc| {
        let (f, g, h) = (SlotId(0), SlotId(1), SlotId(2));
        let first = [
            Function { instance: instance(f), code: CodeId(key(10)) },
            Function { instance: instance(g), code: CodeId(key(11)) },
            Function { instance: instance(h), code: CodeId(key(12)) },
        ];
        // Run one: f is hot; the optimizer absorbs g and h at their identities of run one.
        let mut tier = LinearGuard::new(
            tier::Tier::new(3, 1, Snapshot(0), alloc).map_err(harness)?,
            |t| t.free(alloc),
        );
        let mut effects = GuardedVec::new_in(heap);
        tier.hot(f, instance(f), &mut effects).map_err(harness)?;
        let Some(tier::Effect::Optimize(job)) = effects.pop() else {
            return Err(Broke::Harness("the tier did not start f".into()));
        };
        let callees = [
            Callee { instance: first[1].instance, code: first[1].code },
            Callee { instance: first[2].instance, code: first[2].code },
        ];
        let optimized = with alloc = heap { InlinesAll.optimize(job.instance, &callees) };
        let ended = match optimized {
            Ok(Made::Done(optimized)) => tier::Ended::Record(optimized),
            Ok(Made::Need(_)) => return Err(Broke::Harness("InlinesAll lacks nothing".into())),
            Err(why) => tier::Ended::Failed(why),
        };
        tier.done(job, ended, &mut effects).map_err(harness)?;
        let record = tier.record(f).ok_or_else(|| Broke::Harness("f was not filed".into()))?;
        oracle(tier.callers_of(first[1].code) == [f], || "the reverse map misses g's caller".into())?;
        // Run two: g, h, both or neither edited.
        let mut second = first;
        let g_edited = tape.coin("g edited");
        let h_edited = tape.coin("h edited");
        if g_edited {
            second[1].code = CodeId(key(21));
        }
        if h_edited {
            second[2].code = CodeId(key(22));
        }
        let config = ParentConfig { workers: 2, compile_bound: Nanos(1 << 40), most_waiters: 8 };
        let mut parent = LinearGuard::new(
            Parent::new(&second, config, alloc).map_err(harness)?,
            |p| p.free(alloc),
        );
        parent.plant = plant;
        let mut out = GuardedVec::new_in(heap);
        parent.start(&[f], &[], Nanos(0), &mut out).map_err(harness)?;
        out.clear();
        let fast = CodeRef(key(700));
        let found = Found {
            fast,
            callees: &[],
            optimized: Some(FoundOptimized { code: record.code, inlined: &record.inlined }),
        };
        parent.looked(f, Some(found), &mut out).map_err(harness)?;
        let published = out.iter().find_map(|effect| {
            let ParentEffect::Publish { slot, tier, code } = effect else { return None };
            (*slot == f).then_some((*tier, *code))
        });
        let stale = g_edited || h_edited;
        let want = if stale { (Tier::Fast, fast) } else { (Tier::Optimized, record.code) };
        oracle(published == Some(want), || {
            format!(
                "f ran {published:?} with g edited {g_edited}, h edited {h_edited}: a stale optimized record used, or a good one not"
            )
        })?;
        oracle(tier::usable(&record.inlined, &*parent).is_ok() != stale, || "usable disagrees".into())
    })
}

#[test]
fn an_optimized_record_with_a_changed_callee_is_not_used() {
    check(Config::cases(64), |tape| reloaded(tape, Plant::None));
}

#[test]
fn the_oracle_catches_an_optimized_record_trusted_unchecked() {
    control(Config::cases(64), Plant::None, Plant::TrustOptimized, "stale optimized", reloaded);
}

#[test]
fn wrong_instance_cannot_publish_and_empty_need_releases_the_worker() {
    let heap = blaze_own::testing::heap().alloc();
    BrandedAlloc::scope(heap, |alloc| {
        let mut tier = LinearGuard::new(
            must_ok(tier::Tier::new(2, 1, Snapshot(0), alloc), "tier"),
            |t| t.free(alloc),
        );
        let mut out = GuardedVec::new_in(heap);
        for slot in [SlotId(0), SlotId(1)] {
            must_ok(tier.hot(slot, instance(slot), &mut out), "hot");
        }
        let Some(tier::Effect::Optimize(job)) = out.pop() else { panic!("missing first job") };
        let wrong = Job { instance: instance(SlotId(1)), ..job };
        let record = Optimized { code: CodeRef(key(1)), inlined: GuardedVec::new_in(heap) };
        assert_eq!(
            tier.done(wrong, tier::Ended::Record(record), &mut out),
            Err(tier::Error::NotRunning { slot: job.slot, snapshot: job.snapshot }),
        );
        assert!(out.is_empty());
        assert_eq!(tier.running(), 1);
        assert_eq!(
            tier.done(job, tier::Ended::Need(&[]), &mut out),
            Err(tier::Error::EmptyNeed { slot: job.slot }),
        );
        assert!(matches!(out.as_slice(), [tier::Effect::Optimize(Job { slot: SlotId(1), .. })]));
    });
}

#[test]
fn shared_needs_and_inlined_bodies_count_each_job_once() {
    let heap = blaze_own::testing::heap().alloc();
    BrandedAlloc::scope(heap, |alloc| {
        let mut tier = LinearGuard::new(
            must_ok(tier::Tier::new(128, 128, Snapshot(0), alloc), "tier"),
            |t| t.free(alloc),
        );
        let mut out = GuardedVec::new_in(heap);
        let a = RecordKey(key(1));
        let b = RecordKey(key(2));
        for n in 0..128 {
            let slot = SlotId(n);
            must_ok(tier.hot(slot, instance(slot), &mut out), "hot");
            let Some(tier::Effect::Optimize(job)) = out.pop() else { panic!("missing job") };
            must_ok(tier.done(job, tier::Ended::Need(&[a, b, a]), &mut out), "block");
        }
        assert_eq!(out.as_slice(), &[tier::Effect::Make { key: a }, tier::Effect::Make { key: b }]);
        out.clear();
        must_ok(tier.made(a, Ok(()), &mut out), "first");
        assert!(out.is_empty());
        must_ok(tier.made(b, Ok(()), &mut out), "second");
        assert_eq!(out.len(), 128);
        let common = Inlined { instance: InstanceKey(key(201)), code: CodeId(key(202)) };
        let other = Inlined { instance: InstanceKey(key(203)), code: CodeId(key(204)) };
        let mut published = GuardedVec::new_in(heap);
        let mut expected = GuardedVec::default();
        for effect in out.drain(..) {
            let tier::Effect::Optimize(job) = effect else { panic!("expected retry") };
            expected.push(job.slot);
            let inlined = GuardedVec::from_slice_in(&[common, other, common], heap);
            let record = Optimized { code: CodeRef(job.instance.0), inlined };
            must_ok(tier.done(job, tier::Ended::Record(record), &mut published), "done");
        }
        assert_eq!(tier.callers_of(common.code), expected.as_slice());
        assert_eq!(tier.callers_of(other.code), expected.as_slice());
    });
}
