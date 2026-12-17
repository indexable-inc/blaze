//! [`Tests`] against tests recorded and recorded again with other entered sets; the oracle is a
//! naive scan of each test's last record. And [`entered`] against a naive read of the bitmaps.

use std::collections::{BTreeMap, BTreeSet};

use blaze_own::cap::Vec as CapVec;
use blaze_own::{DropWith, LinearGuard};
use blaze_sim::{Broke, Config, Tape, check, control};

use super::{key, oracle};
use crate::guarded::GuardedVec;
use crate::suite::{Tests, Verdict, entered};
use crate::{CodeId, Plant, SlotId, TestId};

const TESTS: u64 = 6;
const BODIES: u64 = 8;

fn body(n: u64) -> CodeId {
    CodeId(key(n))
}

fn run(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut tests = Tests::new();
        tests.plant = plant;
        let mut model: BTreeMap<TestId, BTreeSet<CodeId>> = BTreeMap::new();
        let mut known: BTreeSet<TestId> = BTreeSet::new();
        let steps = tape.range(1..60, "steps");
        for _ in 0..steps {
            let test = TestId(key(100 + tape.below(TESTS, "test")));
            match tape.below(3, "action") {
                0 => {
                    tests.declare(test);
                    known.insert(test);
                }
                1 => {
                    let set: BTreeSet<CodeId> =
                        (0..BODIES).filter(|_| tape.coin("entered")).map(body).collect();
                    let list: GuardedVec<'static, CodeId> = set.iter().copied().collect();
                    let verdict = if tape.coin("failed") { Verdict::Failed } else { Verdict::Passed };
                    tests.record(test, verdict, &list);
                    known.insert(test);
                    model.insert(test, set);
                }
                _ => {
                    let changed: GuardedVec<'static, CodeId> =
                        (0..BODIES).filter(|_| tape.one_in(3, "changed")).map(body).collect();
                    let mut got = LinearGuard::new(CapVec::new(), |ids: CapVec<TestId>| ids.drop_with(alloc));
                    tests.affected(&changed, &mut got);
                    let want: GuardedVec<'static, TestId> = known
                        .iter()
                        .filter(|test| match model.get(*test) {
                            None => true,
                            Some(set) => changed.iter().any(|id| set.contains(id)),
                        })
                        .copied()
                        .collect();
                    oracle(got.as_slice() == want.as_slice(), || {
                        format!("affected gave {} tests where a scan gives {}", got.len(), want.len())
                    })?;
                }
            }
        }
        Ok(())
    }
}

/// The refinement: `Tests::affected` equals a naive scan of each test's latest entered-body record without keeping stale postings from earlier records.
#[test]
fn affected_is_exactly_the_tests_that_entered_a_changed_body() {
    check(Config::cases(500), |tape| run(tape, Plant::None));
}

#[test]
fn reverse_declarations_and_replacements_keep_only_unrecorded_and_changed_tests() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut tests = Tests::new();
        let id = |n: u8| TestId([n; 32]);
        for n in (0..=255u8).rev() {
            tests.declare(id(n));
            if n != 5 {
                tests.record(id(n), Verdict::Failed, &[body(1)]);
                if n != 17 {
                    tests.record(id(n), Verdict::Passed, &[body(2)]);
                }
            }
            tests.declare(id(n));
        }
        assert_eq!(tests.verdict(id(5)), None);
        assert_eq!(tests.verdict(id(17)), Some(Verdict::Failed));
        assert_eq!(tests.verdict(id(22)), Some(Verdict::Passed));
        let mut got = LinearGuard::new(CapVec::new(), |ids: CapVec<TestId>| ids.drop_with(alloc));
        got.push(id(99));
        tests.affected(&[body(1), body(1)], &mut got);
        assert_eq!(got.as_slice(), &[id(99), id(5), id(17)]);
        tests.record(id(5), Verdict::Passed, &[]);
        tests.affected(&[], &mut got);
        assert_eq!(got.len(), 3);
    }
}

#[test]
fn the_oracle_catches_postings_kept_from_an_old_record() {
    control(Config::cases(4000), Plant::None, Plant::StalePostings, "affected gave", run);
}

#[test]
fn entered_reads_the_bitmaps_and_what_optimized_bodies_inlined() {
    check(Config::cases(300), |tape| {
        let slots = 6usize;
        // Two threads of one test, a bitmap each; the driver hands over every byte set.
        let bitmaps: GuardedVec<'static, GuardedVec<'static, u8>> =
            (0..2).map(|_| (0..slots).map(|_| u8::from(tape.coin("marked"))).collect()).collect();
        let marked: GuardedVec<'static, SlotId> = bitmaps
            .iter()
            .flat_map(|bitmap| (0u32..).zip(bitmap).filter_map(|(at, &bit)| (bit != 0).then_some(SlotId(at))))
            .collect();
        let ids: GuardedVec<'static, CodeId> = (0..blaze_own::blaze_int::Cast::<usize, u64>::widen(slots)).map(|n| body(n % 4)).collect();
        let inlined: GuardedVec<'static, GuardedVec<'static, CodeId>> = (0..slots)
            .map(|_| (0..BODIES).filter(|_| tape.one_in(4, "inlined")).map(body).collect())
            .collect();
        let alloc = blaze_own::testing::heap().alloc();
        let mut got = LinearGuard::new(CapVec::new(), |ids: CapVec<CodeId>| ids.drop_with(alloc));
        with alloc = alloc { entered(&marked, &ids, |slot: SlotId| inlined[slot.index()].as_slice(), &mut got); }
        let mut want = BTreeSet::new();
        for at in 0..slots {
            if bitmaps.iter().any(|bitmap| bitmap[at] != 0) {
                want.insert(ids[at]);
                want.extend(inlined[at].iter().copied());
            }
        }
        let want: GuardedVec<'static, CodeId> = want.into_iter().collect();
        oracle(got.as_slice() == want.as_slice(), || format!("entered gave {:?}, wanted {want:?}", got.as_slice()))
    });
}

#[test]
fn threads_marking_the_same_slot_expand_its_inlined_bodies_once() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut got = LinearGuard::new(CapVec::new(), |ids: CapVec<CodeId>| ids.drop_with(alloc));
    let calls = core::cell::Cell::new(0);
    let inlined = [body(1), body(2)];
    with alloc = alloc {
        entered(&[SlotId(0); 128], &[body(0)], |_| {
            calls.set(calls.get() + 1);
            inlined.as_slice()
        }, &mut got);
    }
    assert_eq!(calls.get(), 1);
    assert_eq!(got.as_slice(), &[body(0), body(1), body(2)]);
}
