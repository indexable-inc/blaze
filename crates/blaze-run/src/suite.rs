//! [`Tests`]: what each test entered, and which tests an edit affects.
//!
//! A test run is a program run whose entry calls each test. Nothing in a function's code marks
//! it: while tests run, each slot word is a mark stub ([`crate::Watch::MARK`]), which stores 1 to
//! the slot's byte in the calling thread's bitmap and jumps through the body word. At a test's
//! end the control thread reads the bytes set in the bitmaps of the test's threads (its worker
//! and the threads it started) and clears them; [`entered`] takes those slots and adds, for each
//! optimized body among them, what the optimizer inlined into it, since an inlined callee is
//! never called through its own slot. Each test's record lists the code identities it entered
//! (blaze-keyed's `TestRun`, whose asks they are), and [`Tests`] keeps the postings from each
//! identity to the tests that entered it, so [`Tests::affected`] is one lookup per changed
//! identity, never a scan of the tests.

#![blaze::sans_io]

use blaze_hash::{FixedState, Map, MapOpts, OrderSet, OrderSetOpts, Set, SetOpts};
use blaze_own::cap::Vec;
use blaze_own::Alloc;

use crate::guarded::{GuardedVec, guard};

#[cfg(test)]
use crate::Plant;
use crate::{CodeId, SlotId, TestId, TestSignatureFacts, UnifiedDispatch, UnifiedTestKind};

/// The code identities a test entered: `marked` is each slot whose byte is set in a bitmap of
/// the test's threads (in any order, a slot as often as threads marked it), `ids[slot]` is the
/// slot's body's identity, and `inlined(slot)` lists the identities the optimizer inlined into
/// the slot's optimized body (empty for fast code). Pushed to `out` sorted, each once.
pub fn entered<'a>(
    marked: &[SlotId],
    ids: &[CodeId],
    inlined: impl Fn(SlotId) -> &'a [CodeId],
    out: &mut Vec<CodeId>,
) using alloc: Alloc<'_> {
    let first = out.len();
    // Expand each inlining list once, even when all threads entered the same slot.
    let mut seen = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    for slot in marked {
        if !seen.insert(*slot) {
            continue;
        }
        if let Some(id) = ids.get(slot.index()) {
            out.push(*id);
        }
        out.extend_from_slice(inlined(*slot));
    }
    sort_tail(out, first);
}

/// Sorts what `out` holds from `first` on, and keeps each value once.
fn sort_tail<T: Ord + Copy>(out: &mut Vec<T>, first: usize) {
    let Some(tail) = out.as_mut_slice().get_mut(first..) else { return };
    tail.sort_unstable();
    let mut kept = 0;
    let mut previous = None;
    let mut at = 0;
    while let Some(&item) = tail.get(at) {
        if previous != Some(item) {
            tail.swap(kept, at);
            previous = Some(item);
            kept += 1;
        }
        at += 1;
    }
    out.truncate(first + kept);
}

/// A test's last outcome.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    Passed,
    Failed,
}

/// One suite's index. See the module's documentation.
pub struct Tests<'a> {
    /// Each known test is in exactly one of these. Dense iteration visits only unrecorded
    /// tests even after a large suite has run all but one test.
    unrecorded: OrderSet<TestId, FixedState, Alloc<'a>>,
    recorded: Map<TestId, (Verdict, GuardedVec<'a, CodeId>), FixedState, Alloc<'a>>,
    /// From each identity to the unique tests that entered it. Hashed: every record adds a
    /// posting for each body it entered, thousands in no order, which a sorted vector would shift for.
    postings: Map<CodeId, OrderSet<TestId, FixedState, Alloc<'a>>, FixedState, Alloc<'a>>,
    dispatches: Map<TestId, UnifiedDispatch, FixedState, Alloc<'a>>,
    #[cfg(test)]
    pub(crate) plant: Plant,
}

impl<'a> Tests<'a> {
    pub fn new() -> Self using alloc: Alloc<'a> {
        Tests {
            unrecorded: OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None }),
            recorded: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            postings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            dispatches: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            #[cfg(test)]
            plant: Plant::None,
        }
    }

    /// The suite has `test` (its entry lists it).
    pub fn declare(&mut self, test: TestId) {
        if !self.dispatches.contains_key(&test) {
            self.declare_unified(UnifiedDispatch::from_facts(test, TestSignatureFacts::UNIT));
        }
    }

    /// A record is valid only for the dispatch that produced it.
    pub fn declare_unified(&mut self, dispatch: UnifiedDispatch) {
        let test = dispatch.test();
        let prior = self.dispatches.insert(test, dispatch);
        if let Some(previous) = prior {
            if previous == dispatch {
                return;
            }
            if let Some((_, entered)) = self.recorded.remove(&test) {
                self.remove_postings(test, &entered);
            }
        }
        self.unrecorded.insert(test);
    }

    fn remove_postings(&mut self, test: TestId, entered: &[CodeId]) {
        for id in entered {
            if let Some(tests) = self.postings.get_mut(id) {
                tests.swap_remove(&test);
                if tests.is_empty() {
                    self.postings.remove(id);
                }
            }
        }
    }

    pub fn dispatch_of(&self, test: TestId) -> Option<UnifiedDispatch> {
        self.dispatches.get(&test).copied()
    }

    pub fn kind_of(&self, test: TestId) -> Option<UnifiedTestKind> {
        self.dispatch_of(test).map(|dispatch| dispatch.kind())
    }

    /// Append all affected tests in the same order as [`Self::affected`].
    pub fn affected_dispatches(
        &self,
        changed: &[CodeId],
        out: &mut Vec<UnifiedDispatch>,
    ) using alloc: Alloc<'_> {
        let mut ids = guard(Vec::new(), alloc);
        self.affected(changed, &mut ids.0);
        for &test in ids.0.as_slice() {
            if let Some(dispatch) = self.dispatch_of(test) {
                out.push(dispatch);
            }
        }
    }

    /// Ignore completions whose dispatch no longer matches the suite declaration.
    pub fn record_unified(
        &mut self,
        dispatch: UnifiedDispatch,
        verdict: Verdict,
        entered: &[CodeId],
    ) -> bool {
        if self.dispatches.get(&dispatch.test()) != Some(&dispatch) {
            return false;
        }
        self.record_verified(dispatch.test(), verdict, entered);
        true
    }

    /// Replace the record for an undeclared or default-unit test. Other policies require
    /// [`Self::record_unified`]. Supply `entered` in sorted order, each body once.
    pub fn record(
        &mut self,
        test: TestId,
        verdict: Verdict,
        entered: &[CodeId],
    ) {
        if let Some(current) = self.dispatches.get(&test)
            && *current != UnifiedDispatch::from_facts(test, TestSignatureFacts::UNIT)
        {
            return;
        }
        self.record_verified(test, verdict, entered);
    }

    fn record_verified(&mut self, test: TestId, verdict: Verdict, entered: &[CodeId]) {
        let alloc = *self.recorded.allocator();
        let kept = GuardedVec::from_slice_in(entered, alloc);
        // A record may be the first mention of this test.
        self.declare(test);
        self.unrecorded.swap_remove(&test);
        let old = self.recorded.insert(test, (verdict, kept));
        #[cfg(test)]
        let stale_postings = self.plant == Plant::StalePostings;
        #[cfg(not(test))]
        let stale_postings = false;
        if let Some((_, old)) = old.filter(|_| !stale_postings) {
            self.remove_postings(test, &old);
        }
        for id in entered {
            self.postings.entry(*id).or_insert_with(|| {
                OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None })
            }).insert(test);
        }
    }

    pub fn verdict(&self, test: TestId) -> Option<Verdict> {
        self.recorded.get(&test).map(|(verdict, _)| *verdict)
    }

    /// The tests an edit that changed the bodies `changed` must run again, sorted: each that
    /// entered one of them, and each that has no record yet.
    pub fn affected(&self, changed: &[CodeId], out: &mut Vec<TestId>) using alloc: Alloc<'_> {
        let first = out.len();
        let mut seen = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
        for id in changed {
            if changed.len() > 1 && !seen.insert(*id) {
                continue;
            }
            if let Some(tests) = self.postings.get(id) {
                for &test in tests.iter() {
                    out.push(test);
                }
            }
        }
        for &test in self.unrecorded.iter() {
            out.push(test);
        }
        sort_tail(out, first);
    }
}
