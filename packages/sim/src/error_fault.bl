//! Faults for a finite error union. Supply one representative per variant in stable order.
//! Coverage counts slots, so duplicate representatives count separately.
//! Start each replay with fresh coverage for each site.

#![blaze::sans_io]

use crate::board::at;
use crate::tape::Tape;

/// Identifies a fault site across visits in a replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FaultSiteId(pub u32);

impl FaultSiteId {
    /// Use a stable number unique to the site.
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// The site number used to rotate variant slots.
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// How one visit chooses an error. Empty sets never draw.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum UnionFaultSpec {
    /// Leave the site alone without consuming a choice.
    #[default]
    Disabled,
    /// Draw a variant on every visit.
    Always,
    /// Gate a variant draw with [`Tape::chance`]. NaN disables injection.
    Chance(f64),
    /// Inject this slot without drawing. An absent slot yields no fault.
    Forced(usize),
    /// Draw the starting slot once, then cycle in order, skipping saturated slots.
    /// All slots are covered within N visits. A fully saturated set yields no fault.
    Sweep,
}

/// One fault site. The label identifies its choices and reach point on the tape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrorVariantSet<const N: usize, E: Copy> {
    site_id: FaultSiteId,
    label: &'static str,
    variants: [E; N],
}

impl<const N: usize, E: Copy> ErrorVariantSet<N, E> {
    /// Use a distinct label per site when requiring site reachability.
    pub const fn new(site_id: FaultSiteId, label: &'static str, variants: [E; N]) -> Self {
        Self { site_id, label, variants }
    }

    /// Identity used to bind coverage across visits.
    pub fn site_id(&self) -> FaultSiteId {
        self.site_id
    }

    /// Static name used for tape choices and reachability.
    pub fn label(&self) -> &'static str {
        self.label
    }

    /// The first visit binds coverage even if no fault fires. A different site
    /// returns `None` without drawing or changing coverage.
    ///
    /// Record an injection and return its slot and error. After successful recovery,
    /// pass the slot to [`UnionFaultCoverage::record_recovered`]. A harness with typed
    /// per-variant points can also call [`Tape::reach`] with the corresponding point.
    pub fn inject(
        &self,
        tape: &Tape,
        spec: UnionFaultSpec,
        coverage: &mut UnionFaultCoverage<N>,
    ) -> Option<(usize, E)> {
        if !coverage.bind(self.site_id) {
            return None;
        }
        if spec == UnionFaultSpec::Sweep && coverage.counts.iter().all(|c| c.injected == u64::MAX) {
            return None;
        }
        let start = self.draw(tape, spec, coverage.next)?;
        let idx = if spec == UnionFaultSpec::Sweep {
            (start..N).chain(0..start).find(|&idx| coverage.hit_count(idx) < u64::MAX)?
        } else {
            start
        };
        let error = *self.variants.get(idx)?;
        if !coverage.record_injected(idx) {
            return None;
        }
        if spec == UnionFaultSpec::Sweep {
            let next = idx + 1;
            coverage.next = Some(if next == N { 0 } else { next });
        }
        self.record_reach(tape);
        Some((idx, error))
    }

    /// Force one slot without drawing. The driver accounts for coverage after the case ends.
    pub(crate) fn forced_variant(&self, tape: &Tape, slot: usize) -> Option<(usize, E)> {
        let error = *self.variants.get(slot)?;
        self.record_reach(tape);
        Some((slot, error))
    }

    fn draw(&self, tape: &Tape, spec: UnionFaultSpec, next: Option<usize>) -> Option<usize> {
        if N == 0 {
            return None;
        }
        let idx = match spec {
            UnionFaultSpec::Disabled => return None,
            UnionFaultSpec::Always => tape.index(N, self.label),
            UnionFaultSpec::Chance(p) => {
                if p.is_nan() || !tape.chance(p, self.label) {
                    return None;
                }
                tape.index(N, self.label)
            }
            UnionFaultSpec::Forced(idx) => idx,
            UnionFaultSpec::Sweep => match next {
                Some(idx) => idx,
                None => tape.index(N, self.label),
            },
        };
        Some(idx)
    }

    fn record_reach(&self, tape: &Tape) {
        tape.reached(self.label);
    }
}

/// Inject with probability one half, then draw a slot. A calm tape yields no error.
/// The site ID rotates the slot order by `site_id.raw() % N` to decorrelate sites
/// without changing the tape draws. IDs congruent modulo `N` share an order.
/// All calls share the `"union fault"` reach point. For distinct [`Tape::reached`]
/// entries, use [`ErrorVariantSet::new`] with a distinct static label per site.
pub fn inject_union_error<const N: usize, E: Copy>(
    tape: &mut Tape,
    site_id: FaultSiteId,
    variants: [E; N],
) -> Option<E> {
    let set = ErrorVariantSet::new(site_id, "union fault", variants);
    let draw = set.draw(tape, UnionFaultSpec::Chance(0.5), None)?;
    let offset = at(site_id.raw()).checked_rem(N)?;
    // Split at the wrap point so even a very large union cannot overflow.
    let split = N - offset;
    let idx = if draw < split { draw + offset } else { draw - split };
    let error = *set.variants.get(idx)?;
    set.record_reach(tape);
    Some(error)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Counts {
    injected: u64,
    recovered: u64,
}

/// Per-slot counters and sweep position for one [`ErrorVariantSet`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnionFaultCoverage<const N: usize> {
    site_id: Option<FaultSiteId>,
    counts: [Counts; N],
    next: Option<usize>,
}

impl<const N: usize> Default for UnionFaultCoverage<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> UnionFaultCoverage<N> {
    /// No hits yet. The first sweep will choose a starting slot from the tape.
    pub const fn new() -> Self {
        Self { site_id: None, counts: [Counts { injected: 0, recovered: 0 }; N], next: None }
    }

    /// Bound by the first [`ErrorVariantSet::inject`] call. Manual counts leave it unchanged.
    pub fn site_id(&self) -> Option<FaultSiteId> {
        self.site_id
    }

    pub(crate) fn bind(&mut self, site: FaultSiteId) -> bool {
        *self.site_id.get_or_insert(site) == site
    }

    /// Record a manual injection. Returns false if the slot is absent or its count is at `u64::MAX`.
    pub fn record_injected(&mut self, idx: usize) -> bool {
        let Some(counts) = self.counts.get_mut(idx) else { return false };
        let Some(next) = counts.injected.checked_add(1) else { return false };
        counts.injected = next;
        true
    }

    /// Count recoveries in aggregate per variant slot. Returns true and increments the
    /// count only while `recovered < injected`. Absent slots and excess recoveries return false.
    pub fn record_recovered(&mut self, idx: usize) -> bool {
        let Some(counts) = self.counts.get_mut(idx) else { return false };
        if counts.recovered == counts.injected {
            return false;
        }
        counts.recovered += 1;
        true
    }

    /// Recorded injections at this slot. Absent slots return zero.
    pub fn hit_count(&self, idx: usize) -> u64 {
        self.counts.get(idx).map_or(0, |counts| counts.injected)
    }

    /// Confirmed recoveries at this slot. Absent slots return zero.
    pub fn recovered_count(&self, idx: usize) -> u64 {
        self.counts.get(idx).map_or(0, |counts| counts.recovered)
    }

    /// Number of distinct slots injected.
    pub fn covered_count(&self) -> usize {
        self.counts.iter().filter(|counts| counts.injected != 0).count()
    }

    /// Number of slots still untested.
    pub fn missing_count(&self) -> usize {
        N - self.covered_count()
    }

    /// Every slot has been injected at least once, vacuously true for an empty union.
    pub fn is_complete(&self) -> bool {
        self.check_all_covered().is_ok()
    }

    /// Every slot was hit and its recovery count equals its injection count.
    pub fn all_recovered(&self) -> bool {
        self.counts.iter().all(|counts| counts.injected != 0 && counts.injected == counts.recovered)
    }

    /// Return the first slot never injected, or `Ok(())` if every slot was hit.
    pub fn check_all_covered(&self) -> Result<(), usize> {
        match self.counts.iter().position(|counts| counts.injected == 0) {
            Some(idx) => Err(idx),
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_rng::SplitMix64;

    use super::{
        ErrorVariantSet, FaultSiteId, UnionFaultCoverage, UnionFaultSpec, inject_union_error,
    };
    use crate::tape::{Record, Tail, Tape};
    use crate::tests::with_replay_values;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Fault {
        Busy,
        Missing,
        Denied,
    }

    const FAULTS: [Fault; 3] = [Fault::Busy, Fault::Missing, Fault::Denied];

    fn sweep(tape: &Tape) -> ([Fault; 3], Record) {
        let set = ErrorVariantSet::new(FaultSiteId(7), "open", FAULTS);
        let mut coverage = UnionFaultCoverage::new();
        let mut seen = [Fault::Busy; 3];
        for slot in &mut seen {
            let Some((idx, fault)) = set.inject(tape, UnionFaultSpec::Sweep, &mut coverage) else {
                panic!("sweep skipped a variant");
            };
            assert_eq!(FAULTS.get(idx), Some(&fault));
            assert_eq!(coverage.hit_count(idx), 1);
            *slot = fault;
            assert!(coverage.record_recovered(idx));
        }
        assert_eq!(coverage.check_all_covered(), Ok(()));
        assert!(coverage.all_recovered());
        let mut record = Record::new();
        tape.finish(&mut record);
        assert_eq!(record.choices.len(), 1);
        assert_eq!(record.reached, ["open"]);
        assert!(record.notes.is_empty());
        (seen, record)
    }

    #[test]
    fn sweep_replays_from_seed_and_recorded_choices() {
        let seeded = || Tape::new(&[], Tail::Seeded(SplitMix64::new(42)), Tape::MOST_CHOICES);
        let first = sweep(&seeded());
        assert_eq!(sweep(&seeded()), first);
        with_replay_values(&first.1, |values| {
            assert_eq!(sweep(&Tape::replay(values)), first);
        });
        assert_eq!(sweep(&Tape::replay(&[2])).0, [Fault::Denied, Fault::Busy, Fault::Missing]);
    }

    #[test]
    fn empty_union_draws_nothing() {
        let mut tape = Tape::calm();
        assert_eq!(inject_union_error::<0, Fault>(&mut tape, FaultSiteId(7), []), None);
        let empty = ErrorVariantSet::<0, Fault>::new(FaultSiteId(7), "open", []);
        let mut coverage = UnionFaultCoverage::new();
        assert_eq!(empty.inject(&tape, UnionFaultSpec::Sweep, &mut coverage), None);
        assert_eq!(coverage.check_all_covered(), Ok(()));
        assert!(coverage.is_complete());
        assert_eq!(coverage.missing_count(), 0);
        let mut record = Record::new();
        tape.finish(&mut record);
        assert!(record.choices.is_empty());
    }

    #[test]
    fn sweep_skips_saturated_slots_and_wraps_without_redrawing() {
        let set = ErrorVariantSet::new(FaultSiteId(7), "open", FAULTS);
        let tape = Tape::replay(&[0]);
        let mut coverage = UnionFaultCoverage::new();
        coverage.counts[0].injected = u64::MAX;
        assert_eq!(set.inject(&tape, UnionFaultSpec::Forced(0), &mut coverage), None);
        assert_eq!(coverage.next, None);
        for hits in 1..=2 {
            assert_eq!(
                set.inject(&tape, UnionFaultSpec::Sweep, &mut coverage),
                Some((1, Fault::Missing))
            );
            assert_eq!(coverage.hit_count(0), u64::MAX);
            assert_eq!(coverage.hit_count(1), hits);
            assert_eq!(coverage.next, Some(2));
            coverage.counts[2].injected = u64::MAX;
        }
        let mut record = Record::new();
        tape.finish(&mut record);
        assert_eq!(record.choices.len(), 1);
        assert_eq!(record.reached, ["open"]);
        assert!(record.notes.is_empty());
    }

    #[test]
    fn fully_saturated_sweep_preserves_cursor_and_reports_nothing() {
        let set = ErrorVariantSet::new(FaultSiteId(7), "open", FAULTS);
        for next in [None, Some(2)] {
            let tape = Tape::replay(&[1]);
            let mut coverage = UnionFaultCoverage::new();
            for counts in &mut coverage.counts {
                counts.injected = u64::MAX;
            }
            coverage.next = next;
            assert_eq!(set.inject(&tape, UnionFaultSpec::Sweep, &mut coverage), None);
            assert_eq!(coverage.next, next);
            let mut record = Record::new();
            tape.finish(&mut record);
            assert!(record.choices.is_empty());
            assert!(record.reached.is_empty());
            assert!(record.notes.is_empty());
        }
    }

    #[test]
    fn coverage_distinguishes_hits_from_recoveries() {
        let mut coverage = UnionFaultCoverage::<3>::new();
        assert!(!coverage.record_injected(3));
        assert!(!coverage.record_recovered(0));
        for idx in 0..3 {
            assert!(!coverage.is_complete());
            assert_eq!(coverage.check_all_covered(), Err(idx));
            assert_eq!(coverage.covered_count(), idx);
            assert_eq!(coverage.missing_count(), 3 - idx);
            assert!(coverage.record_injected(idx));
            assert!(coverage.record_recovered(idx));
        }
        assert!(coverage.is_complete());
        assert!(coverage.record_injected(1));
        assert_eq!(coverage.covered_count(), 3);
        assert_eq!(coverage.hit_count(1), 2);
        assert_eq!(coverage.recovered_count(1), 1);
        assert!(!coverage.all_recovered());
        assert!(coverage.record_recovered(1));
        assert!(!coverage.record_recovered(1));
        assert!(coverage.all_recovered());
    }

    #[test]
    fn modes_consume_only_their_own_choices() {
        let set = ErrorVariantSet::new(FaultSiteId(7), "open", FAULTS);
        let tape = Tape::replay(&[2, 0, 1, 1]);
        let mut coverage = UnionFaultCoverage::new();
        let mut inject = |spec| set.inject(&tape, spec, &mut coverage);
        assert_eq!(inject(UnionFaultSpec::Disabled), None);
        assert_eq!(inject(UnionFaultSpec::Chance(0.0)), None);
        assert_eq!(inject(UnionFaultSpec::Chance(f64::NAN)), None);
        assert_eq!(inject(UnionFaultSpec::Forced(3)), None);
        assert_eq!(inject(UnionFaultSpec::Forced(0)), Some((0, Fault::Busy)));
        assert_eq!(inject(UnionFaultSpec::Always), Some((2, Fault::Denied)));
        assert_eq!(inject(UnionFaultSpec::Chance(0.25)), None);
        assert_eq!(inject(UnionFaultSpec::Chance(0.25)), Some((1, Fault::Missing)));
        assert_eq!(inject(UnionFaultSpec::Chance(1.0)), Some((0, Fault::Busy)));
        assert_eq!(coverage.check_all_covered(), Ok(()));

        assert_eq!(inject_union_error(&mut Tape::calm(), FaultSiteId(7), FAULTS), None);
    }

    #[test]
    fn coverage_rejects_another_site_before_drawing() {
        let first = ErrorVariantSet::new(FaultSiteId(7), "open", FAULTS);
        let other = ErrorVariantSet::new(FaultSiteId(8), "open", FAULTS);
        let tape = Tape::replay(&[2]);
        let mut coverage = UnionFaultCoverage::new();
        assert_eq!(coverage.site_id(), None);
        assert_eq!(first.label(), other.label());
        assert_eq!(first.inject(&tape, UnionFaultSpec::Disabled, &mut coverage), None);
        assert_eq!(coverage.site_id(), Some(first.site_id()));
        let before = coverage.clone();
        assert_eq!(other.inject(&tape, UnionFaultSpec::Always, &mut coverage), None);
        assert_eq!(coverage, before);
        assert_eq!(
            first.inject(&tape, UnionFaultSpec::Sweep, &mut coverage),
            Some((2, Fault::Denied))
        );
        let mut record = Record::new();
        tape.finish(&mut record);
        assert_eq!(record.choices.len(), 1);
        assert_eq!(record.reached, ["open"]);
    }

    #[test]
    fn site_rotation_preserves_replay_choices() {
        for (raw, expected) in [(6, Fault::Denied), (7, Fault::Busy), (8, Fault::Missing)] {
            let site_id = FaultSiteId::new(raw);
            let mut tape = Tape::replay(&[1, 2]);
            assert_eq!(inject_union_error(&mut tape, site_id, FAULTS), Some(expected));
            let mut record = Record::new();
            tape.finish(&mut record);
            assert_eq!(record.reached, ["union fault"]);
            with_replay_values(&record, |values| assert_eq!(values, &[1, 2]));
        }
    }
}
