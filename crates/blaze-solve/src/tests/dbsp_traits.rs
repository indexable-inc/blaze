//! Unit tests, Rule 23 causal work checks, and `blaze-sim` oracle-parity DST for
//! [`crate::dbsp_traits`].

use blaze_own::Int as _;
use core::fmt;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use blaze_own::DropWith;
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::dbsp_traits::{
    CoherenceConflict, DeltaReport, DirtyAnswer, GoalKey, ImplDelta, ImplEntry, ImplId,
    IncrementalTraitSolver, SelfHeadKey, SolveOutcome, SuperTraitDelta, SuperTraitEdge,
    TraitDbspError, TraitDbspPlant, TraitId, TraitMeta, ZSet, bilinear_join, zset_join,
};
use crate::eval::Answer;
use crate::facts::{ImplFlags, ImplPolarity, TraitFlags};
use crate::guarded::guard;
use crate::term::{Certainty, Def, FloatTy, IntTy, Shape, UintTy};

#[derive(Debug)]
enum Invariant {
    StaleSuperTraitGoal { goal: GoalKey, got: SolveOutcome, want: SolveOutcome },
    GoalMismatch { step: usize, goal: GoalKey, got: SolveOutcome, want: SolveOutcome },
    ConflictMismatch { step: usize, got: Vec<CoherenceConflict>, want: Vec<CoherenceConflict> },
    Other(String),
}

impl fmt::Display for Invariant {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StaleSuperTraitGoal { goal, got, want } => write!(
                out,
                "stale cached goal after supertrait delta for {goal:?}: got {got:?}, want {want:?}"
            ),
            Self::GoalMismatch { step, goal, got, want } => {
                write!(out, "step {step}: goal {goal:?} mismatch: got {got:?}, want {want:?}")
            }
            Self::ConflictMismatch { step, got, want } => {
                write!(out, "step {step}: coherence conflicts mismatch: got {got:?}, want {want:?}")
            }
            Self::Other(msg) => out.write_str(msg),
        }
    }
}

type Broke = Broken<Invariant>;

impl blaze_sim::Plants for TraitDbspPlant {}

blaze_sim::plants! {
    impl TraitDbspPlant breaks Invariant {
        None,
        SkipSuperTraitDelta => Invariant::StaleSuperTraitGoal { .. },
    }
}

fn harness(err: impl fmt::Debug) -> Broke {
    Broke::Harness(format!("{err:?}"))
}

fn oracle(ok: bool, msg: impl FnOnce() -> String) -> Result<(), Broke> {
    if ok { Ok(()) } else { Err(Broke::Oracle(Invariant::Other(msg()))) }
}

const fn tr(n: u128) -> TraitId {
    Def(1_000 + n)
}

const fn imp(n: u128) -> ImplId {
    Def(10_000 + n)
}

const fn adt_head(n: u128) -> SelfHeadKey {
    SelfHeadKey(Shape::Adt(Def(100_000 + n)))
}

/// Independent ground-truth reference solver (from-scratch brute-force evaluation).
#[derive(Default)]
struct ReferenceWorld {
    impl_weights: BTreeMap<ImplEntry, i32>,
    super_weights: BTreeMap<SuperTraitEdge, i32>,
    trait_meta: BTreeMap<TraitId, TraitMeta>,
}

impl ReferenceWorld {
    fn trait_meta(&self, trait_id: TraitId) -> TraitMeta {
        self.trait_meta
            .get(&trait_id)
            .copied()
            .unwrap_or_else(|| TraitMeta::new(trait_id, TraitFlags(0)))
    }

    fn active_impls(&self) -> Vec<ImplEntry> {
        self.impl_weights
            .iter()
            .filter_map(|(&entry, &w)| (w > 0).then_some(entry))
            .collect()
    }

    fn active_supers(&self) -> Vec<SuperTraitEdge> {
        self.super_weights
            .iter()
            .filter_map(|(&edge, &w)| (w > 0).then_some(edge))
            .collect()
    }

    fn transitive_supers(&self, root: TraitId) -> BTreeSet<TraitId> {
        let edges = self.active_supers();
        let mut visited = BTreeSet::new();
        let mut stack = vec![root];
        visited.insert(root);
        while let Some(cur) = stack.pop() {
            for &edge in &edges {
                if edge.sub_trait == cur && visited.insert(edge.super_trait) {
                    stack.push(edge.super_trait);
                }
            }
        }
        visited.remove(&root);
        visited
    }

    fn is_trait_coherent(&self, trait_id: TraitId) -> bool {
        let root = self.trait_meta(trait_id);
        if root.flags.has(TraitFlags::COHERENT) || root.flags.has(TraitFlags::AUTO)
            || root.intrinsic_inherited || root.intrinsic_root_only
        {
            return true;
        }
        self.transitive_supers(trait_id).into_iter().any(|sup| {
            let meta = self.trait_meta(sup);
            meta.flags.has(TraitFlags::COHERENT) || meta.flags.has(TraitFlags::AUTO)
                || meta.intrinsic_inherited
        })
    }

    fn head_matches_query(impl_head: SelfHeadKey, query: SelfHeadKey) -> bool {
        if impl_head == SelfHeadKey::BLANKET {
            return true;
        }
        if query.0 == Shape::AnyInt {
            matches!(impl_head.0, Shape::Int(_) | Shape::Uint(_))
        } else if query.0 == Shape::AnyFloat {
            matches!(impl_head.0, Shape::Float(_))
        } else {
            impl_head == query
        }
    }

    fn heads_overlap(a: SelfHeadKey, b: SelfHeadKey) -> bool {
        a == b || a == SelfHeadKey::BLANKET || b == SelfHeadKey::BLANKET
    }

    /// Independent pairwise coherence specification (does NOT call production classifier).
    fn independent_pair_conflict(
        a: ImplEntry,
        b: ImplEntry,
        is_marker: bool,
        trait_is_coherent: bool,
    ) -> Option<CoherenceConflict> {
        if a.polarity == ImplPolarity::Reservation || b.polarity == ImplPolarity::Reservation {
            return None;
        }
        let (impl_a, impl_b) = if a.impl_id.0 <= b.impl_id.0 {
            (a.impl_id, b.impl_id)
        } else {
            (b.impl_id, a.impl_id)
        };
        if a.polarity != b.polarity {
            return Some(CoherenceConflict::PolarityConflict {
                trait_id: a.trait_id,
                impl_a,
                impl_b,
            });
        }
        let either_scoped = a.flags.has(ImplFlags::SCOPED) || b.flags.has(ImplFlags::SCOPED);
        if either_scoped && !trait_is_coherent {
            return None;
        }
        if is_marker {
            return None;
        }
        Some(CoherenceConflict::OverlappingImpls {
            trait_id: a.trait_id,
            impl_a,
            impl_b,
        })
    }

    fn local_match(&self, trait_id: TraitId, query: SelfHeadKey) -> RefLocal {
        let is_marker = self.trait_meta(trait_id).flags.has(TraitFlags::MARKER);
        let mut pos = Vec::new();
        let mut neg = Vec::new();
        for entry in self.active_impls() {
            if entry.trait_id != trait_id {
                continue;
            }
            if entry.flags.has(ImplFlags::SCOPED) || entry.polarity == ImplPolarity::Reservation {
                continue;
            }
            if !Self::head_matches_query(entry.self_head, query) {
                continue;
            }
            match entry.polarity {
                ImplPolarity::Positive => pos.push(entry.impl_id),
                ImplPolarity::Negative => neg.push(entry.impl_id),
                ImplPolarity::Reservation => {}
            }
        }
        pos.sort_unstable();
        neg.sort_unstable();
        match (pos.len(), neg.len()) {
            (0, 0) => RefLocal::None,
            (0, _) => RefLocal::Negative(neg[0]),
            (1, 0) => RefLocal::Unique(pos[0]),
            (_, 0) if is_marker => RefLocal::Unique(pos[0]),
            _ => RefLocal::Ambiguous,
        }
    }

    fn solve_goal(&self, goal: GoalKey) -> SolveOutcome {
        let primary_impl = match self.local_match(goal.trait_id, goal.self_head) {
            RefLocal::None => return SolveOutcome::Unsatisfied,
            RefLocal::Negative(impl_id) => return SolveOutcome::Negative { impl_id },
            RefLocal::Ambiguous => return SolveOutcome::Ambiguous,
            RefLocal::Unique(impl_id) => impl_id,
        };
        let mut saw_ambiguous = false;
        for sup in self.transitive_supers(goal.trait_id) {
            match self.local_match(sup, goal.self_head) {
                RefLocal::Unique(_) => {}
                RefLocal::None | RefLocal::Negative(_) => {
                    return SolveOutcome::MissingSuperTrait {
                        impl_id: primary_impl,
                        missing_super: sup,
                    };
                }
                RefLocal::Ambiguous => saw_ambiguous = true,
            }
        }
        if saw_ambiguous {
            SolveOutcome::Ambiguous
        } else {
            SolveOutcome::Proven { impl_id: primary_impl }
        }
    }

    fn conflicts(&self) -> Vec<CoherenceConflict> {
        let active = self.active_impls();
        let mut out = BTreeSet::new();
        for &a in &active {
            let coherent = self.is_trait_coherent(a.trait_id);
            if a.flags.has(ImplFlags::SCOPED) && coherent {
                out.insert(CoherenceConflict::ScopedCoherentTrait {
                    trait_id: a.trait_id,
                    impl_id: a.impl_id,
                });
            }
        }
        for (i, &a) in active.iter().enumerate() {
            for &b in &active[i + 1..] {
                if a.trait_id != b.trait_id || !Self::heads_overlap(a.self_head, b.self_head) {
                    continue;
                }
                let is_marker = self.trait_meta(a.trait_id).flags.has(TraitFlags::MARKER);
                let coherent = self.is_trait_coherent(a.trait_id);
                if let Some(conflict) = Self::independent_pair_conflict(a, b, is_marker, coherent) {
                    out.insert(conflict);
                }
            }
        }
        out.into_iter().collect()
    }

    fn apply_impl_changes(&mut self, changes: &[(ImplEntry, i32)]) {
        for &(entry, w) in changes {
            let next = self.impl_weights.get(&entry).copied().unwrap_or(0) + w;
            if next == 0 {
                self.impl_weights.remove(&entry);
            } else {
                self.impl_weights.insert(entry, next);
            }
        }
    }

    fn apply_super_changes(&mut self, changes: &[(SuperTraitEdge, i32)]) {
        for &(edge, w) in changes {
            let next = self.super_weights.get(&edge).copied().unwrap_or(0) + w;
            if next == 0 {
                self.super_weights.remove(&edge);
            } else {
                self.super_weights.insert(edge, next);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefLocal {
    None,
    Unique(ImplId),
    Negative(ImplId),
    Ambiguous,
}

#[test]
fn zset_algebra_identities_and_bilinear_join() {
    check(Config::cases(32), |t: &Tape| {
        let alloc = blaze_own::testing::heap().alloc();
        let mut a_raw = Vec::new();
        let mut da_raw = Vec::new();
        let mut b_raw = Vec::new();
        let mut db_raw = Vec::new();
        let n = 1 + t.index(8, "len");
        for _ in 0..n {
            let ka = t.below(5, "ka").truncate_to::<u32>();
            let kb = t.below(5, "kb").truncate_to::<u32>();
            a_raw.push((ka, t.below(7, "wa").truncate_to::<i32>() - 3));
            da_raw.push((ka, t.below(7, "dwa").truncate_to::<i32>() - 3));
            b_raw.push((kb, t.below(7, "wb").truncate_to::<i32>() - 3));
            db_raw.push((kb, t.below(7, "dwb").truncate_to::<i32>() - 3));
        }

        with alloc = alloc {
            let a = guard(ZSet::from_entries(a_raw).map_err(harness)?, alloc);
            let da = guard(ZSet::from_entries(da_raw).map_err(harness)?, alloc);
            let b = guard(ZSet::from_entries(b_raw).map_err(harness)?, alloc);
            let db = guard(ZSet::from_entries(db_raw).map_err(harness)?, alloc);

            // Invariant: strictly sorted with nonzero weights.
            for z in [&a.0, &da.0, &b.0, &db.0] {
                for w in z.as_slice().windows(2) {
                    oracle(w[0].0 < w[1].0, || format!("ZSet not strictly sorted: {z:?}"))?;
                }
                for &(k, weight) in z.as_slice() {
                    oracle(weight != 0 && z.weight(&k) == weight, || {
                        format!("ZSet weight lookup mismatch for {k}")
                    })?;
                }
            }

            // A + (-A) == 0
            let neg_a = guard(a.0.negate().map_err(harness)?, alloc);
            let zero = guard(a.0.add(&neg_a.0).map_err(harness)?, alloc);
            oracle(zero.0.is_empty(), || format!("A + (-A) was non-empty: {:?}", zero.0))?;

            // D(I(A, ΔA)) == ΔA
            let mut a_next = guard(a.0.clone_in(), alloc);
            a_next.0.integrate(&da.0).map_err(harness)?;
            let diff = guard(ZSet::differentiate(&a.0, &a_next.0).map_err(harness)?, alloc);
            oracle(diff.0 == da.0, || {
                format!("D(I(A, dA)) != dA: got {:?}, want {:?}", diff.0, da.0)
            })?;

            // Exact `distinct` semantics: weight > 0 -> 1, weight <= 0 -> dropped.
            let dist1 = guard(a.0.distinct(), alloc);
            let want_dist: Vec<_> =
                a.0.as_slice().iter().filter(|&&(_, w)| w > 0).map(|&(k, _)| (k, 1)).collect();
            oracle(dist1.0.as_slice() == want_dist.as_slice(), || {
                format!("distinct mismatch: got {:?}, want {want_dist:?}", dist1.0)
            })?;
            let dist2 = guard(dist1.0.distinct(), alloc);
            oracle(dist1.0 == dist2.0, || "distinct not idempotent".into())?;

            // Exact bilinear incremental join with MANY-TO-ONE projection (consolidating
            // collisions and cancelling products under a shared output key).
            let mut b_next = guard(b.0.clone_in(), alloc);
            b_next.0.integrate(&db.0).map_err(harness)?;
            let matches = |x: &u32, y: &u32| (*x % 3) == (*y % 3);
            let project = |x: u32, y: u32| (x + y) % 3;
            let join_before = guard(zset_join(&a.0, &b.0, matches, project).map_err(harness)?, alloc);
            let join_after =
                guard(zset_join(&a_next.0, &b_next.0, matches, project).map_err(harness)?, alloc);
            let cold_delta =
                guard(ZSet::differentiate(&join_before.0, &join_after.0).map_err(harness)?, alloc);
            let inc_delta = guard(
                bilinear_join(&a.0, &b.0, &da.0, &db.0, matches, project).map_err(harness)?,
                alloc,
            );
            oracle(inc_delta.0 == cold_delta.0, || {
                format!("bilinear join mismatch: inc {:?}, cold {:?}", inc_delta.0, cold_delta.0)
            })
        }
    });
}

#[test]
fn zset_overflow_and_wide_cancellation() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut z = guard(ZSet::singleton(1u32, i32::MAX), alloc);
        let one = guard(ZSet::singleton(1u32, 1), alloc);
        let value = i128::from(i32::MAX) + 1;
        let cause = i32::try_from(value).unwrap_err();
        assert_eq!(z.0.integrate(&one.0), Err(TraitDbspError::WeightOutOfRange { value, cause }));
        assert_eq!(z.0.weight(&1), i32::MAX);

        let min_z = guard(ZSet::singleton(2u32, i32::MIN), alloc);
        match min_z.0.negate() {
            Err(TraitDbspError::WeightOverflow) => {}
            Err(other) => panic!("expected WeightOverflow, got {other:?}"),
            Ok(unexpected) => {
                unexpected.drop_with(alloc);
                panic!("expected WeightOverflow when negating i32::MIN");
            }
        }

        // Many-to-one join whose intermediate products exceed i32::MAX but cancel cleanly via i128.
        let a = guard(
            ZSet::from_entries([(0u32, 100_000), (1u32, -100_000)]).expect("a"),
            alloc,
        );
        let b = guard(ZSet::singleton(0u32, 100_000), alloc);
        let joined = guard(zset_join(&a.0, &b.0, |_, _| true, |_, _| 0u32).expect("cancel"), alloc);
        assert!(joined.0.is_empty());

        // `distinct` exact threshold on negative, zero, and positive weights.
        let signed = guard(
            ZSet::from_entries([(1u32, -5), (2u32, 0), (3u32, 4)]).expect("signed"),
            alloc,
        );
        let dist = guard(signed.0.distinct(), alloc);
        assert_eq!(dist.0.as_slice(), &[(3u32, 1)]);
    }
}

/// Rule 23 causal work assertion: with 1,000 unrelated cached trait goals across 50 traits,
/// adding 1 new `impl Display for Foo` must touch only `<= 5` goals and leave `>= 995` untouched.
#[test]
fn rule23_single_impl_edit_is_o_delta_across_1000_goals() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut solver = guard(IncrementalTraitSolver::new(), alloc);
        let display_trait = tr(0);
        let foo_head = adt_head(0);

        // Register 1,000 active goals: 50 traits x 20 concrete types.
        let mut goal_id = 0u64;
        for t_idx in 0..50u128 {
            for ty_idx in 0..20u128 {
                let goal = GoalKey::new(goal_id, tr(t_idx), adt_head(ty_idx));
                let outcome = solver.0.register_goal(goal);
                assert_eq!(outcome, SolveOutcome::Unsatisfied);
                goal_id += 1;
            }
        }
        assert_eq!(solver.0.active_goal_count(), 1_000);

        let display_foo = ImplEntry::new(
            imp(1),
            display_trait,
            foo_head,
            ImplPolarity::Positive,
            ImplFlags(0),
            0xD15_91A7,
        );
        let add_delta = [(display_foo, 1)];
        let report = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&add_delta)).expect("insert display"),
            alloc,
        );
        assert!(report.0.goals_recomputed <= 5, "recomputed {}", report.0.goals_recomputed);
        assert!(report.0.goals_untouched >= 995, "untouched {}", report.0.goals_untouched);
        assert_eq!(report.0.goals_recomputed, 1);
        assert_eq!(report.0.goals_untouched, 999);
        assert!(report.0.coherence_conflicts.is_empty());
        assert_eq!(
            report.0.dirty_answers.as_slice(),
            &[DirtyAnswer {
                goal: GoalKey::new(0, display_trait, foo_head),
                before: SolveOutcome::Unsatisfied,
                after: SolveOutcome::Proven { impl_id: imp(1) },
            }]
        );
        assert_eq!(
            solver.0.cached_answer(GoalKey::new(0, display_trait, foo_head)),
            Some(SolveOutcome::Proven { impl_id: imp(1) })
        );
        assert_eq!(
            solver.0.cached_answer(GoalKey::new(0, display_trait, foo_head)).map(SolveOutcome::to_answer),
            Some(Answer::Yes)
        );

        // Scoped impl does not invalidate any global goal answers (0 recomputed, 1000 untouched).
        let scoped_foo = ImplEntry::new(
            imp(2),
            display_trait,
            foo_head,
            ImplPolarity::Positive,
            ImplFlags(ImplFlags::SCOPED),
            0x5C0_9ED1,
        );
        let scoped_report = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(scoped_foo, 1)])).expect("scoped"),
            alloc,
        );
        assert_eq!(scoped_report.0.goals_recomputed, 0);
        assert_eq!(scoped_report.0.goals_untouched, 1_000);
        assert!(scoped_report.0.coherence_conflicts.is_empty());

        // Cancelling net-zero batch does zero work.
        let noop = [(display_foo, -1), (display_foo, 1)];
        let noop_report = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&noop)).expect("noop batch"),
            alloc,
        );
        assert_eq!(noop_report.0.goals_recomputed, 0);
        assert_eq!(noop_report.0.goals_untouched, 1_000);
        assert!(noop_report.0.dirty_answers.is_empty());

        // Retracting `impl Display for Foo` again touches only 1 of 1,000 goals.
        let retract = [(display_foo, -1)];
        let retract_report = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&retract)).expect("retract display"),
            alloc,
        );
        assert_eq!(retract_report.0.goals_recomputed, 1);
        assert_eq!(retract_report.0.goals_untouched, 999);
        assert_eq!(
            retract_report.0.dirty_answers.as_slice(),
            &[DirtyAnswer {
                goal: GoalKey::new(0, display_trait, foo_head),
                before: SolveOutcome::Proven { impl_id: imp(1) },
                after: SolveOutcome::Unsatisfied,
            }]
        );
    }
}

#[test]
fn auto_metadata_reclassifies_scoped_impls_on_root_and_descendants() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut solver = guard(IncrementalTraitSolver::new(), alloc);
        let root = ImplEntry::new(
            imp(1), tr(1), adt_head(1), ImplPolarity::Positive, ImplFlags(ImplFlags::SCOPED), 1,
        );
        let sub = ImplEntry { impl_id: imp(2), trait_id: tr(3), ..root };
        let edges = [(SuperTraitEdge::new(tr(2), tr(1)), 1), (SuperTraitEdge::new(tr(3), tr(2)), 1)];
        solver.0.apply_supertrait_delta(SuperTraitDelta::from_slice(&edges))
            .expect("supertraits").drop_with(alloc);
        solver.0.apply_impl_delta(ImplDelta::from_slice(&[(sub, 1), (root, 1)]))
            .expect("scoped impls").drop_with(alloc);
        assert!(!solver.0.has_coherence_conflicts());
        let report = guard(
            solver.0.register_trait(TraitMeta::new(tr(1), TraitFlags(TraitFlags::AUTO)))
                .expect("enable auto"), alloc,
        );
        assert_eq!(report.0.coherence_conflicts.as_slice(), &[
            CoherenceConflict::ScopedCoherentTrait { trait_id: tr(1), impl_id: imp(1) },
            CoherenceConflict::ScopedCoherentTrait { trait_id: tr(3), impl_id: imp(2) },
        ]);
        solver.0.register_trait(TraitMeta::new(tr(1), TraitFlags(0)))
            .expect("remove auto").drop_with(alloc);
        assert!(!solver.0.has_coherence_conflicts());
    }
}

#[test]
fn coherence_scoped_marker_reservation_and_polarity() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut solver = guard(IncrementalTraitSolver::new(), alloc);
        let behavioral = tr(1);
        let coherent_tr = tr(2);
        let sub_of_coherent = tr(3);
        let sized_root = tr(4);
        let sub_of_sized = tr(5);
        let marker_tr = tr(6);
        let foo = adt_head(1);

        solver
            .0
            .register_trait(TraitMeta::new(coherent_tr, TraitFlags(TraitFlags::COHERENT)))
            .expect("register coherent")
            .drop_with(alloc);
        solver
            .0
            .register_trait(TraitMeta {
                trait_id: sized_root,
                flags: TraitFlags(0),
                intrinsic_inherited: false,
                intrinsic_root_only: true,
            })
            .expect("register sized")
            .drop_with(alloc);
        solver
            .0
            .register_trait(TraitMeta::new(marker_tr, TraitFlags(TraitFlags::MARKER)))
            .expect("register marker")
            .drop_with(alloc);

        let supers = [
            (SuperTraitEdge::new(sub_of_coherent, coherent_tr), 1),
            (SuperTraitEdge::new(sub_of_sized, sized_root), 1),
        ];
        solver
            .0
            .apply_supertrait_delta(SuperTraitDelta::from_slice(&supers))
            .expect("supers")
            .drop_with(alloc);

        // 1. Scoped impl on non-coherent behavioral trait is permitted alongside a global impl
        //    and does not enter ambient global trait selection.
        let g_beh = GoalKey::new(1, behavioral, foo);
        assert_eq!(solver.0.register_goal(g_beh), SolveOutcome::Unsatisfied);
        let scoped_beh = ImplEntry::new(
            imp(1),
            behavioral,
            foo,
            ImplPolarity::Positive,
            ImplFlags(ImplFlags::SCOPED),
            1,
        );
        let r = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(scoped_beh, 1)])).expect("scoped"),
            alloc,
        );
        assert!(r.0.coherence_conflicts.is_empty());
        assert_eq!(r.0.goals_recomputed, 0);
        assert_eq!(solver.0.cached_answer(g_beh), Some(SolveOutcome::Unsatisfied));

        let global_beh = ImplEntry::new(imp(2), behavioral, foo, ImplPolarity::Positive, ImplFlags(0), 2);
        let r2 = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(global_beh, 1)])).expect("global"),
            alloc,
        );
        assert!(r2.0.coherence_conflicts.is_empty());
        assert_eq!(solver.0.cached_answer(g_beh), Some(SolveOutcome::Proven { impl_id: imp(2) }));

        // Adding a second global impl on the same bucket produces an OverlappingImpls conflict.
        let global_beh2 = ImplEntry::new(imp(3), behavioral, foo, ImplPolarity::Positive, ImplFlags(0), 3);
        let r3 = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(global_beh2, 1)])).expect("overlap"),
            alloc,
        );
        assert_eq!(
            r3.0.coherence_conflicts.as_slice(),
            &[CoherenceConflict::OverlappingImpls {
                trait_id: behavioral,
                impl_a: imp(2),
                impl_b: imp(3),
            }]
        );
        assert_eq!(solver.0.cached_answer(g_beh), Some(SolveOutcome::Ambiguous));
        assert_eq!(
            solver.0.cached_answer(g_beh).map(SolveOutcome::to_answer),
            Some(Answer::Maybe(Certainty::Ambiguous))
        );

        // Retracting the duplicate resolves the conflict and restores Proven.
        let r4 = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(global_beh2, -1)])).expect("resolve"),
            alloc,
        );
        assert!(r4.0.coherence_conflicts.is_empty());
        assert_eq!(solver.0.cached_answer(g_beh), Some(SolveOutcome::Proven { impl_id: imp(2) }));

        // 2. Scoped impl on subtrait of COHERENT trait is forbidden, while subtrait of root-only
        //    Sized remains scopable.
        let bad_scoped = ImplEntry::new(
            imp(4),
            sub_of_coherent,
            foo,
            ImplPolarity::Positive,
            ImplFlags(ImplFlags::SCOPED),
            4,
        );
        let r5 = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(bad_scoped, 1)])).expect("bad scoped"),
            alloc,
        );
        assert_eq!(
            r5.0.coherence_conflicts.as_slice(),
            &[CoherenceConflict::ScopedCoherentTrait { trait_id: sub_of_coherent, impl_id: imp(4) }]
        );

        let ok_scoped_sized_sub = ImplEntry::new(
            imp(5),
            sub_of_sized,
            foo,
            ImplPolarity::Positive,
            ImplFlags(ImplFlags::SCOPED),
            5,
        );
        let r6 = guard(
            solver
                .0
                .apply_impl_delta(ImplDelta::from_slice(&[(ok_scoped_sized_sub, 1)]))
                .expect("sub of sized"),
            alloc,
        );
        assert!(r6.0.coherence_conflicts.is_empty());

        // 3. Marker trait permits overlapping positive impls, reservation permits anything,
        //    positive + negative always conflicts.
        let m1 = ImplEntry::new(imp(6), marker_tr, foo, ImplPolarity::Positive, ImplFlags(0), 6);
        let m2 = ImplEntry::new(imp(7), marker_tr, SelfHeadKey::BLANKET, ImplPolarity::Positive, ImplFlags(0), 7);
        let m_res = ImplEntry::new(imp(8), marker_tr, foo, ImplPolarity::Reservation, ImplFlags(0), 8);
        let r7 = guard(
            solver
                .0
                .apply_impl_delta(ImplDelta::from_slice(&[(m1, 1), (m2, 1), (m_res, 1)]))
                .expect("marker + reservation"),
            alloc,
        );
        assert!(r7.0.coherence_conflicts.is_empty());

        let m_neg = ImplEntry::new(imp(9), marker_tr, foo, ImplPolarity::Negative, ImplFlags(0), 9);
        let r8 = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(m_neg, 1)])).expect("neg conflict"),
            alloc,
        );
        assert_eq!(
            r8.0.coherence_conflicts.as_slice(),
            &[
                CoherenceConflict::PolarityConflict { trait_id: marker_tr, impl_a: imp(6), impl_b: imp(9) },
                CoherenceConflict::PolarityConflict { trait_id: marker_tr, impl_a: imp(7), impl_b: imp(9) },
            ]
        );
    }
}

#[test]
fn weighted_multiplicity_and_atomic_rejection() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut solver = guard(IncrementalTraitSolver::new(), alloc);
        let foo = adt_head(10);
        let g = GoalKey::new(0, tr(0), foo);
        assert_eq!(solver.0.register_goal(g), SolveOutcome::Unsatisfied);

        let e = ImplEntry::new(imp(10), tr(0), foo, ImplPolarity::Positive, ImplFlags(0), 10);

        // Multiplicity 0 -> 2 activates the impl once.
        let r_add = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(e, 2)])).expect("add +2"),
            alloc,
        );
        assert_eq!(solver.0.impl_weight(&e), 2);
        assert_eq!(r_add.0.goals_recomputed, 1);
        assert_eq!(solver.0.cached_answer(g), Some(SolveOutcome::Proven { impl_id: imp(10) }));

        // Multiplicity 2 -> 1 stays active with zero invalidation.
        let r_dec = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(e, -1)])).expect("dec 2->1"),
            alloc,
        );
        assert_eq!(solver.0.impl_weight(&e), 1);
        assert_eq!(r_dec.0.goals_recomputed, 0);
        assert!(r_dec.0.dirty_answers.is_empty());
        assert_eq!(solver.0.cached_answer(g), Some(SolveOutcome::Proven { impl_id: imp(10) }));

        // Invalid batch (negative resulting weight) leaves state completely untouched.
        match solver.0.apply_impl_delta(ImplDelta::from_slice(&[(e, -2)])) {
            Err(TraitDbspError::NegativeWeight { impl_id }) => assert_eq!(impl_id, imp(10)),
            Err(other) => panic!("expected NegativeWeight, got {other:?}"),
            Ok(report) => {
                report.drop_with(alloc);
                panic!("negative weight batch must fail");
            }
        }
        assert_eq!(solver.0.impl_weight(&e), 1);
        assert_eq!(solver.0.cached_answer(g), Some(SolveOutcome::Proven { impl_id: imp(10) }));

        // Invalid query-only head leaves state untouched.
        let bad_head = ImplEntry::new(
            imp(11),
            tr(0),
            SelfHeadKey(Shape::AnyInt),
            ImplPolarity::Positive,
            ImplFlags(0),
            11,
        );
        match solver.0.apply_impl_delta(ImplDelta::from_slice(&[(bad_head, 1)])) {
            Err(TraitDbspError::InvalidImplHead { impl_id, .. }) => assert_eq!(impl_id, imp(11)),
            Err(other) => panic!("expected InvalidImplHead, got {other:?}"),
            Ok(report) => {
                report.drop_with(alloc);
                panic!("AnyInt impl head must fail");
            }
        }

        // Multiplicity 1 -> 0 retracts the impl and updates the goal.
        let r_ret = guard(
            solver.0.apply_impl_delta(ImplDelta::from_slice(&[(e, -1)])).expect("dec 1->0"),
            alloc,
        );
        assert_eq!(solver.0.impl_weight(&e), 0);
        assert_eq!(r_ret.0.goals_recomputed, 1);
        assert_eq!(solver.0.cached_answer(g), Some(SolveOutcome::Unsatisfied));
    }
}

const DST_TRAITS: usize = 6;
const DST_SLOTS: usize = 16;
const DST_STEPS: usize = 64;

fn dst_impl_head(idx: u64) -> SelfHeadKey {
    match idx {
        0 => adt_head(0),
        1 => adt_head(1),
        2 => adt_head(2),
        3 => SelfHeadKey(Shape::Uint(UintTy::U8)),
        4 => SelfHeadKey(Shape::Int(IntTy::I32)),
        5 => SelfHeadKey(Shape::Float(FloatTy::F32)),
        _ => SelfHeadKey::BLANKET,
    }
}

fn dst_query_heads() -> [SelfHeadKey; 9] {
    [
        adt_head(0),
        adt_head(1),
        adt_head(2),
        SelfHeadKey(Shape::Uint(UintTy::U8)),
        SelfHeadKey(Shape::Int(IntTy::I32)),
        SelfHeadKey(Shape::Float(FloatTy::F32)),
        SelfHeadKey(Shape::AnyInt),
        SelfHeadKey(Shape::AnyFloat),
        SelfHeadKey::BLANKET,
    ]
}

fn dst_polarity(code: u64) -> ImplPolarity {
    match code {
        0 => ImplPolarity::Positive,
        1 => ImplPolarity::Negative,
        _ => ImplPolarity::Reservation,
    }
}

fn verify_parity(
    step: usize,
    solver: &IncrementalTraitSolver<'_>,
    reference: &ReferenceWorld,
    goals: &[GoalKey],
    prev_answers: &mut [SolveOutcome],
    report: &DeltaReport,
) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let total = solver.active_goal_count();
    oracle(
        report.goals_recomputed + report.goals_untouched == total,
        || {
            format!(
                "step {step}: recomputed ({}) + untouched ({}) != total ({total})",
                report.goals_recomputed, report.goals_untouched
            )
        },
    )?;

    let mut expected_dirty = Vec::new();
    for (idx, &goal) in goals.iter().enumerate() {
        let got = solver.cached_answer(goal).ok_or_else(|| harness("missing tracked goal"))?;
        let want = reference.solve_goal(goal);
        if got != want {
            if step <= 1 && goal.trait_id == tr(2) && goal.self_head == adt_head(0) {
                return Err(Broke::Oracle(Invariant::StaleSuperTraitGoal { goal, got, want }));
            }
            return Err(Broke::Oracle(Invariant::GoalMismatch { step, goal, got, want }));
        }
        if prev_answers[idx] != want {
            expected_dirty.push(DirtyAnswer { goal, before: prev_answers[idx], after: want });
            prev_answers[idx] = want;
        }
    }
    expected_dirty.sort_unstable();
    oracle(
        report.dirty_answers.as_slice() == expected_dirty.as_slice(),
        || {
            format!(
                "step {step}: dirty_answers mismatch: got {:?}, want {expected_dirty:?}",
                report.dirty_answers.as_slice()
            )
        },
    )?;

    let mut got_conflicts: Vec<_> = solver.coherence_conflicts().collect();
    got_conflicts.sort_unstable();
    let want_conflicts = reference.conflicts();
    if got_conflicts != want_conflicts {
        return Err(Broke::Oracle(Invariant::ConflictMismatch {
            step,
            got: got_conflicts,
            want: want_conflicts,
        }));
    }

    // Every conflict reported in `report.coherence_conflicts` must be a live conflict and sorted.
    for w in report.coherence_conflicts.as_slice().windows(2) {
        oracle(w[0] < w[1], || format!("step {step}: report.coherence_conflicts not strictly sorted"))?;
    }
    for &c in report.coherence_conflicts.as_slice() {
        oracle(want_conflicts.binary_search(&c).is_ok(), || {
            format!("step {step}: report reported phantom conflict {c:?}")
        })?;
    }

    let got_zset = with alloc = alloc {
        guard(solver.impl_zset().map_err(harness)?, alloc)
    };
    let want_entries: Vec<_> = reference.impl_weights.iter().map(|(&k, &w)| (k, w)).collect();
    oracle(
        got_zset.0.as_slice() == want_entries.as_slice(),
        || format!("step {step}: impl Z-set diverged from reference"),
    )?;

    let got_supers = with alloc = alloc {
        guard(solver.supertrait_zset().map_err(harness)?, alloc)
    };
    let want_supers: Vec<_> = reference.super_weights.iter().map(|(&k, &w)| (k, w)).collect();
    oracle(
        got_supers.0.as_slice() == want_supers.as_slice(),
        || format!("step {step}: supertrait Z-set diverged from reference"),
    )?;
    Ok(())
}

fn run_dst(tape: &Tape, plant: TraitDbspPlant) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut solver = guard(IncrementalTraitSolver::new(), alloc);
        let mut reference = ReferenceWorld::default();

        // Seed a 3-level supertrait chain T2 -> T1 -> T0 so step 0 always exercises
        // transitive supertrait delta propagation (catching SkipSuperTraitDelta immediately).
        let init_supers = [
            (SuperTraitEdge::new(tr(1), tr(0)), 1),
            (SuperTraitEdge::new(tr(2), tr(1)), 1),
        ];
        reference.apply_super_changes(&init_supers);
        solver
            .0
            .apply_supertrait_delta_with_plant(SuperTraitDelta::from_slice(&init_supers), plant)
            .map_err(harness)?
            .drop_with(alloc);

        // Track active slots (16 distinct ImplIds) with positive integer multiplicity.
        let mut slots: [Option<(ImplEntry, i32)>; DST_SLOTS] = [None; DST_SLOTS];
        let mut next_digest = 1u64;

        // Seed impls for T1 and T2 on A0 (missing T0 initially).
        let e1 = ImplEntry::new(imp(0), tr(1), adt_head(0), ImplPolarity::Positive, ImplFlags(0), next_digest);
        next_digest += 1;
        let e2 = ImplEntry::new(imp(1), tr(2), adt_head(0), ImplPolarity::Positive, ImplFlags(0), next_digest);
        next_digest += 1;
        slots[0] = Some((e1, 1));
        slots[1] = Some((e2, 1));
        let init_impls = [(e1, 1), (e2, 1)];
        reference.apply_impl_changes(&init_impls);
        solver
            .0
            .apply_impl_delta_with_plant(ImplDelta::from_slice(&init_impls), plant)
            .map_err(harness)?
            .drop_with(alloc);

        // Register all (trait x query_head) goals.
        let mut goals = Vec::new();
        let mut prev_answers = Vec::new();
        let mut goal_id = 0u64;
        for t_idx in 0..DST_TRAITS.widen_to::<u128>() {
            for head in dst_query_heads() {
                let goal = GoalKey::new(goal_id, tr(t_idx), head);
                let got = solver.0.register_goal(goal);
                let want = reference.solve_goal(goal);
                oracle(got == want, || format!("initial goal {goal:?}: got {got:?}, want {want:?}"))?;
                goals.push(goal);
                prev_answers.push(want);
                goal_id += 1;
            }
        }

        // Step 0: insert `impl T0 for A0`. Transitive supertrait propagation must transition
        // `A0: T2` from MissingSuperTrait(T0) -> Proven(imp(1)).
        let e0 = ImplEntry::new(imp(2), tr(0), adt_head(0), ImplPolarity::Positive, ImplFlags(0), next_digest);
        next_digest += 1;
        slots[2] = Some((e0, 1));
        let step0_delta = [(e0, 1)];
        reference.apply_impl_changes(&step0_delta);
        let step0_report = guard(
            solver
                .0
                .apply_impl_delta_with_plant(ImplDelta::from_slice(&step0_delta), plant)
                .map_err(harness)?,
            alloc,
        );
        verify_parity(0, &solver.0, &reference, &goals, &mut prev_answers, &step0_report.0)?;

        // Randomized multi-step edits: impl add/remove/edit/weighted-batch, supertrait batch,
        // and trait metadata toggles.
        for step in 1..=DST_STEPS {
            let op = tape.below(10, "step op");
            if op < 7 {
                // Impl delta batch (1..=3 slot mutations, including multiplicity 2 -> 1 -> 0).
                let batch_len = 1 + tape.index(3, "batch len");
                let mut changes = Vec::new();
                for _ in 0..batch_len {
                    let slot = tape.index(DST_SLOTS, "impl slot");
                    if let Some((old, mult)) = slots[slot] {
                        if mult > 1 && tape.coin("decrement weight only") {
                            changes.push((old, -1));
                            slots[slot] = Some((old, mult - 1));
                        } else if mult == 1 && tape.coin("increment existing weight") {
                            changes.push((old, 1));
                            slots[slot] = Some((old, 2));
                        } else {
                            changes.push((old, -mult));
                            if tape.coin("replace vs remove impl") {
                                let new_entry = ImplEntry::new(
                                    imp(slot.widen_to::<u128>()),
                                    tr(u128::from(tape.below(crate::len64(DST_TRAITS), "trait"))),
                                    dst_impl_head(tape.below(7, "head")),
                                    dst_polarity(tape.below(3, "polarity")),
                                    ImplFlags(if tape.coin("scoped") { ImplFlags::SCOPED } else { 0 }),
                                    next_digest,
                                );
                                next_digest += 1;
                                let w = if tape.coin("double weight") { 2 } else { 1 };
                                changes.push((new_entry, w));
                                slots[slot] = Some((new_entry, w));
                            } else {
                                slots[slot] = None;
                            }
                        }
                    } else {
                        let new_entry = ImplEntry::new(
                            imp(slot.widen_to::<u128>()),
                            tr(u128::from(tape.below(crate::len64(DST_TRAITS), "trait"))),
                            dst_impl_head(tape.below(7, "head")),
                            dst_polarity(tape.below(3, "polarity")),
                            ImplFlags(if tape.coin("scoped") { ImplFlags::SCOPED } else { 0 }),
                            next_digest,
                        );
                        next_digest += 1;
                        let w = if tape.coin("double weight") { 2 } else { 1 };
                        changes.push((new_entry, w));
                        slots[slot] = Some((new_entry, w));
                    }
                }
                // Occasionally append a cancelling pair to exercise Z-set consolidation.
                if tape.coin("append cancelling edit") && !changes.is_empty() {
                    let sample = changes[0].0;
                    changes.push((sample, 1));
                    changes.push((sample, -1));
                }
                reference.apply_impl_changes(&changes);
                let report = guard(
                    solver
                        .0
                        .apply_impl_delta_with_plant(ImplDelta::from_slice(&changes), plant)
                        .map_err(harness)?,
                    alloc,
                );
                verify_parity(step, &solver.0, &reference, &goals, &mut prev_answers, &report.0)?;
            } else if op < 9 {
                // Multi-edge supertrait delta batch (including diamonds, cycles, mixed +1/-1).
                let edge_count = 1 + tape.index(2, "edge batch len");
                let mut changes = Vec::new();
                for _ in 0..edge_count {
                    let sub = tr(u128::from(tape.below(crate::len64(DST_TRAITS), "sub trait")));
                    let sup = tr(u128::from(tape.below(crate::len64(DST_TRAITS), "super trait")));
                    let edge = SuperTraitEdge::new(sub, sup);
                    let cur = reference.super_weights.get(&edge).copied().unwrap_or(0);
                    let w = if cur > 0 { -cur } else { 1 };
                    reference.apply_super_changes(&[(edge, w)]);
                    changes.push((edge, w));
                }
                let report = guard(
                    solver
                        .0
                        .apply_supertrait_delta_with_plant(SuperTraitDelta::from_slice(&changes), plant)
                        .map_err(harness)?,
                    alloc,
                );
                verify_parity(step, &solver.0, &reference, &goals, &mut prev_answers, &report.0)?;
            } else {
                // TraitMeta toggle (marker / coherent / intrinsic flags).
                let trait_id = tr(u128::from(tape.below(crate::len64(DST_TRAITS), "meta trait")));
                let mut bits = 0u16;
                if tape.coin("marker flag") {
                    bits |= TraitFlags::MARKER;
                }
                if tape.coin("coherent flag") {
                    bits |= TraitFlags::COHERENT;
                }
                if tape.coin("auto flag") {
                    bits |= TraitFlags::AUTO;
                }
                let meta = TraitMeta {
                    trait_id,
                    flags: TraitFlags(bits),
                    intrinsic_inherited: tape.coin("intrinsic inherited"),
                    intrinsic_root_only: tape.coin("intrinsic root only"),
                };
                reference.trait_meta.insert(trait_id, meta);
                let report = guard(
                    solver.0.register_trait_with_plant(meta, plant).map_err(harness)?,
                    alloc,
                );
                verify_parity(step, &solver.0, &reference, &goals, &mut prev_answers, &report.0)?;
            }
        }
        Ok(())
    }
}

#[test]
fn dst_incremental_matches_reference_solver() {
    check(Config::cases(24).shrink_runs(32), |t| run_dst(t, TraitDbspPlant::None));
}

#[test]
fn control_skip_supertrait_delta() {
    controls(Config::cases(1), run_dst);
}
