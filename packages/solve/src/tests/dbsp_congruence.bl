//! Revision simulation over the production incremental evaluator and an independent cold world.

use blaze_own::Int as _;
use core::fmt::{self, Debug, Write};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use blaze_own::{Alloc, DropWith, Vec as OwnVec, cap};
use blaze_own::testing::{TestArena, TestArenaOpts};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::canon::Canon;
use crate::congruence::{CongruenceError, CongruencePlant, CongruenceTable};
use crate::dbsp_impls::{
    DbspPlant, DbspSolverState, GoalDepKey, ImplChange, ImplKey, ImplRow, SelfHeadKey, ZSet, ZSetError, bilinear_join,
};
use crate::eval::CanonicalTermId;
use crate::facts::{Ask, ImplPolarity, Question, Read};
use crate::guarded::{Guarded, guard};
use crate::prefilter::WIDTH;
use crate::term::{AliasKind, FloatTy, List, Polarity, Rigid, Shape, UintTy};
use crate::testing::parse::parse_file;
use crate::testing::tys::TestTys;
use crate::testing::world::{World, def_of};
use crate::{Answer, Def, EnvId, Goal, Pred, Solver, Stop, Ty, TyKind, TypingMode, Tys};

const TRAITS: usize = 4;
const ADTS: usize = 4;
const HEADS: usize = ADTS + 3;
const SLOTS: usize = TRAITS * HEADS + ADTS + 1;
const PROJECT: usize = TRAITS * HEADS;
const CONSUMER: usize = SLOTS - 1;
const STEPS: usize = 208;
const MODE: TypingMode = TypingMode::Analysis;
const BUCKET_MISMATCH: &str = "incremental bucket differs from cold";

#[derive(Debug)]
enum Invariant {
    Retraction { retired: Def, incremental: Result<Answer, Stop> },
    UpwardCongruence { left: CanonicalTermId, right: CanonicalTermId },
    Other(String),
}

impl fmt::Display for Invariant {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Retraction { retired, incremental } => {
                write!(out, "retracting {retired:?} left a stale candidate in the warmed solve: {incremental:?}")
            }
            Self::UpwardCongruence { left, right } => {
                write!(out, "projection did not propagate through Wrapper: {left:?} differs from {right:?}")
            }
            Self::Other(message) => out.write_str(message),
        }
    }
}

type Broke = Broken<Invariant>;

impl blaze_sim::Plants for DbspPlant {}
impl blaze_sim::Plants for CongruencePlant {}

blaze_sim::plants! {
    impl DbspPlant breaks Invariant {
        None,
        ForgetNegativeRetraction => Invariant::Retraction { .. },
    }
}

blaze_sim::plants! {
    impl CongruencePlant breaks Invariant {
        None,
        SkipCongruencePropagation => Invariant::UpwardCongruence { .. },
    }
}

fn harness(what: impl Debug) -> Broke {
    Broke::Harness(format!("{what:?}"))
}

fn oracle(ok: bool, message: impl FnOnce() -> String) -> Result<(), Broke> {
    if ok { Ok(()) } else { Err(Broke::Oracle(Invariant::Other(message()))) }
}

fn trait_id(index: usize) -> Def {
    def_of("trait", &format!("T{index}"))
}

fn adt_id(index: usize) -> Def {
    def_of("adt", &format!("A{index}"))
}

fn shape(index: usize) -> Shape {
    match index {
        ADTS => Shape::Blanket,
        i if i == ADTS + 1 => Shape::Uint(UintTy::U8),
        i if i == ADTS + 2 => Shape::Float(FloatTy::F32),
        i => Shape::Adt(adt_id(i)),
    }
}

/// One active declaration per stable slot. `true` means negative polarity for ordinary impls
/// and the second associated output for Project impls.
struct Revision {
    slots: [Option<bool>; SLOTS],
    coinductive_t0: bool,
}

impl Revision {
    fn initial() -> Self {
        let mut slots = [None; SLOTS];
        slots[0] = Some(false);
        slots[PROJECT] = Some(false);
        slots[CONSUMER] = Some(false);
        Self { slots, coinductive_t0: false }
    }

    fn world(&self) -> Result<World, Broke> {
        let mut source = String::new();
        source.push_str(
            "extern lang(pointee_sized) trait PointeeSized\n\
             extern lang(meta_sized) coinductive trait MetaSized: PointeeSized\n\
             extern lang(sized) coinductive fundamental trait Sized: MetaSized\n\
             trait Project { type Out; }\n\
             trait Consumer\n\
             struct Wrapper<T>(T)\n",
        );
        for i in 0..TRAITS {
            let prefix = if i == 0 && self.coinductive_t0 { "coinductive " } else { "" };
            writeln!(source, "{prefix}trait T{i}").map_err(harness)?;
        }
        for i in 0..ADTS {
            writeln!(source, "struct A{i}(u8)").map_err(harness)?;
        }
        for (slot, &active) in self.slots.iter().enumerate() {
            let Some(changed) = active else { continue };
            if slot == CONSUMER {
                writeln!(source, "impl @I{slot} Consumer for Wrapper<u8>").map_err(harness)?;
            } else if slot >= PROJECT {
                let i = slot - PROJECT;
                let output = if changed { "u16" } else { "u8" };
                writeln!(source, "impl @I{slot} Project for A{i} {{ type Out = {output}; }}").map_err(harness)?;
            } else {
                let trait_ = slot / HEADS;
                let index = slot % HEADS;
                let polarity = if changed { "!" } else { "" };
                let (generics, head) = match shape(index) {
                    Shape::Blanket => ("<T: ?Sized> ", String::from("T")),
                    Shape::Uint(_) => ("", String::from("u8")),
                    Shape::Float(_) => ("", String::from("f32")),
                    Shape::Adt(_) => ("", format!("A{index}")),
                    Shape::Pat | Shape::Bool | Shape::Char | Shape::Int(_) | Shape::Str | Shape::Never
                    | Shape::Tuple(_) | Shape::Record(..) | Shape::Union(_) | Shape::Ref(_) | Shape::OutRef
                    | Shape::Ptr(_) | Shape::Array | Shape::Slice | Shape::Foreign(_) | Shape::FnDef(_)
                    | Shape::FnPtr(_) | Shape::Closure(_) | Shape::Coroutine(_) | Shape::Dynamic(_)
                    | Shape::AnyInt | Shape::AnyFloat => {
                        return Err(Broke::Harness(format!("unexpected fixture shape for index {index}")));
                    }
                };
                writeln!(source, "impl @I{slot} {generics}{polarity}T{trait_} for {head}").map_err(harness)?;
            }
        }
        let parsed = parse_file(&source).map_err(harness)?;
        let decls: Vec<_> = parsed.decls.iter().map(|(line, decl)| (*line, decl)).collect();
        World::build(&decls).map_err(harness)
    }
}

fn change(world: &World, slot: usize, weight: i32) -> Result<ImplChange, Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let def = def_of("impl", &format!("I{slot}"));
    let header = Ask::new(world).impl_header(&mut OwnVec::new_in(alloc), def).map_err(harness)?;
    let shape = if slot == CONSUMER {
        Shape::Adt(def_of("adt", "Wrapper"))
    } else if slot >= PROJECT {
        Shape::Adt(adt_id(slot - PROJECT))
    } else {
        shape(slot % HEADS)
    };
    Ok(ImplChange {
        trait_id: header.trait_,
        head: SelfHeadKey(shape),
        row: ImplRow::from_header(def, shape, header),
        weight,
    })
}

fn initial_delta(revision: &Revision, world: &World) -> Result<Vec<ImplChange>, Broke> {
    revision.slots.iter().enumerate().filter(|(_, row)| row.is_some()).map(|(i, _)| change(world, i, 1)).collect()
}

fn buckets(state: &DbspSolverState<'_>, cold: &World, step: usize) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut reads = OwnVec::new_in(alloc);
    for tr in (0..TRAITS).map(trait_id).chain([def_of("trait", "Project"), def_of("trait", "Consumer")]) {
        let more = [Shape::AnyInt, Shape::AnyFloat, Shape::Adt(def_of("adt", "Wrapper"))];
        for head in (0..HEADS).map(shape).chain(more) {
            let want = Ask::new(cold).impls(&mut reads, tr, head).map_err(harness)?;
            let got = state.index().bucket_impls(tr, head);
            oracle(
                got.impls == want.impls
                    && got.columns.bytes == want.columns.bytes
                    && got.columns.stride == want.columns.stride
                    && got.columns.len == want.columns.len
                    && got.digest == want.digest,
                || {
                    format!(
                        "{BUCKET_MISMATCH} at step {step}, trait {tr:?}, shape {head:?}: got {got:?}, cold {want:?}",
                    )
                },
            )?;
        }
    }
    Ok(())
}

struct Body<'a> {
    solver: Solver<'a>,
    tys: TestTys,
    reads: OwnVec<Read, Alloc<'a>>,
}

impl Body<'static> {
    fn new() -> Self {
        Self::new_in(blaze_own::testing::heap().alloc())
    }
}

impl<'a> Body<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { solver: Solver::new_in(alloc), tys: TestTys::new(), reads: OwnVec::new_in(alloc) }
    }

    fn incremental<'s: 'a>(
        &mut self,
        state: &mut DbspSolverState<'s>,
        world: &World,
        goal: Goal,
    ) -> Result<Answer, Broke> {
        self.evaluate(state, world, goal).map_err(harness)
    }

    fn evaluate<'s: 'a>(
        &mut self,
        state: &mut DbspSolverState<'s>,
        world: &World,
        goal: Goal,
    ) -> Result<Answer, Stop> {
        self.reads.clear();
        state.evaluate(&mut self.solver, &mut self.tys, world, MODE, goal, &mut self.reads)
    }

    fn cold(&mut self, world: &World, goal: Goal) -> Result<Answer, Broke> {
        self.reads.clear();
        self.solver.evaluate(&mut self.tys, world, MODE, goal, &mut self.reads).map_err(harness)
    }
}

fn goal(pred: Pred) -> Goal {
    Goal { env: EnvId(0), pred, bound: 0 }
}

fn self_ty(tys: &mut TestTys, index: usize) -> Result<Ty, Broke> {
    let kind = match shape(index) {
        Shape::Adt(def) => TyKind::Adt(def, List::EMPTY),
        Shape::Uint(ty) => TyKind::Uint(ty),
        Shape::Float(ty) => TyKind::Float(ty),
        Shape::Pat | Shape::Bool | Shape::Char | Shape::Int(_) | Shape::Str | Shape::Never
        | Shape::Tuple(_) | Shape::Record(..) | Shape::Union(_) | Shape::Ref(_) | Shape::OutRef
        | Shape::Ptr(_) | Shape::Array | Shape::Slice | Shape::Foreign(_) | Shape::FnDef(_)
        | Shape::FnPtr(_) | Shape::Closure(_) | Shape::Coroutine(_) | Shape::Dynamic(_)
        | Shape::AnyInt | Shape::AnyFloat | Shape::Blanket => {
            return Err(Broke::Harness(format!("no ground self type for index {index}")));
        }
    };
    tys.mk(kind).map_err(harness)
}

fn trait_goal(tys: &mut TestTys, trait_: Def, ty: Ty) -> Result<Goal, Broke> {
    let args = tys.mk_list(&[ty]).map_err(harness)?;
    Ok(goal(Pred::Trait { trait_, args, polarity: Polarity::Positive }))
}

fn alias(tys: &mut TestTys, index: usize) -> Result<Ty, Broke> {
    let ty = self_ty(tys, index)?;
    let args = tys.mk_list(&[ty]).map_err(harness)?;
    tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, def_of("assoc", "Project::Out"), args)).map_err(harness)
}

fn wrapper(tys: &mut TestTys, term: Ty) -> Result<Ty, Broke> {
    let args = tys.mk_list(&[term]).map_err(harness)?;
    tys.mk(TyKind::Adt(def_of("adt", "Wrapper"), args)).map_err(harness)
}

fn matrix(tys: &mut TestTys) -> Result<Vec<Goal>, Broke> {
    let mut goals = Vec::new();
    for i in 0..TRAITS {
        for index in (0..HEADS).filter(|&j| j != ADTS) {
            let ty = self_ty(tys, index)?;
            goals.push(trait_goal(tys, trait_id(i), ty)?);
        }
    }
    Ok(goals)
}

fn all_goals(tys: &mut TestTys) -> Result<Vec<Goal>, Broke> {
    let mut goals = matrix(tys)?;
    for i in 0..ADTS {
        let alias = alias(tys, i)?;
        for uint in [UintTy::U8, UintTy::U16] {
            let term = tys.mk(TyKind::Uint(uint)).map_err(harness)?;
            goals.push(goal(Pred::Projection { alias, term }));
        }
        let wrapped = wrapper(tys, alias)?;
        goals.push(trait_goal(tys, def_of("trait", "Consumer"), wrapped)?);
    }
    Ok(goals)
}

fn zset_round_trip(before: &[ImplChange], edits: &[ImplChange]) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut previous = guard(ZSet::new(), alloc);
        let mut current = guard(ZSet::new(), alloc);
        let mut delta = guard(ZSet::new(), alloc);
        for i in before {
            let key = (i.trait_id, i.head, i.row);
            previous.0.add_weight(key, i.weight).map_err(harness)?;
            current.0.add_weight(key, i.weight).map_err(harness)?;
        }
        for i in edits {
            delta.0.add_weight((i.trait_id, i.head, i.row), i.weight).map_err(harness)?;
        }
        current.0.integrate(&delta.0).map_err(harness)?;
        let actual = guard(ZSet::differentiate(&previous.0, &current.0).map_err(harness)?, alloc);
        oracle(
            actual.0.entries().count() == delta.0.entries().count()
                && delta.0.entries().all(|i| i.weight != 0 && actual.0.weight(&i.key) == i.weight)
                && current.0.entries().all(|i| i.weight == 1),
            || format!("D(I(delta)) changed the signed edit or retained a canceled row: {edits:?}"),
        )
    }
}

#[test]
fn weighted_join_delta_equals_difference_of_cold_joins() {
    check(Config::cases(32), |t: &Tape| {
        let alloc = blaze_own::testing::heap().alloc();
        let int = Shape::Uint(UintTy::U8);
        let float = Shape::Float(FloatTy::F32);
        let impls = [(Def(1), Shape::Blanket), (Def(1), int), (Def(1), float), (Def(2), int)];
        let goals = [(Def(1), int), (Def(1), Shape::AnyInt), (Def(1), Shape::AnyFloat), (Def(2), int)];
        let matches = [
            [true, true, true, false],
            [true, true, false, false],
            [false, false, true, false],
            [false, false, false, true],
        ];
        let signed = || t.below(7, "signed relation weight").truncate_to::<i32>() - 3;
        // The first joined pair exercises all three cross terms on every tape. The remaining
        // weights vary through zero, positive and negative values on both sides.
        let a = [(2, -2), (signed(), signed()), (signed(), signed()), (signed(), signed())];
        let b = [(-4, 2), (signed(), signed()), (signed(), signed()), (signed(), signed())];
        let ik = impls.map(|(trait_id, shape)| ImplKey {
            trait_id,
            head: SelfHeadKey(shape),
            row: ImplRow {
                impl_def: trait_id,
                shape,
                polarity: ImplPolarity::Positive,
                header_digest: 0,
                    fingerprint: [0; WIDTH],
            },
        });
        let bk = core::array::from_fn::<_, 4, _>(|i| GoalDepKey {
            trait_id: goals[i].0,
            head: SelfHeadKey(goals[i].1),
            goal_digest: i.widen_to::<u128>(),
        });
        with alloc = alloc {
            let mut impls = guard(ZSet::new(), alloc);
            let mut goals = guard(ZSet::new(), alloc);
            let mut impl_delta = guard(ZSet::new(), alloc);
            let mut goal_delta = guard(ZSet::new(), alloc);
            for i in 0..4 {
                impls.0.add_weight(ik[i], a[i].0).map_err(harness)?;
                goals.0.add_weight(bk[i], b[i].0).map_err(harness)?;
                impl_delta.0.add_weight(ik[i], a[i].1).map_err(harness)?;
                goal_delta.0.add_weight(bk[i], b[i].1).map_err(harness)?;
            }
            let delta = bilinear_join(&impls.0, &goals.0, &impl_delta.0, &goal_delta.0).map_err(harness)?;
            let delta = guard(delta, alloc);
            let mut support = 0;
            for (i, &(old_a, da)) in a.iter().enumerate() {
                for (j, &(old_b, db)) in b.iter().enumerate() {
                    let old = if matches[i][j] { old_a * old_b } else { 0 };
                    let new = if matches[i][j] { (old_a + da) * (old_b + db) } else { 0 };
                    let want = new - old;
                    let got = delta.0.weight(&(ik[i], bk[j]));
                    oracle(got == want, || format!("weighted join delta ({i}, {j}) was {got}, expected {want}"))?;
                    support += usize::from(want != 0);
                }
            }
            oracle(delta.0.len() == support, || {
                "weighted join delta retained a zero row or emitted an unknown key".into()
            })
        }
    });
}

/// The refinement: integrating each signed edit has the same candidate columns and solver
/// answers as compiling the active declarations into a fresh World.
fn parity(tape: &Tape, plant: DbspPlant) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut state = DbspSolverState::new_in(blaze_own::testing::heap().shared());
    let mut revision = Revision::initial();
    let mut world = revision.world()?;
    let initial = initial_delta(&revision, &world)?;
    state.apply_impl_delta(&initial).map_err(harness)?.drop_with(alloc);
    let mut fast = Body::new();
    let fast_goals = all_goals(&mut fast.tys)?;
    for step in 0..=STEPS {
        buckets(&state, &world, step)?;
        let mut cold = Body::new();
        let cold_goals = all_goals(&mut cold.tys)?;
        for (i, (&a, &b)) in fast_goals.iter().zip(&cold_goals).enumerate() {
            let have = fast.incremental(&mut state, &world, a)?;
            let want = cold.cold(&world, b)?;
            oracle(have == want, || format!("step {step}, goal {i}: incremental {have:?}, cold {want:?}"))?;
            if step == 0 && i == 0 {
                oracle(have == Answer::Yes, || "the original impl did not warm a positive answer".into())?;
            }
        }
        if step == STEPS {
            break;
        }
        // Every trace starts with a retraction, so the control is caught at the first edit.
        // Later choices can insert, modify, or remove any of the concrete or blanket impls.
        let slot = if step == 0 { 0 } else { tape.index(CONSUMER, "impl slot") };
        let before = initial_delta(&revision, &world)?;
        let mut edits = Vec::new();
        if revision.slots[slot].is_some() {
            edits.push(change(&world, slot, -1)?);
        }
        revision.slots[slot] = if step == 0 {
            None
        } else {
            match revision.slots[slot] {
                Some(old) if tape.coin("modify active impl") => Some(!old),
                Some(_) => None,
                None => Some(tape.coin("new impl variant")),
            }
        };
        world = revision.world()?;
        if revision.slots[slot].is_some() {
            edits.push(change(&world, slot, 1)?);
        }
        zset_round_trip(&before, &edits)?;
        state.apply_impl_delta_with_plant(&edits, plant).map_err(harness)?.drop_with(alloc);
        if step == 0 {
            let mut cold_body = Body::new();
            let ty = self_ty(&mut cold_body.tys, 0)?;
            let goal = trait_goal(&mut cold_body.tys, trait_id(0), ty)?;
            let cold = cold_body.cold(&world, goal)?;
            oracle(cold == Answer::No, || format!("the cold answer after removing the sole impl was {cold:?}"))?;
            let retired = edits[0].row.impl_def;
            let incremental = fast.evaluate(&mut state, &world, fast_goals[0]);
            // Replay can catch the stale candidate by asking for its retired header.
            if incremental == Ok(Answer::Yes) || incremental == Err(Stop::Need(Question::ImplHeader(retired))) {
                return Err(Broke::Oracle(Invariant::Retraction { retired, incremental }));
            }
            let incremental = incremental.map_err(harness)?;
            oracle(incremental == cold, || {
                format!("after retracting the sole impl: incremental {incremental:?}, cold {cold:?}")
            })?;
        }
        for edit in &edits {
            let weight = state.index().impl_weight(edit.trait_id, edit.head, &edit.row);
            let want = i32::from(edit.weight > 0);
            oracle(weight == want, || {
                format!("incremental impl weight differs from cold after edit {step}: {edit:?} has {weight}, want {want}")
            })?;
        }
    }
    Ok(())
}

#[test]
fn dbsp_revisions_match_cold() {
    check(Config::cases(6).shrink_runs(32), |t| parity(t, DbspPlant::None));
}

#[test]
fn the_oracle_catches_forgetting_negative_retractions() {
    controls(Config::cases(1), parity);
}

#[test]
fn concrete_edit_only_invalidates_its_shape_and_trait() -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut revision = Revision::initial();
    let world = revision.world()?;
    let mut state = DbspSolverState::new_in(blaze_own::testing::heap().shared());
    let initial = initial_delta(&revision, &world)?;
    state.apply_impl_delta(&initial).map_err(harness)?.drop_with(alloc);
    let mut body = Body::new();
    let goals = matrix(&mut body.tys)?;
    let mut answers = Vec::new();
    for &goal in &goals {
        answers.push(body.incremental(&mut state, &world, goal)?);
    }
    let old = state.stats();
    revision.slots[0] = Some(true);
    let changed = revision.world()?;
    let edits = [change(&world, 0, -1)?, change(&changed, 0, 1)?];
    let affected = state.apply_impl_delta(&edits).map_err(harness)?;
    let count = affected.len();
    affected.drop_with(alloc);
    let new = state.stats();
    oracle(
        count == 1 && new.invalidated_goals == old.invalidated_goals + 1
            && new.delta_impls_applied == old.delta_impls_applied + crate::len64(edits.len()),
        || format!("a concrete header edit invalidated {count} goals, counters {old:?} -> {new:?}"),
    )?;
    let before = body.solver.stats();
    let congruence_hits = body.solver.dbsp_stats().congruence_hits;
    for (&goal, &answer) in goals[1..].iter().zip(&answers[1..]) {
        let got = body.incremental(&mut state, &changed, goal)?;
        oracle(got == answer, || format!("a disjoint goal changed from {answer:?} to {got:?}: {goal:?}"))?;
    }
    let after = body.solver.stats();
    oracle(
        after.frames == before.frames
            && after.shared_hits == before.shared_hits + crate::len64(goals.len() - 1)
            && body.solver.dbsp_stats().congruence_hits == congruence_hits,
        || format!("disjoint goals did not reuse their exact cache keys: {before:?} -> {after:?}"),
    )?;
    let got = body.incremental(&mut state, &changed, goals[0])?;
    oracle(answers[0] == Answer::Yes && got == Answer::No, || format!("edited goal answered {got:?}"))
}

#[test]
fn stale_non_impl_read_is_replaced_in_the_shared_cache() -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut revision = Revision::initial();
    let mut state = DbspSolverState::new_in(blaze_own::testing::heap().shared());
    let arena = TestArena::new(TestArenaOpts { .. });
    let mut body = Body::new_in(arena.arena().alloc());
    let ty = self_ty(&mut body.tys, 0)?;
    let goal = trait_goal(&mut body.tys, trait_id(0), ty)?;
    let initial = revision.world()?;
    let initial_delta = initial_delta(&revision, &initial)?;
    state.apply_impl_delta(&initial_delta).map_err(harness)?.drop_with(alloc);
    let expected = body.incremental(&mut state, &initial, goal)?;
    oracle(expected == Answer::Yes, || format!("initial answer was {expected:?}"))?;

    // The impl's header is identical. Changing the trait alone must fail read replay.
    revision.coinductive_t0 = true;
    let revised = revision.world()?;
    let before = body.solver.stats();
    let solved = body.incremental(&mut state, &revised, goal)?;
    let recomputed = body.solver.stats();
    oracle(
        solved == expected && recomputed.frames > before.frames && recomputed.shared_hits == before.shared_hits,
        || format!("the stale exact key reused its old reads: {before:?} -> {recomputed:?}"),
    )?;
    let hit = body.incremental(&mut state, &revised, goal)?;
    let after = body.solver.stats();
    oracle(
        hit == expected && after.frames == recomputed.frames && after.shared_hits == recomputed.shared_hits + 1,
        || format!("the fresh result did not replace the stale entry: {recomputed:?} -> {after:?}"),
    )
}

#[test]
fn impl_delta_reports_first_conflict_in_input_order() -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut state = DbspSolverState::new_in(blaze_own::testing::heap().shared());
    let mut edits: Vec<_> = (0..32u128).map(|id| ImplChange {
        trait_id: Def(100),
        head: SelfHeadKey(Shape::Bool),
        row: ImplRow {
            impl_def: Def(id),
            shape: Shape::Bool,
            polarity: ImplPolarity::Positive,
            header_digest: 0,
            fingerprint: [0; WIDTH],
        },
        weight: 1,
    }).collect();
    state.apply_impl_delta(&edits).map_err(harness)?.drop_with(alloc);
    let before = state.stats();
    for edit in &mut edits {
        edit.row.header_digest = 1;
    }
    for _ in 0..edits.len() {
        let expected = edits[0].row.impl_def;
        match state.apply_impl_delta(&edits) {
            Err(err) => assert_eq!(err, ZSetError::ConflictingImplRows { impl_def: expected }),
            Ok(invalidated) => {
                invalidated.drop_with(alloc);
                return Err(Broke::Oracle(Invariant::Other("accepted conflicting impl rows".into())));
            }
        }
        assert_eq!(state.stats(), before);
        edits.rotate_left(1);
    }
    Ok(())
}

#[test]
fn bucket_digest_identifies_candidate_rows() -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut state = DbspSolverState::new_in(blaze_own::testing::heap().shared());
    let trait_id = Def(1);
    let shape = Shape::Uint(UintTy::U8);
    let row = ImplRow {
        impl_def: Def(2),
        shape,
        polarity: ImplPolarity::Positive,
        header_digest: 0x51,
        fingerprint: [0; WIDTH],
    };
    let insert = ImplChange { trait_id, head: SelfHeadKey(shape), row, weight: 1 };
    let retract = ImplChange { weight: -1, ..insert };
    let empty = state.index().bucket_impls(trait_id, shape).digest;
    let stats = state.stats();
    let canceled = state.apply_impl_delta(&[insert, retract]).map_err(harness)?;
    let empty_delta = canceled.is_empty();
    canceled.drop_with(alloc);
    oracle(empty_delta && state.stats() == stats, || "a zero-weight batch changed the revision".into())?;
    state.apply_impl_delta(&[insert]).map_err(harness)?.drop_with(alloc);
    let original = state.index().bucket_impls(trait_id, shape).digest;
    let replacement = ImplChange { row: ImplRow { impl_def: Def(3), ..row }, ..insert };
    state.apply_impl_delta(&[retract, replacement]).map_err(harness)?.drop_with(alloc);
    let changed = state.index().bucket_impls(trait_id, shape);
    oracle(changed.impls == &[Def(3)] && original != empty && changed.digest != original, || {
        format!("bucket digest did not distinguish the empty bucket or changed candidate: {changed:?}")
    })
}

fn term_words(tys: &TestTys, ty: Ty) -> Result<Guarded<'static, cap::Vec<u32>>, Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut words = guard(cap::Vec::new(), alloc);
    with alloc = alloc { Canon::new_in(alloc).term_into(tys, &mut words.0, ty) }.map_err(harness)?;
    Ok(words)
}

#[test]
fn congruence_rollback_restores_existing_parent_classes() -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = TestTys::new();
    let alias = alias(&mut tys, 0)?;
    let value = tys.mk(TyKind::Uint(UintTy::U8)).map_err(harness)?;
    let left = wrapper(&mut tys, alias)?;
    let right = wrapper(&mut tys, value)?;
    let left = wrapper(&mut tys, left)?;
    let right = wrapper(&mut tys, right)?;
    let left_words = term_words(&tys, left)?;
    let right_words = term_words(&tys, right)?;
    let new_leaf = tys.mk(TyKind::Char).map_err(harness)?;
    let new_parent = wrapper(&mut tys, new_leaf)?;
    let new_leaf_words = term_words(&tys, new_leaf)?;
    let new_parent_words = term_words(&tys, new_parent)?;
    let mut broken = term_words(&tys, new_parent)?;
    let mut table = guard(CongruenceTable::new(), alloc);
    with alloc = alloc {
        broken.0.push(u32::MAX);
        let (left, _) = table.0.intern_canon_term(&left_words.0).map_err(harness)?;
        let (right, _) = table.0.intern_canon_term(&right_words.0).map_err(harness)?;
        let (alias, _) = table.0.intern_canon_term(&term_words(&tys, alias)?.0).map_err(harness)?;
        let (value, _) = table.0.intern_canon_term(&term_words(&tys, value)?.0).map_err(harness)?;
        oracle(left != right, || "test requires two distinct outer classes".into())?;
        let mark = table.0.checkpoint();
        table.0.merge(alias, value).map_err(harness)?;
        let merged = table.0.class_id(left);
        oracle(merged == table.0.class_id(right), || {
            "merge did not propagate through both enclosing types".into()
        })?;
        table.0.rollback(mark);
        let left_hit = table.0.intern_canon_term(&left_words.0).map_err(harness)?;
        let right_hit = table.0.intern_canon_term(&right_words.0).map_err(harness)?;
        oracle(
            !table.0.equiv(alias, value) && left_hit == (left, true) && right_hit == (right, true),
            || format!("rollback changed prior classes or hash-cons entries: {left_hit:?}, {right_hit:?}"),
        )?;
        table.0.merge(alias, value).map_err(harness)?;
        oracle(
            table.0.class_id(left) == merged && table.0.class_id(right) == merged,
            || "rollback changed the representative or removed parent links needed by remerge".into(),
        )?;
        let before_parse = table.0.checkpoint();
        let result = table.0.intern_canon_term(&broken.0);
        oracle(
            matches!(result, Err(CongruenceError::Malformed { .. })) && table.0.checkpoint() == before_parse,
            || format!("malformed term left a partial update: {result:?}"),
        )?;
        let (_, leaf_hit) = table.0.intern_canon_term(&new_leaf_words.0).map_err(harness)?;
        let (_, parent_hit) = table.0.intern_canon_term(&new_parent_words.0).map_err(harness)?;
        oracle(
            !leaf_hit && !parent_hit && table.0.class_id(left) == merged && table.0.class_id(right) == merged,
            || "malformed term leaked hash-cons entries or changed previously merged classes".into(),
        )
    }
}

/// The invariant: a solved ground projection equates already-interned outer types. A goal
/// reused through that equality stays valid only while both the answer and the proof replay.
fn projection(tape: &Tape, plant: CongruencePlant) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let index = tape.index(ADTS, "projected self type");
    let slot = PROJECT + index;
    let unrelated = (index + 1) % ADTS;
    let mut revision = Revision::initial();
    revision.slots[PROJECT] = None;
    revision.slots[slot] = Some(false);
    revision.slots[PROJECT + unrelated] = Some(true);
    let world = revision.world()?;
    let mut state = DbspSolverState::new_in(blaze_own::testing::heap().shared());
    let initial = initial_delta(&revision, &world)?;
    state.apply_impl_delta(&initial).map_err(harness)?.drop_with(alloc);
    let mut body = Body::new();
    body.solver.set_congruence_plant(plant);
    let unrelated_alias = alias(&mut body.tys, unrelated)?;
    let unrelated_value = body.tys.mk(TyKind::Uint(UintTy::U16)).map_err(harness)?;
    let unrelated_proof = goal(Pred::Projection { alias: unrelated_alias, term: unrelated_value });
    oracle(
        body.incremental(&mut state, &world, unrelated_proof)? == Answer::Yes,
        || "the unrelated Project impl did not prove its output".into(),
    )?;
    let alias = alias(&mut body.tys, index)?;
    let value = body.tys.mk(TyKind::Uint(UintTy::U8)).map_err(harness)?;
    let via_alias = wrapper(&mut body.tys, alias)?;
    let via_value = wrapper(&mut body.tys, value)?;
    let consumer = def_of("trait", "Consumer");
    let value_goal = trait_goal(&mut body.tys, consumer, via_value)?;
    let alias_goal = trait_goal(&mut body.tys, consumer, via_alias)?;
    let prove = goal(Pred::Projection { alias, term: value });
    let warmed = body.incremental(&mut state, &world, value_goal)?;
    oracle(warmed == Answer::Yes, || format!("warming the Consumer goal answered {warmed:?}"))?;
    let a = body.solver.canonical_term_id(&term_words(&body.tys, via_alias)?.0).map_err(harness)?;
    let b = body.solver.canonical_term_id(&term_words(&body.tys, via_value)?.0).map_err(harness)?;
    oracle(a != b, || "outer terms were equal before their projection was proven".into())?;
    let proof = body.incremental(&mut state, &world, prove)?;
    oracle(proof == Answer::Yes, || format!("the old Project impl answered {proof:?}"))?;
    let a = body.solver.canonical_class_id(a);
    let b = body.solver.canonical_class_id(b);
    if a != b {
        return Err(Broke::Oracle(Invariant::UpwardCongruence { left: a, right: b }));
    }

    let before = body.solver.stats();
    let hits = body.solver.dbsp_stats().congruence_hits;
    let answer = body.incremental(&mut state, &world, alias_goal)?;
    let after = body.solver.stats();
    let project = def_of("trait", "Project");
    let used = Question::Impls(project, Shape::Adt(adt_id(index)));
    let unused = Question::Impls(project, Shape::Adt(adt_id(unrelated)));
    oracle(
        answer == Answer::Yes && after.frames == before.frames && after.shared_hits == before.shared_hits + 1
            && body.solver.dbsp_stats().congruence_hits > hits
            && body.reads.iter().any(|r| r.question == used)
            && !body.reads.iter().any(|r| r.question == unused),
        || format!("the rewritten goal answered {answer:?}, counters {before:?} -> {after:?}"),
    )?;

    revision.slots[slot] = Some(true);
    let changed = revision.world()?;
    let edits = [change(&world, slot, -1)?, change(&changed, slot, 1)?];
    let affected = state.apply_impl_delta(&edits).map_err(harness)?;
    let count = affected.len();
    affected.drop_with(alloc);
    oracle(count >= 2, || format!("only {count} goals lost the old projection proof"))?;
    let frames = body.solver.stats().frames;
    let got = body.incremental(&mut state, &changed, alias_goal)?;
    let next = body.solver.canonical_term_id(&term_words(&body.tys, via_alias)?.0).map_err(harness)?;
    oracle(next != a, || "the edited revision reused an old canonical handle".into())?;
    let have = body.incremental(&mut state, &changed, prove)?;
    let updated = body.tys.mk(TyKind::Uint(UintTy::U16)).map_err(harness)?;
    let updated = body.incremental(&mut state, &changed, goal(Pred::Projection { alias, term: updated }))?;
    let mut cold = Body::new();
    let cold_alias = consumer_projection(&mut cold.tys, index, consumer)?;
    let want = cold.cold(&changed, cold_alias)?;
    oracle(
        got == want
            && got != Answer::Yes
            && have == Answer::No
            && updated == Answer::Yes
            && body.solver.stats().frames > frames,
        || {
            format!("stale projection after replacement: alias {got:?} (cold {want:?}), proofs {have:?} -> {updated:?}")
        },
    )
}

fn consumer_projection(tys: &mut TestTys, index: usize, consumer: Def) -> Result<Goal, Broke> {
    let alias = alias(tys, index)?;
    let wrapped = wrapper(tys, alias)?;
    trait_goal(tys, consumer, wrapped)
}

#[test]
fn projection_congruence_reuses_the_answer_and_retracts_its_proof() {
    check(Config::cases(4), |t| projection(t, CongruencePlant::None));
}

#[test]
fn the_oracle_catches_skipping_congruence_propagation() {
    controls(Config::cases(1), projection);
}
