//! The checker (certificates.md, "The checker"): proves a derivation against today's facts by
//! MATCHING ONLY. It never probes candidates, never binds an inference variable, never
//! backtracks: each row's goal is decoded once, each impl header named is instantiated once with
//! the arguments the row gives, and every comparison is structural equality of terms. Only
//! an erased region can match a different region without binding an inference variable.
//! A projection uses `Normalize` for an impl or `Object` for an existential binding. The
//! latter requires a child proving the parent trait. An `Object` trait step also substitutes
//! matching bindings into its supertrait and associated type obligations. Matching witnesses
//! must agree on their outputs and obligations. Projection replay refuses competitors
//! whose arguments may overlap through inference or deferred aliases. A goal compared
//! with an environment clause must equal it as written.
//!
//! # The invariant (rule 53)
//!
//! A certificate is VALID TODAY iff every question in its list answers as recorded
//! ([`crate::Questions::moved`] is `None`) AND its derivation checks against today's facts
//! ([`Checker::check`] returns [`Checked`]).
//!
//! The claim the tests raise evidence for (src/tests.rs): valid today implies the solver, run
//! today, returns the same response for the root goal. A derivation that checks proves "these
//! steps apply", which is the positive half; the negative half (that no other candidate applies
//! where the language requires one, or that the candidate the solver prefers is still this one)
//! is the question list's: every read of the solve except the content this check makes again.
//!
//! Auto rows also inspect the relevant impl heads: absence of an ambient impl is a premise
//! of the structural rule itself, even for a derivation checked without a question list.
//! [`Cost`] counts rows, headers, term comparisons and decoded words. Object trait steps
//! also sort `p` projection bindings in O(p log p), then use binary search and scan each
//! requested item's bindings. Supertrait traversal deduplicates `s` distinct trait references
//! in a tree set with O(log s) lookup and insertion time per edge.
//!
//! A back-edge from row `s` to its ancestor `t` (a later row) is allowed exactly where the
//! solver's path kind is coinductive. As a conservative filter, every row in `(s, t]`
//! must be a positive auto or coinductive trait goal or a projection. Every actual cycle must pass
//! through a coinductive trait, even when the derivation shares nested steps.

use blaze_int::{Int, idx, len32};
use blaze_own::cap::Vec as CapVec;
use blaze_own::Alloc;
use blaze_solve::SolveError;
use blaze_solve::assembly::Clause;
use blaze_solve::canon::Decode;
use blaze_solve::error::{Limit, Malformed, Met, Stop};
use blaze_solve::term::CONST_SLOT;
use blaze_solve::facts::{AdtFlags, Ask, Facts, ImplFlags, ImplHeader, ImplPolarity, Log, Portable, Question, Read, TraitFlags};
use blaze_solve::fold::{self, Inst, Scratch};
use blaze_solve::object_shape::{shape_of_ty, shape_with_principal};
use blaze_solve::term::{AliasKind, Children, Def, Lang, List, Mutbl, Polarity, Pred, Rigid, Shape, Ty, TyKind, UintTy, Var, VarKind, children, is_region};
use blaze_solve::tys::Tys;

use crate::derivation::{Builtin, RowEncoder, Step, StepId, View};
use crate::guarded::{Guarded, guard};

/// What one check did, counted.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cost {
    /// Rows checked.
    pub rows: u64,
    /// Headers inspected or instantiated: impl heads, ADT field lists, trait and alias bound lists.
    pub headers: u64,
    /// Term node pairs compared.
    pub nodes_compared: u64,
    /// Canonical words decoded (goals and arguments).
    pub words_decoded: u64,
}

/// Why a derivation does not check today. Each names the step (row) it is about; a failed
/// check is a value, never a panic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckError {
    /// The row's goal words do not decode.
    Goal { step: StepId, error: SolveError },
    /// The goal words decode to something other than exactly one predicate.
    GoalWords { step: StepId },
    /// The argument words do not decode, or hold a predicate.
    ArgWords { step: StepId },
    /// The step proves trait goals and the goal is not one (or has no self type).
    NotTrait { step: StepId },
    /// A builtin, auto, object or alias-bound step on a negative goal.
    Negative { step: StepId },
    /// The step proves projections and the goal is not `<.. as Trait>::A == U`.
    NotProjection { step: StepId },
    /// The impl is of another trait, or its header instantiated with the row's arguments is
    /// not the goal.
    HeaderMismatch { step: StepId, impl_: Def },
    Polarity { step: StepId, impl_: Def },
    /// The world has no such impl today.
    UnknownImpl { step: StepId, impl_: Def },
    ArgCount { step: StepId, want: u32, have: usize },
    NestedCount { step: StepId, want: usize, have: u32 },
    /// The nested step at position `clause` does not prove that clause.
    NestedMismatch { step: StepId, clause: u32 },
    EnvIndex { step: StepId, index: u32, len: usize },
    /// The environment's clause does not hold the goal.
    EnvMismatch { step: StepId, index: u32 },
    /// A clause under `for<..>` (not checked by matching yet).
    HigherRanked { step: StepId },
    /// The builtin rule does not give this goal.
    Builtin { step: StepId, rule: Builtin },
    /// The trait is not auto, or the self type has no structural auto impl.
    NotAuto { step: StepId },
    ObjectBound { step: StepId, index: u32 },
    /// An existential projection has incompatible arguments, value or ambiguous witnesses.
    ObjectProjections { step: StepId },
    AliasBound { step: StepId, index: u32 },
    /// The associated item is missing, of another trait, or a `default` (specializable) value.
    Assoc { step: StepId, item: Def },
    /// The impl's value for the projection is not the goal's term.
    Projection { step: StepId },
    /// A back-edge whose goal is not its target's.
    BackEdgeGoal { step: StepId, target: StepId },
    /// A back-edge that closes a cycle the language does not allow (an inductive one).
    InductiveCycle { step: StepId },
    /// A fact the world lacks today.
    Need { step: StepId, question: Question },
    /// The solver's own failure while instantiating (a bound, malformed input).
    Solve { step: StepId, error: SolveError },
}

impl core::fmt::Display for CheckError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "blaze-cert: the derivation does not check: {self:?}")
    }
}

impl core::error::Error for CheckError {}

/// Records solver fact reads in the certificate's allocator.
pub(crate) struct FactReads<'a>(Guarded<'a, CapVec<Read>>);

impl<'a> FactReads<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self(guard(CapVec::new(), alloc))
    }

    pub(crate) fn clear(&mut self) {
        self.0.get_mut().clear();
    }

    fn as_slice(&self) -> &[Read] {
        self.0.as_slice()
    }
}

impl Log for FactReads<'_> {
    fn note(&mut self, read: Read) -> Result<(), SolveError> {
        self.0.push(read);
        Ok(())
    }
}

impl core::fmt::Debug for FactReads<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_slice(), f)
    }
}

/// The proof that a derivation checked against the facts it was handed (rule 74): the only
/// thing a later consumer (the question list, a cache that keeps certificates) accepts. Only
/// [`Checker::check`] makes one.
#[derive(Debug)]
pub struct Checked<'d, 'a> {
    view: View<'d>,
    reads: FactReads<'a>,
    cost: Cost,
}

impl<'d, 'a> Checked<'d, 'a> {
    pub fn view(&self) -> View<'d> {
        self.view
    }

    /// The reads the check made, through the solver's recorder: the content it rests on.
    pub fn reads(&self) -> &[Read] {
        self.reads.as_slice()
    }

    pub fn cost(&self) -> Cost {
        self.cost
    }
}

/// The scratch tables a step uses.
struct Work<'a> {
    scratch: Scratch<'a>,
    list: Guarded<'a, CapVec<Ty>>,
    cons: Guarded<'a, CapVec<Ty>>,
    pairs: Guarded<'a, CapVec<(Ty, Ty)>>,
}

/// The checker's reusable state, in the allocator the caller names.
pub struct Checker<'a> {
    alloc: Alloc<'a>,
    /// One decoder for the whole certificate: canonical variable `i` is one fresh variable in
    /// every row.
    decode: Decode<'a>,
    encoder: RowEncoder<'a>,
    words: Guarded<'a, CapVec<u32>>,
    terms: Guarded<'a, CapVec<Ty>>,
    goals: Guarded<'a, CapVec<Pred>>,
    expected: Guarded<'a, CapVec<Pred>>,
    /// Per row: 1 a projection, 2 an auto or coinductive trait's goal, 3 anything else.
    class: Guarded<'a, CapVec<u8>>,
    forced: Guarded<'a, CapVec<u32>>,
    /// Nonzero for rows depending on a back-edge, then reused for walk stamps.
    cycle_marks: Guarded<'a, CapVec<u32>>,
    work: Work<'a>,
}

const PROJECTION: u8 = 1;
const COINDUCTIVE: u8 = 2;
const FORCED: u8 = 3;

fn stop(step: StepId, s: Stop) -> CheckError {
    match s {
        Stop::Need(Question::ImplHeader(i)) => CheckError::UnknownImpl { step, impl_: i },
        Stop::Need(question) => CheckError::Need { step, question },
        Stop::Error(error) => CheckError::Solve { step, error },
    }
}

fn solve(step: StepId) -> impl Fn(SolveError) -> CheckError {
    move |error| CheckError::Solve { step, error }
}

fn check_impl_header(step: StepId, impl_: Def, trait_: Def, h: ImplHeader<'_>) -> Result<(), CheckError> {
    if h.trait_ != trait_ || h.flags.has(ImplFlags::SCOPED) {
        return Err(CheckError::HeaderMismatch { step, impl_ });
    }
    if h.where_clause_bounds.iter().any(|&b| b != 0) {
        return Err(CheckError::HigherRanked { step });
    }
    Ok(())
}

/// A row's rule as the checker and the emitter share it ([`Checker::apply_rule`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowRule {
    Impl(Def),
    Normalize(Def),
    Env(u32),
    Builtin(Builtin),
    Auto,
    Object(u32),
    AliasBound(u32),
}


impl<'a> Checker<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Checker<'a> {
        Checker {
            alloc,
            decode: Decode::new_in(alloc),
            encoder: RowEncoder::new_in(alloc),
            words: guard(CapVec::new(), alloc),
            terms: guard(CapVec::new(), alloc),
            goals: guard(CapVec::new(), alloc),
            expected: guard(CapVec::new(), alloc),
            class: guard(CapVec::new(), alloc),
            forced: guard(CapVec::new(), alloc),
            cycle_marks: guard(CapVec::new(), alloc),
            work: Work {
                scratch: Scratch::new_in(alloc),
                list: guard(CapVec::new(), alloc),
                cons: guard(CapVec::new(), alloc),
                pairs: guard(CapVec::new(), alloc),
            },
        }
    }

    /// Checks `view` against `facts` and the elaborated environment `env` (the clauses an
    /// `Env` step's index names; the certificate is keyed by it). The goals are decoded into
    /// `tys`; a caller that wants the arena back takes a snapshot first. Every fact is read
    /// through the solver's recorder, so the check's reads are recorded as the solver's are.
    pub fn check<'d, T: Tys, F: Facts>(&mut self, view: View<'d>, tys: &mut T, facts: &F, env: &[Clause]) -> Result<Checked<'d, 'a>, CheckError> {
        let ask = Ask::new(facts);
        let mut reads = FactReads::new(self.alloc);
        let mut cost = Cost::default();
        // A fresh numbering: the last check's variables were of its own arena.
        self.decode.reset();
        self.encoder.reset();
        self.goals.get_mut().clear();
        self.class.get_mut().clear();
        self.cycle_marks.get_mut().clear();
        for row in 0..view.rows() {
            let step = StepId(row);
            cost.rows += 1;
            let goal = self.decode_goal(tys, view, step, &mut cost)?;
            with alloc = self.alloc {
                self.goals.get_mut().push(goal);
            }
            let class = class_of(&ask, &mut reads, goal).map_err(|s| stop(step, s))?;
            with alloc = self.alloc {
                self.class.get_mut().push(class);
            }
            let rule = match view.step(step) {
                // Checked once every row is decoded: its target is a later row.
                Step::Coinductive { .. } => {
                    with alloc = self.alloc {
                        self.cycle_marks.get_mut().push(1);
                    }
                    continue;
                }
                Step::Impl { impl_, args } => {
                    self.decode_args(tys, args, step, &mut cost)?;
                    RowRule::Impl(impl_)
                }
                Step::Normalize { impl_, args } => {
                    self.decode_args(tys, args, step, &mut cost)?;
                    RowRule::Normalize(impl_)
                }
                Step::Env { clause } => RowRule::Env(clause),
                Step::Builtin(rule) => RowRule::Builtin(rule),
                Step::Auto => RowRule::Auto,
                Step::Object { bound } => RowRule::Object(bound),
                Step::AliasBound { bound } => RowRule::AliasBound(bound),
            };
            self.apply_rule(tys, &ask, &mut reads, env, step, goal, rule, &mut cost)?;
            self.nested_are(tys, view, step, &mut cost)?;
        }
        self.cycles(tys, view, &mut cost)?;
        Ok(Checked { view, reads, cost })
    }

    /// The row `step` proving `goal` by `rule` applies, and `self.expected` is its nested goals
    /// in order. `Impl` and `Normalize` take their arguments from `self.terms`. The one home of
    /// each rule's check: the checker runs it per row, the emitter (emit.rs) runs it to build
    /// the row, so a built row's nested steps are what the check will compare by construction.
    pub(crate) fn apply_rule<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        reads: &mut FactReads<'a>,
        env: &[Clause],
        step: StepId,
        goal: Pred,
        rule: RowRule,
        cost: &mut Cost,
    ) -> Result<(), CheckError> {
        self.expected.get_mut().clear();
        // These rules can discharge a goal without comparing all of its terms.
        // Check their signatures on the same walk used for structural matching.
        if matches!(rule, RowRule::Builtin(_) | RowRule::Object(_) | RowRule::Auto | RowRule::Normalize(_)) {
            if !(with alloc = self.alloc {
                same_pred(tys, goal, goal, self.work.pairs.get_mut(), cost)
            }).map_err(solve(step))? {
                return Err(CheckError::GoalWords { step });
            }
        }
        if matches!(rule, RowRule::Impl(_) | RowRule::Normalize(_)) {
            // A generic can be unused by the header and all nested predicates.
            for &arg in self.terms.iter() {
                if !(with alloc = self.alloc {
                    same(tys, arg, arg, self.work.pairs.get_mut(), cost)
                }).map_err(solve(step))? {
                    return Err(CheckError::GoalWords { step });
                }
            }
        }
        match rule {
            RowRule::Impl(impl_) => {
                let Pred::Trait { trait_, args: gargs, polarity } = goal else { return Err(CheckError::NotTrait { step }) };
                let h = ask.impl_header(reads, impl_).map_err(|s| stop(step, s))?;
                cost.headers += 1;
                check_impl_header(step, impl_, trait_, h)?;
                if !matches!((h.polarity, polarity), (ImplPolarity::Positive, Polarity::Positive) | (ImplPolarity::Negative, Polarity::Negative)) {
                    return Err(CheckError::Polarity { step, impl_ });
                }
                if len32(self.terms.len()) != Ok(h.generics) {
                    return Err(CheckError::ArgCount { step, want: h.generics, have: self.terms.len() });
                }
                let w = &mut self.work;
                let header = with alloc = self.alloc { import_list(tys, &mut w.scratch, h.portable, h.args, self.terms.as_slice(), w.list.get_mut()) }.map_err(solve(step))?;
                if !(with alloc = self.alloc {
                    same_list(tys, header, gargs, w.pairs.get_mut(), cost)
                }).map_err(solve(step))? {
                    return Err(CheckError::HeaderMismatch { step, impl_ });
                }
                for &p in h.where_clauses {
                    let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, h.portable, p, self.terms.as_slice(), w.list.get_mut()) }.map_err(solve(step))?;
                    with alloc = self.alloc {
                        self.expected.get_mut().push(p);
                    }
                }
            }
            RowRule::Normalize(impl_) => self.by_normalize(tys, ask, reads, step, goal, impl_, cost)?,
            RowRule::Env(clause) => {
                let Some(c) = env.get(idx(clause)) else { return Err(CheckError::EnvIndex { step, index: clause, len: env.len() }) };
                if c.bound != 0 {
                    return Err(CheckError::HigherRanked { step });
                }
                if !(with alloc = self.alloc {
                    same_pred(tys, c.pred, goal, self.work.pairs.get_mut(), cost)
                }).map_err(solve(step))? {
                    return Err(CheckError::EnvMismatch { step, index: clause });
                }
            }
            RowRule::Builtin(rule) => self.by_builtin(tys, ask, reads, step, goal, rule, cost)?,
            RowRule::Auto => self.by_auto(tys, ask, reads, step, goal, cost)?,
            RowRule::Object(bound) => self.by_object(tys, ask, reads, step, goal, bound, cost)?,
            RowRule::AliasBound(bound) => self.by_alias_bound(tys, ask, reads, step, goal, bound, cost)?,
        }
        Ok(())
    }

    /// The arguments [`Checker::apply_rule`] reads for an `Impl` or `Normalize` row.
    pub(crate) fn set_terms(&mut self, args: &[Ty]) {
        self.terms.get_mut().clear();
        with alloc = self.alloc {
            self.terms.get_mut().extend_from_slice(args);
        }
    }

    /// The nested goals the last [`Checker::apply_rule`] gave, in order.
    pub(crate) fn expected(&self) -> &[Pred] {
        self.expected.as_slice()
    }

    fn decode_words<T: Tys>(
        &mut self,
        tys: &mut T,
        words: crate::derivation::Words<'_>,
        step: StepId,
        cost: &mut Cost,
    ) -> Result<Option<Pred>, CheckError> {
        self.words.get_mut().clear();
        with alloc = self.alloc {
            words.copy_into(self.words.get_mut());
        }
        cost.words_decoded += self.words.len().widen_to::<u64>();
        self.decode.run(tys, self.words.as_slice()).map_err(|error| CheckError::Goal { step, error })
    }

    fn decode_goal<T: Tys>(&mut self, tys: &mut T, view: View<'_>, step: StepId, cost: &mut Cost) -> Result<Pred, CheckError> {
        let p = self.decode_words(tys, view.goal(step), step, cost)?;
        let goal = p.ok_or(CheckError::GoalWords { step })?;
        if self.decode.take_ty().is_some() {
            return Err(CheckError::GoalWords { step });
        }
        // Decode retains a separate list stack across calls. A stray list can
        // otherwise supply a missing operand in a later row. Check the entire
        // canonical encoding, keeping variable numbering across the same rows.
        let (encoded, _) = self.encoder.encode(tys, Some(goal), &[]).map_err(solve(step))?;
        if encoded != self.words.as_slice() {
            return Err(CheckError::GoalWords { step });
        }
        Ok(goal)
    }

    /// The row's argument terms into `self.terms`, in order.
    fn decode_args<T: Tys>(&mut self, tys: &mut T, args: crate::derivation::Words<'_>, step: StepId, cost: &mut Cost) -> Result<(), CheckError> {
        let p = self.decode_words(tys, args, step, cost)?;
        self.terms.get_mut().clear();
        while let Some(t) = self.decode.take_ty() {
            with alloc = self.alloc {
                self.terms.get_mut().push(t);
            }
        }
        self.terms.get_mut().reverse();
        if p.is_some() {
            return Err(CheckError::ArgWords { step });
        }
        let (encoded, _) = self.encoder.encode(tys, None, self.terms.as_slice()).map_err(solve(step))?;
        if encoded != self.words.as_slice() {
            return Err(CheckError::ArgWords { step });
        }
        Ok(())
    }

    /// The row's nested steps are exactly `self.expected`, in order.
    fn nested_are<T: Tys>(&mut self, tys: &T, view: View<'_>, step: StepId, cost: &mut Cost) -> Result<(), CheckError> {
        let have = view.nested_len(step);
        if len32(self.expected.len()) != Ok(have) {
            return Err(CheckError::NestedCount { step, want: self.expected.len(), have });
        }
        let mut mark = 0u32;
        for (clause, (child, &want)) in (0u32..).zip(view.nested(step).zip(self.expected.iter())) {
            // `child < step` (View::read): decoded already.
            let &got = self.goals.as_slice().get(idx(child.0)).ok_or(CheckError::NestedMismatch { step, clause })?;
            // Erasure is not transitive. A recursive assumption must match
            // exactly throughout its use, including shared intermediate rows.
            let &recursive = self.cycle_marks.as_slice().get(idx(child.0)).ok_or(CheckError::NestedMismatch { step, clause })?;
            mark |= recursive;
            let regions = if recursive == 0 { RegionEq::ErasedWildcard } else { RegionEq::Exact };
            if !(with alloc = self.alloc {
                same_pred_with(tys, want, got, regions, self.work.pairs.get_mut(), cost)
            }).map_err(solve(step))? {
                return Err(CheckError::NestedMismatch { step, clause });
            }
        }
        with alloc = self.alloc {
            self.cycle_marks.get_mut().push(mark);
        }
        Ok(())
    }

    /// Check ancestry on nested edges alone. For projection targets also search
    /// the projection-only graph, including other back-edges: a return path there
    /// is an unguarded cycle. A coinductive sibling in the interval proves nothing.
    fn reaches_back(
        &mut self, view: View<'_>, target: StepId, back: StepId, projections_only: bool, fuel: &mut usize,
    ) -> Result<bool, CheckError> {
        let bad = CheckError::InductiveCycle { step: back };
        // Two distinct nonzero stamps per row, bounded by 2 * MAX_ROWS.
        let stamp = 2 * back.0 + 1 + u32::from(projections_only);
        self.words.get_mut().clear();
        with alloc = self.alloc {
            self.words.get_mut().push(target.0);
        }
        while let Some(row) = self.words.get_mut().pop() {
            let here = StepId(row);
            let jump = if projections_only {
                if let Step::Coinductive { target } = view.step(here) { Some(target) } else { None }
            } else {
                None
            };
            for child in view.nested(here).chain(jump) {
                *fuel = (*fuel).checked_sub(1).ok_or(CheckError::Solve {
                    step: back, error: SolveError::Limit(Limit::Walk),
                })?;
                if child == back {
                    return Ok(true);
                }
                if projections_only {
                    if self.class.as_slice().get(idx(child.0)) != Some(&PROJECTION) {
                        continue;
                    }
                } else if child.0 < back.0 {
                    // Nested references strictly decrease.
                    continue;
                }
                let seen = self.cycle_marks.get_mut().get_mut(idx(child.0)).ok_or(bad)?;
                if *seen != stamp {
                    *seen = stamp;
                    with alloc = self.alloc {
                        self.words.get_mut().push(child.0);
                    }
                }
            }
        }
        Ok(false)
    }

    fn cycles<T: Tys>(&mut self, tys: &T, view: View<'_>, cost: &mut Cost) -> Result<(), CheckError> {
        self.forced.get_mut().clear();
        self.cycle_marks.get_mut().clear();
        let mut f = 0u32;
        with alloc = self.alloc {
            self.forced.get_mut().push(0);
        }
        for &k in self.class.iter() {
            f += u32::from(k == FORCED);
            with alloc = self.alloc {
                self.forced.get_mut().push(f);
                self.cycle_marks.get_mut().push(0);
            }
        }
        // Bound the total work even for many overlapping walks on a shared DAG.
        let mut fuel = fold::MAX_WALK;
        for row in 0..view.rows() {
            let step = StepId(row);
            let Step::Coinductive { target } = view.step(step) else { continue };
            let bad = CheckError::BackEdgeGoal { step, target };
            let &g = self.goals.as_slice().get(idx(row)).ok_or(bad)?;
            let &t = self.goals.as_slice().get(idx(target.0)).ok_or(bad)?;
            if !(with alloc = self.alloc {
                same_pred_with(tys, g, t, RegionEq::Exact, self.work.pairs.get_mut(), cost)
            }).map_err(solve(step))? {
                return Err(CheckError::BackEdgeGoal { step, target });
            }
            let (lo, hi) = (idx(row) + 1, idx(target.0) + 1);
            let inductive = CheckError::InductiveCycle { step };
            if self.forced.as_slice().get(hi).ok_or(inductive)? != self.forced.as_slice().get(lo).ok_or(inductive)?
                || !self.reaches_back(view, target, step, false, &mut fuel)?
                || (self.class.as_slice().get(idx(row)) == Some(&PROJECTION)
                    && self.reaches_back(view, target, step, true, &mut fuel)?)
            {
                return Err(inductive);
            }
        }
        Ok(())
    }

    fn by_normalize<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        reads: &mut FactReads<'a>,
        step: StepId,
        goal: Pred,
        impl_: Def,
        cost: &mut Cost,
    ) -> Result<(), CheckError> {
        let (alias, term) = match goal {
            Pred::Projection { alias, term } | Pred::NormalizesTo { alias, term } => (alias, term),
            Pred::Trait { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
            | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
            | Pred::DynCompatible(_) | Pred::HostEffect { .. } | Pred::ConstHolds { .. }
            | Pred::ForFields { .. } | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => {
                return Err(CheckError::NotProjection { step });
            }
        };
        let TyKind::Alias(_, AliasKind::Projection, item, aargs) = tys.kind(tys.shallow_resolve(alias)) else {
            return Err(CheckError::NotProjection { step });
        };
        let ad = ask.assoc(reads, item).map_err(|s| stop(step, s))?;
        let Some(tr) = ad.trait_ else { return Err(CheckError::Assoc { step, item }) };
        let h = ask.impl_header(reads, impl_).map_err(|s| stop(step, s))?;
        cost.headers += 1;
        check_impl_header(step, impl_, tr, h)?;
        if h.polarity != ImplPolarity::Positive {
            return Err(CheckError::Polarity { step, impl_ });
        }
        if len32(self.terms.len()) != Ok(h.generics) {
            return Err(CheckError::ArgCount { step, want: h.generics, have: self.terms.len() });
        }
        if ad.parent_generics.checked_add(ad.own_generics) != Some(aargs.len) {
            return Err(CheckError::Assoc { step, item });
        }
        let w = &mut self.work;
        let header = with alloc = self.alloc { import_list(tys, &mut w.scratch, h.portable, h.args, self.terms.as_slice(), w.list.get_mut()) }.map_err(solve(step))?;
        if header.len != ad.parent_generics {
            return Err(CheckError::HeaderMismatch { step, impl_ });
        }
        for i in 0..header.len {
            let (x, y) = (tys.list_get(header, i), tys.list_get(aargs, i));
            if !(with alloc = self.alloc {
                same(tys, x, y, w.pairs.get_mut(), cost)
            }).map_err(solve(step))? {
                return Err(CheckError::HeaderMismatch { step, impl_ });
            }
        }
        let Some(ia) = h.assoc.iter().find(|a| a.trait_item == item) else { return Err(CheckError::Assoc { step, item }) };
        if ia.is_default || ia.own_generics != ad.own_generics {
            return Err(CheckError::Assoc { step, item });
        }
        // The value is over the impl's generics, then the item's own (the alias's tail).
        w.cons.get_mut().clear();
        with alloc = self.alloc {
            w.cons.get_mut().extend_from_slice(self.terms.as_slice());
        }
        for i in ad.parent_generics..aargs.len {
            with alloc = self.alloc {
                w.cons.get_mut().push(tys.list_get(aargs, i));
            }
        }
        let value = fold::import(tys, &mut w.scratch, h.portable, ia.value, Inst { args: w.cons.as_slice(), bound: &[] }).map_err(solve(step))?;
        if !(with alloc = self.alloc {
            same(tys, value, term, w.pairs.get_mut(), cost)
        }).map_err(solve(step))? {
            return Err(CheckError::Projection { step });
        }
        for &p in h.where_clauses {
            let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, h.portable, p, self.terms.as_slice(), w.list.get_mut()) }.map_err(solve(step))?;
            with alloc = self.alloc {
                self.expected.get_mut().push(p);
            }
        }
        Ok(())
    }

    /// The expected nested goals `trait_(t)` for each constituent in `self.work.cons`.
    fn constituent_goals<T: Tys>(&mut self, tys: &mut T, step: StepId, trait_: Def) -> Result<(), CheckError> {
        for &t in self.work.cons.iter() {
            let args = tys.mk_list(&[t]).map_err(solve(step))?;
            with alloc = self.alloc {
                self.expected.get_mut().push(Pred::Trait { trait_, args, polarity: Polarity::Positive });
            }
        }
        Ok(())
    }

    fn by_builtin<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        reads: &mut FactReads<'a>,
        step: StepId,
        goal: Pred,
        rule: Builtin,
        cost: &mut Cost,
    ) -> Result<(), CheckError> {
        let (trait_, self_ty, args) = trait_self(tys, goal, step)?;
        let td = ask.trait_def(reads, trait_).map_err(|s| stop(step, s))?;
        let k = tys.kind(self_ty);
        // Error recovery still respects the arity of known unary lang items.
        let unary = rule != Builtin::Error || unary_lang(td.lang);
        if non_type(k).is_some() || (unary && args.len != 1) {
            return Err(CheckError::Builtin { step, rule });
        }
        let w = &mut self.work;
        w.cons.get_mut().clear();
        let holds = match rule {
            Builtin::Sized | Builtin::MetaSized => {
                let meta = rule == Builtin::MetaSized;
                let lang = if meta { Lang::MetaSized } else { Lang::Sized };
                td.lang == Some(lang) && (with alloc = self.alloc {
                    sizedness(tys, ask, reads, w, k, meta, cost)
                }).map_err(|s| stop(step, s))?
            }
            Builtin::CopyClone => matches!(td.lang, Some(Lang::Copy | Lang::Clone)) && (with alloc = self.alloc {
                copy_clone(tys, k, w.cons.get_mut())
            }),
            Builtin::Tuple => td.lang == Some(Lang::Tuple) && matches!(k, TyKind::Tuple(_)),
            Builtin::FnPtr => td.lang == Some(Lang::FnPtrTrait) && matches!(k, TyKind::FnPtr(..)),
            Builtin::PointeeSized => td.lang == Some(Lang::PointeeSized),
            Builtin::AnyType => matches!(td.lang, Some(Lang::Pointee | Lang::DiscriminantKind | Lang::Destruct)),
            Builtin::Error => matches!(k, TyKind::Error),
        };
        if !holds {
            return Err(CheckError::Builtin { step, rule });
        }
        self.constituent_goals(tys, step, trait_)
    }

    fn by_auto<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        reads: &mut FactReads<'a>,
        step: StepId,
        goal: Pred,
        cost: &mut Cost,
    ) -> Result<(), CheckError> {
        let (trait_, self_ty, gargs) = trait_self(tys, goal, step)?;
        let refuse = CheckError::NotAuto { step };
        if gargs.len != 1 {
            return Err(refuse);
        }
        let td = ask.trait_def(reads, trait_).map_err(|s| stop(step, s))?;
        let k = tys.kind(self_ty);
        if !td.flags.has(TraitFlags::AUTO) || (matches!(k, TyKind::Coroutine(..)) && td.lang == Some(Lang::Unpin)) {
            return Err(refuse);
        }
        // Opaques use their own bounds instead of the rigid type's impl exclusion.
        if !matches!(k, TyKind::Alias(_, AliasKind::Opaque, ..)) {
            let shape = shape_of_ty(tys, self_ty).ok_or(refuse)?;
            if matches!(shape, Shape::AnyInt | Shape::AnyFloat | Shape::Blanket | Shape::Dynamic(_) | Shape::Foreign(_)) {
                return Err(refuse);
            }
            let base = if let TyKind::Pat(b, _) = k { shape_of_ty(tys, b) } else { None };
            if possible_impl(ask, reads, trait_, shape, base, cost).map_err(|s| stop(step, s))? {
                return Err(refuse);
            }
        }
        self.work.cons.get_mut().clear();
        if unconditional_unpin(k, td.lang) {
            return Ok(());
        }
        if matches!(k, TyKind::RawPtr(..)) && matches!(td.lang, Some(Lang::Send | Lang::Sync)) {
            return Err(refuse);
        }
        let constituent = if matches!(k, TyKind::Ref(_, _, Mutbl::Not)) && td.lang == Some(Lang::Send) {
            ask.lang(reads, Lang::Sync).map_err(|s| stop(step, s))?.ok_or(refuse)?
        } else {
            trait_
        };
        if !(with alloc = self.alloc {
            auto_constituents(tys, ask, reads, &mut self.work, k, trait_, td.lang, cost)
        }).map_err(|s| stop(step, s))? {
            return Err(refuse);
        }
        self.constituent_goals(tys, step, constituent)
    }

    fn by_object<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        reads: &mut FactReads<'a>,
        step: StepId,
        goal: Pred,
        bound: u32,
        cost: &mut Cost,
    ) -> Result<(), CheckError> {
        let refuse = CheckError::ObjectBound { step, index: bound };
        if let Pred::Projection { alias, term } = goal {
            let TyKind::Alias(_, AliasKind::Projection, item, args) = tys.kind(tys.shallow_resolve(alias)) else {
                return Err(CheckError::NotProjection { step });
            };
            let ad = ask.assoc(reads, item).map_err(|s| stop(step, s))?;
            let Some(trait_) = ad.trait_ else { return Err(CheckError::Assoc { step, item }) };
            let parent = args.len.checked_sub(ad.own_generics).ok_or(refuse)?;
            if ad.kind != blaze_solve::facts::AssocKind::Type || ad.parent_generics == 0 || parent < ad.parent_generics {
                return Err(refuse);
            }
            let self_ty = tys.shallow_resolve(tys.list_get(args, 0));
            let preds = object_predicates(tys, ask, reads, step, self_ty, bound, cost)?;
            let TyKind::ExProj(d, binding, value) = tys.kind(tys.list_get(preds, bound)) else { return Err(refuse) };
            if d != item {
                return Err(refuse);
            }
            let w = &mut self.work;
            let bad = CheckError::ObjectProjections { step };
            if non_type(tys.kind(tys.shallow_resolve(term))).is_some()
                || non_type(tys.kind(tys.shallow_resolve(value))).is_some()
            {
                return Err(bad);
            }
            for i in 0..preds.len {
                let TyKind::ExProj(other, slots, output) = tys.kind(tys.list_get(preds, i)) else { continue };
                if i == bound || other != item {
                    continue;
                }
                // Identical argument lists impose the same constraints even
                // when they share inference variables or deferred aliases.
                if slots != binding && uncertain_object_args(tys, args, slots) {
                    return Err(bad);
                }
                let matches = with alloc = self.alloc {
                    object_args(tys, args, slots, 0, None, w.pairs.get_mut(), cost)
                }.map_err(solve(step))?.is_some();
                if matches && !(with alloc = self.alloc {
                    same_with(tys, output, value, RegionEq::Exact, w.pairs.get_mut(), cost)
                }).map_err(solve(step))? {
                    return Err(bad);
                }
            }
            let start = with alloc = self.alloc {
                object_args(tys, args, binding, 0, None, w.pairs.get_mut(), cost)
            }.map_err(solve(step))?.ok_or(bad)?;
            let extra = parent - ad.parent_generics;
            let principal = tys.kind(tys.list_get(preds, 0));
            if extra != 0 {
                let TyKind::ExTrait(pd, slots) = principal else { return Err(bad) };
                if pd != trait_ || slots.len != parent - 1 || lifetime_prefix(tys, slots) != extra
                    || !(1..=extra).all(|i| is_region(tys.kind(tys.list_get(args, i))))
                {
                    return Err(bad);
                }
            }
            if let TyKind::ExTrait(pd, slots) = principal {
                if pd == trait_ {
                    let n = lifetime_prefix(tys, slots);
                    if (start != 0 && start != n) || n > binding.len {
                        return Err(bad);
                    }
                    for i in 0..n {
                        if !(with alloc = self.alloc {
                            same(tys, tys.list_get(slots, i), tys.list_get(binding, i), w.pairs.get_mut(), cost)
                        }).map_err(solve(step))? {
                            return Err(bad);
                        }
                    }
                }
            }
            if !(with alloc = self.alloc { same(tys, term, value, w.pairs.get_mut(), cost) }).map_err(solve(step))? {
                return Err(bad);
            }
            // The solver's via-only goal still needs a proof. Keep GAT arguments out of it.
            with alloc = self.alloc { list_into(tys, args, w.list.get_mut()) };
            let args = tys.mk_list(w.list.as_slice().get(..idx(parent)).ok_or(bad)?).map_err(solve(step))?;
            with alloc = self.alloc {
                self.expected.get_mut().push(Pred::Trait { trait_, args, polarity: Polarity::Positive });
            }
            return Ok(());
        }
        let (trait_, self_ty, gargs) = trait_self(tys, goal, step)?;
        let td = ask.trait_def(reads, trait_).map_err(|s| stop(step, s))?;
        cost.headers += 1;
        if matches!(td.lang, Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized))
            || (unary_lang(td.lang) && gargs.len != 1)
        {
            return Err(refuse);
        }
        let preds = object_predicates(tys, ask, reads, step, self_ty, bound, cost)?;
        let w = &mut self.work;
        let selected = tys.kind(tys.list_get(preds, bound));
        let auto = matches!(selected, TyKind::ExAuto(d) if d == trait_ && gargs.len == 1);
        if !auto && !(bound == 0 && matches!(selected, TyKind::ExTrait(..))) {
            return Err(refuse);
        }
        let mut witnesses = guard(CapVec::new(), self.alloc);
        if auto {
            with alloc = self.alloc { witnesses.get_mut().push(gargs) };
        }
        // Assembly always elaborates the principal, even for an explicit auto bound.
        if let TyKind::ExTrait(d, l) = tys.kind(tys.list_get(preds, 0)) {
            w.list.get_mut().clear();
            with alloc = self.alloc {
                w.list.get_mut().push(self_ty);
                for i in 0..l.len {
                    w.list.get_mut().push(tys.list_get(l, i));
                }
            }
            let principal = tys.mk_list(w.list.as_slice()).map_err(solve(step))?;
            with alloc = self.alloc {
                object_supertraits(tys, ask, reads, step, w, (d, principal), (trait_, gargs), witnesses.get_mut(), cost)
            }?;
        }
        if witnesses.is_empty() {
            return Err(refuse);
        }
        let mut bindings = guard(CapVec::new(), self.alloc);
        for i in 0..preds.len {
            if let TyKind::ExProj(d, args, term) = tys.kind(tys.list_get(preds, i)) {
                with alloc = self.alloc { bindings.get_mut().push((d, args, term)) };
            }
        }
        bindings.get_mut().as_mut_slice().sort_unstable_by_key(|b| b.0);
        for (i, &witness) in witnesses.iter().enumerate() {
            let base = self.expected.len();
            with alloc = self.alloc { list_into(tys, witness, w.list.get_mut()) };
            let (_, tail) = w.list.as_slice().split_first().ok_or(refuse)?;
            let n = tail.iter().take_while(|&&t| is_region(tys.kind(t))).count();
            if idx(td.generics) != w.list.len() - n || tail.iter().skip(n).any(|&t| is_region(tys.kind(t))) {
                return Err(refuse);
            }
            // `step_object`: the trait's supertraits, then its non-generic associated types' bounds,
            // over the assumption's arguments.
            for &p in td.supertraits {
                let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, td.portable, p, w.list.as_slice(), w.cons.get_mut()) }.map_err(solve(step))?;
                with alloc = self.alloc {
                    self.expected.get_mut().push(p);
                }
            }
            for at in td.assoc {
                if at.own_generics != 0 {
                    continue;
                }
                let s = idx(at.bounds_start);
                let e = idx(at.bounds_start.checked_add(at.bounds_len).ok_or(refuse)?);
                let Some(bs) = td.item_bounds.get(s..e) else { return Err(CheckError::Solve { step, error: SolveError::Malformed(bad_pred()) }) };
                for &p in bs {
                    let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, td.portable, p, w.list.as_slice(), w.cons.get_mut()) }.map_err(solve(step))?;
                    with alloc = self.alloc {
                        self.expected.get_mut().push(p);
                    }
                }
            }
            if !bindings.is_empty() {
                for at in td.assoc {
                    for &(_, args, _) in object_bindings(bindings.as_slice(), at.def).map_err(solve(step))? {
                        if at.own_generics == 0 && idx(args.len) != tail.len() {
                            return Err(CheckError::ObjectProjections { step });
                        }
                        // list_into copied exactly witness.len entries, including self.
                        for (i, &slot) in (0..witness.len).zip(tail) {
                            if !is_region(tys.kind(slot)) {
                                break;
                            }
                            if i >= args.len || !(with alloc = self.alloc {
                                same(tys, slot, tys.list_get(args, i), w.pairs.get_mut(), cost)
                            }).map_err(solve(step))? {
                                return Err(CheckError::ObjectProjections { step });
                            }
                        }
                    }
                }
                for p in self.expected.get_mut().iter_mut().skip(base) {
                    with alloc = self.alloc {
                        replace_object_projections(tys, w, self_ty, bindings.as_slice(), p, cost, step)
                    }?;
                }
            }
            // Different implicit lifetime prefixes can produce the same obligations.
            if i != 0 {
                let first = self.expected.as_slice().get(..base).ok_or(refuse)?;
                let next = self.expected.as_slice().get(base..).ok_or(refuse)?;
                if first.len() != next.len() {
                    return Err(refuse);
                }
                for (&a, &b) in first.iter().zip(next) {
                    if !(with alloc = self.alloc {
                        same_pred_with(tys, a, b, RegionEq::Exact, w.pairs.get_mut(), cost)
                    }).map_err(solve(step))? {
                        return Err(refuse);
                    }
                }
                self.expected.get_mut().truncate(base);
            }
        }
        Ok(())
    }

    fn by_alias_bound<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        reads: &mut FactReads<'a>,
        step: StepId,
        goal: Pred,
        bound: u32,
        cost: &mut Cost,
    ) -> Result<(), CheckError> {
        let refuse = CheckError::AliasBound { step, index: bound };
        let (_, self_ty, _) = trait_self(tys, goal, step)?;
        let w = &mut self.work;
        w.list.get_mut().clear();
        let TyKind::Alias(rigid, kind, def, args) = tys.kind(self_ty) else { return Err(refuse) };
        let want = match (rigid, kind) {
            // Only a rigid projection has alias bounds: one that normalizes is proven through
            // its value.
            (Rigid::Yes, AliasKind::Projection) => {
                let (item, aargs) = (def, args);
                let ad = ask.assoc(reads, item).map_err(|s| stop(step, s))?;
                let Some(tr) = ad.trait_ else { return Err(refuse) };
                let td = ask.trait_def(reads, tr).map_err(|s| stop(step, s))?;
                let Some(at) = td.assoc.iter().find(|a| a.def == item) else { return Err(refuse) };
                if bound >= at.bounds_len {
                    return Err(refuse);
                }
                let offset = at.bounds_start.checked_add(bound).ok_or(refuse)?;
                let Some(&p) = td.item_bounds.get(idx(offset)) else { return Err(refuse) };
                with alloc = self.alloc { list_into(tys, aargs, w.list.get_mut()) };
                cost.headers += 1;
                with alloc = self.alloc { import_pred(tys, &mut w.scratch, td.portable, p, w.list.as_slice(), w.cons.get_mut()) }.map_err(solve(step))?
            }
            (_, AliasKind::Opaque) => {
                let op = ask.opaque(reads, def).map_err(|s| stop(step, s))?;
                // Where the hidden type is visible, the solver proves through it.
                if op.hidden.is_some() {
                    return Err(refuse);
                }
                let Some(&p) = op.bounds.get(idx(bound)) else { return Err(refuse) };
                with alloc = self.alloc { list_into(tys, args, w.list.get_mut()) };
                cost.headers += 1;
                with alloc = self.alloc { import_pred(tys, &mut w.scratch, op.portable, p, w.list.as_slice(), w.cons.get_mut()) }.map_err(solve(step))?
            }
            (Rigid::No, AliasKind::Projection)
            | (_, AliasKind::Inherent | AliasKind::Free | AliasKind::Const) => return Err(refuse),
        };
        if !(with alloc = self.alloc {
            same_pred(tys, want, goal, w.pairs.get_mut(), cost)
        }).map_err(solve(step))? {
            return Err(refuse);
        }
        Ok(())
    }
}

fn unary_lang(lang: Option<Lang>) -> bool {
    matches!(lang, Some(
        Lang::Sized | Lang::MetaSized | Lang::PointeeSized | Lang::Copy | Lang::Clone
        | Lang::Send | Lang::Sync | Lang::Unpin | Lang::Tuple | Lang::FnPtrTrait
        | Lang::Pointee | Lang::DiscriminantKind | Lang::Destruct | Lang::Future
        | Lang::Enum | Lang::UnitEnum | Lang::Eq | Lang::Hash | Lang::Debug
    ))
}

fn object_predicates<T: Tys, F: Facts>(
    tys: &T, ask: &Ask<'_, F>, reads: &mut FactReads<'_>, step: StepId, self_ty: Ty, bound: u32,
    cost: &mut Cost,
) -> Result<List, CheckError> {
    let refuse = CheckError::ObjectBound { step, index: bound };
    let TyKind::Dynamic(preds, region) = tys.kind(self_ty) else { return Err(refuse) };
    if bound >= preds.len || !is_region(tys.kind(region)) {
        return Err(refuse);
    }
    for i in 0..preds.len {
        let k = tys.kind(tys.list_get(preds, i));
        if let TyKind::ExTrait(d, l) = k {
            let td = ask.trait_def(reads, d).map_err(|s| stop(step, s))?;
            cost.headers += 1;
            let n = lifetime_prefix(tys, l);
            if i != 0 || !td.flags.has(TraitFlags::DYN_COMPATIBLE) || td.flags.has(TraitFlags::DYN_UNDECIDED)
                || td.generics.checked_sub(1) != Some(l.len - n)
                || (n..l.len).any(|j| is_region(tys.kind(tys.list_get(l, j))))
            {
                return Err(refuse);
            }
        } else if let TyKind::ExAuto(d) = k {
            let td = ask.trait_def(reads, d).map_err(|s| stop(step, s))?;
            cost.headers += 1;
            if !td.flags.has(TraitFlags::AUTO) || td.generics != 1 {
                return Err(refuse);
            }
        } else if !matches!(k, TyKind::ExProj(..)) {
            return Err(refuse);
        }
    }
    Ok(preds)
}

fn lifetime_prefix<T: Tys>(tys: &T, args: List) -> u32 {
    (0..args.len).find(|&i| !is_region(tys.kind(tys.list_get(args, i)))).unwrap_or(args.len)
}

/// Move a witness from the object's scope into the projection occurrence's scope.
fn object_at_depth<T: Tys>(tys: &mut T, scratch: &mut Scratch<'_>, t: Ty, depth: u32) -> Result<Ty, SolveError> {
    if depth == 0 || !tys.flags(t).has(blaze_solve::term::Flags::HAS_BOUND) {
        return Ok(t);
    }
    tys.shift_in(scratch, t, depth)
}

/// A query includes Self. A trait witness starts at 1 and a projection binding at 0.
/// The only implicit arguments allowed by the object rule are a complete lifetime prefix.
fn object_args<T: Tys>(
    tys: &mut T, query: List, witness: List, first: u32, mut scope: Option<(&mut Scratch<'_>, u32)>,
    pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost,
) -> Result<Option<u32>, SolveError> using alloc: Alloc<'_> {
    let Some(count) = query.len.checked_sub(1) else { return Ok(None) };
    let Some(start) = witness.len.checked_sub(count) else { return Ok(None) };
    let region = |list, i| is_region(tys.kind(tys.list_get(list, i)));
    if start != first && (start < first || (1..query.len).any(|i| region(query, i))
        || !(first..start).all(|i| region(witness, i))
        || (start < witness.len && region(witness, start)))
    {
        return Ok(None);
    }
    let mut matched = Some(start);
    for i in 0..count {
        let slot = tys.list_get(witness, start + i);
        let (expected, regions) = match &mut scope {
            Some((scratch, depth)) if *depth != 0 => {
                (object_at_depth(tys, scratch, slot, *depth)?, RegionEq::Projection(*depth))
            }
            Some(_) | None => (slot, RegionEq::ErasedWildcard),
        };
        if matched.is_some() && !same_with(tys, tys.list_get(query, i + 1), expected, regions, pairs, cost)? {
            // The solver shifts every explicit slot before probing. A mismatch
            // must not hide a later shift overflow in a competing witness.
            if !matches!(regions, RegionEq::Projection(_)) {
                return Ok(None);
            }
            matched = None;
        }
    }
    Ok(matched)
}

/// Collect every matching assumption, deduplicating diamonds by complete trait ref.
fn object_supertraits<T: Tys, F: Facts>(
    tys: &mut T, ask: &Ask<'_, F>, reads: &mut FactReads<'_>, step: StepId, w: &mut Work<'_>,
    principal: (Def, List), query: (Def, List), witnesses: &mut CapVec<List>, cost: &mut Cost,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    let self_ty = tys.list_get(principal.1, 0);
    let mut queue = guard(CapVec::new(), alloc);
    let mut seen = guard(blaze_own::cap::BTreeSet::new(), alloc);
    queue.get_mut().push(principal);
    let mut next = 0;
    while let Some(&(d, args)) = queue.as_slice().get(next) {
        next += 1;
        if d == query.0 && object_args(tys, query.1, args, 1, None, w.pairs.get_mut(), cost).map_err(solve(step))?.is_some() {
            witnesses.push(args);
        }
        let td = ask.trait_def(reads, d).map_err(|s| stop(step, s))?;
        cost.headers += 1;
        if matches!(td.lang, Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized)) {
            continue;
        }
        list_into(tys, args, w.list.get_mut());
        for &p in td.supertraits {
            let Pred::Trait { polarity: Polarity::Positive, .. } = p else { continue };
            let imported = import_pred(tys, &mut w.scratch, td.portable, p, w.list.as_slice(), w.cons.get_mut()).map_err(solve(step))?;
            let Pred::Trait { trait_, args, .. } = imported else { return Err(solve(step)(SolveError::Malformed(bad_pred()))) };
            if args.len == 0 || tys.list_get(args, 0) != self_ty
                || (trait_, args) == principal || !seen.get_mut().insert((trait_, args))
            {
                continue;
            }
            // Same expansion limit as blaze_solve::builtin::elaborate_supertraits.
            if queue.len() >= 4096 {
                return Err(solve(step)(SolveError::Limit(Limit::Table)));
            }
            queue.get_mut().push((trait_, args));
        }
    }
    Ok(())
}

fn object_bindings(bindings: &[(Def, List, Ty)], item: Def) -> Result<&[(Def, List, Ty)], SolveError> {
    let start = bindings.partition_point(|b| b.0 < item);
    let rest = bindings.get(start..).ok_or_else(|| SolveError::Malformed(bad_pred()))?;
    rest.get(..rest.partition_point(|b| b.0 == item)).ok_or_else(|| SolveError::Malformed(bad_pred()))
}

/// An inference variable or a deferred alias may unify even when the terms differ.
/// The certificate cannot exclude such a competing projection by structural comparison.
fn uncertain_object_args<T: Tys>(tys: &T, query: List, slots: List) -> bool {
    use blaze_solve::term::Flags;
    let uncertain = |l, i| {
        let flags = tys.flags(tys.list_get(l, i));
        !flags.no_infer() || flags.has(Flags::HAS_NON_RIGID_ALIAS | Flags::HAS_ERROR)
    };
    (1..query.len).any(|i| uncertain(query, i)) || (0..slots.len).any(|i| uncertain(slots, i))
}

/// The public fold visits nodes in preorder and skips the children of replacements.
/// Record the number of pending siblings outside each binder to recover its exit.
fn fold_object<T: Tys>(
    tys: &mut T, scratch: &mut Scratch<'_>, root: Ty,
    mut replace: impl FnMut(&mut T, Ty, u32) -> Result<Option<Ty>, SolveError>,
) -> Result<Ty, SolveError> using alloc: Alloc<'_> {
    use blaze_solve::term::Flags;
    let mut exits = guard(CapVec::<usize>::new(), alloc);
    let mut pending = 1usize;
    fold::fold(tys, scratch, root, |tys, t| {
        while exits.as_slice().last() == Some(&pending) {
            exits.get_mut().pop().ok_or(SolveError::Malformed(bad_pred()))?;
        }
        pending = pending.checked_sub(1).ok_or(SolveError::Malformed(bad_pred()))?;
        if !tys.flags(t).has(Flags::HAS_ALIAS) {
            return Ok(Some(t));
        }
        let depth = exits.len();
        if depth > idx(u32::MAX) {
            return Err(SolveError::Limit(Limit::Walk));
        }
        if let Some(value) = replace(tys, t, depth.truncate_to::<u32>())? {
            return Ok(Some(value));
        }
        let k = tys.kind(t);
        if matches!(k, TyKind::FnPtr(..) | TyKind::ExTrait(..) | TyKind::ExProj(..)) {
            exits.get_mut().push(pending);
        }
        let count = match children(k) {
            Children::None => 0,
            Children::One(_) => 1,
            Children::Two(..) => 2,
            Children::List(l) => l.len,
            Children::ListThen(l, _) => l.len.checked_add(1).ok_or(SolveError::Limit(Limit::Walk))?,
        };
        pending = pending.checked_add(idx(count)).ok_or(SolveError::Limit(Limit::Walk))?;
        Ok(None)
    })
}

/// Fold only type positions. A Projection or NormalizesTo predicate keeps its outer alias.
/// Refuse competing bindings instead of probing or inferring a value for an argument.
fn replace_object_projections<T: Tys>(
    tys: &mut T, w: &mut Work<'_>, self_ty: Ty, bindings: &[(Def, List, Ty)], p: &mut Pred,
    cost: &mut Cost, step: StepId,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    let mut shift = Scratch::new_in(alloc);
    let mut replace = |tys: &mut T, root: Ty, preserve_head: bool| {
        let mut refused = false;
        let mut head = preserve_head;
        // Match the solver's per-root probe fuel, including omitted lifetimes.
        let mut probes = fold::MAX_WALK;
        let result = fold_object(tys, &mut w.scratch, root, |tys, t, depth| {
            if refused {
                return Ok(Some(t));
            }
            if head {
                head = false;
                return Ok(None);
            }
            let TyKind::Alias(_, AliasKind::Projection, d, args) = tys.kind(t) else { return Ok(None) };
            if args.len == 0 {
                return Ok(None);
            }
            let bucket = object_bindings(bindings, d)?;
            if bucket.is_empty()
                || tys.shallow_resolve(tys.list_get(args, 0)) != object_at_depth(tys, &mut shift, self_ty, depth)?
            {
                return Ok(None);
            }
            let mut hit = None;
            for &(_, slots, value) in bucket {
                probes = probes.checked_sub(1).and_then(|left| left.checked_sub(idx(slots.len)))
                    .ok_or(SolveError::Limit(Limit::Walk))?;
                if bucket.len() > 1 && uncertain_object_args(tys, args, slots) {
                    refused = true;
                    return Ok(Some(t));
                }
                if object_args(tys, args, slots, 0, Some((&mut shift, depth)), w.pairs.get_mut(), cost)?.is_some() {
                    // Unlike direct normalization, step_object needs a unique binding
                    // to replay the argument equalities for this occurrence.
                    if hit.is_some() || non_type(tys.kind(tys.shallow_resolve(value))).is_some() {
                        refused = true;
                        return Ok(Some(t));
                    }
                    hit = Some(value);
                }
            }
            let Some(value) = hit else {
                refused = true;
                return Ok(Some(t));
            };
            Ok(Some(object_at_depth(tys, &mut shift, value, depth)?))
        }).map_err(solve(step))?;
        if refused { Err(CheckError::ObjectProjections { step }) } else { Ok(result) }
    };
    let list = match p {
        Pred::Trait { args, .. } | Pred::HostEffect { args, .. } | Pred::ConstHolds { args, .. } => args,
        Pred::ForFields { container, args_after_self, .. } => {
            *container = replace(tys, *container, false)?;
            args_after_self
        }
        Pred::Projection { alias, term } | Pred::NormalizesTo { alias, term } => {
            *alias = replace(tys, *alias, true)?;
            *term = replace(tys, *term, false)?;
            return Ok(());
        }
        Pred::Subtype { a, b } | Pred::Coerce { a, b } | Pred::Eq { a, b } | Pred::RegionOutlives { a, b }
        | Pred::TypeOutlives { ty: a, region: b } | Pred::ConstArgHasType { ct: a, ty: b } => {
            *a = replace(tys, *a, false)?;
            *b = replace(tys, *b, false)?;
            return Ok(());
        }
        Pred::WellFormed(t) | Pred::ConstEvaluatable(t) => {
            *t = replace(tys, *t, false)?;
            return Ok(());
        }
        Pred::DynCompatible(_) => return Ok(()),
    };
    list_into(tys, *list, w.cons.get_mut());
    for t in w.cons.get_mut().iter_mut() {
        *t = replace(tys, *t, false)?;
    }
    *list = tys.mk_list(w.cons.as_slice()).map_err(solve(step))?;
    Ok(())
}

#[cfg(test)]
#[test]
fn object_projection_shifts_free_slots_only_under_enclosing_binders() {
    use blaze_solve::term::FnPtrHeader;
    use blaze_solve::testing::tys::TestTys;
    use blaze_solve::tys::FnBinder;

    let alloc = crate::tests::alloc();
    let mut checker = Checker::new_in(alloc);
    let mut tys = TestTys::new();
    let item = Def(1);
    let self_ty = tys.mk(TyKind::Bool).expect("self");
    let args = tys.mk_list(&[self_ty]).expect("projection arguments");
    let alias = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args)).expect("alias");
    let binder = FnBinder { bound_vars: 1, effects: Some(1) };
    let pointer = |tys: &mut TestTys, io: &[Ty]| {
        let io = tys.mk_list(io).expect("signature");
        tys.mk_fn_ptr(io, FnPtrHeader::RUST, binder).expect("pointer")
    };
    let local = tys.mk(TyKind::Bound(0, 0)).expect("local");
    let closed = pointer(&mut tys, &[local]);
    let value = |tys: &mut TestTys, depth| {
        let r = tys.mk(TyKind::ReBound(depth, 0)).expect("region");
        let t = tys.mk(TyKind::Bound(depth, 0)).expect("type");
        let reference = tys.mk(TyKind::Ref(r, t, Mutbl::Not)).expect("reference");
        let pair = tys.mk_list(&[reference, closed]).expect("pair");
        tys.mk(TyKind::Tuple(pair)).expect("value")
    };
    let binding = value(&mut tys, 0);
    let inner = pointer(&mut tys, &[alias]);
    let outer = pointer(&mut tys, &[inner, alias]);
    let mut pred = Pred::Eq { a: outer, b: alias };
    with alloc = alloc {
        replace_object_projections(
            &mut tys, &mut checker.work, self_ty, &[(item, List::EMPTY, binding)],
            &mut pred, &mut Cost::default(), StepId(0),
        )
    }.expect("substitution");
    let twice = value(&mut tys, 2);
    let once = value(&mut tys, 1);
    let inner = pointer(&mut tys, &[twice]);
    let outer = pointer(&mut tys, &[inner, once]);
    assert_eq!(pred, Pred::Eq { a: outer, b: binding });

    // Both Self and the explicit argument come from outside the pointer.
    // A same-numbered local must not match the shifted witness.
    let lifted = tys.mk(TyKind::Bound(1, 0)).expect("outer slot");
    let slots = tys.mk_list(&[local]).expect("witness");
    for argument in [lifted, local] {
        let args = tys.mk_list(&[lifted, argument]).expect("scoped arguments");
        let projection = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args)).expect("projection");
        let mut pred = Pred::WellFormed(pointer(&mut tys, &[projection]));
        let result = with alloc = alloc {
            replace_object_projections(
                &mut tys, &mut checker.work, local, &[(item, slots, local)],
                &mut pred, &mut Cost::default(), StepId(0),
            )
        };
        if argument == lifted {
            result.expect("shifted witness");
            assert_eq!(pred, Pred::WellFormed(pointer(&mut tys, &[lifted])));
        } else {
            assert_eq!(result, Err(CheckError::ObjectProjections { step: StepId(0) }));
        }
    }

    let overflow = value(&mut tys, u32::MAX);
    let args = tys.mk_list(&[self_ty, self_ty, self_ty]).expect("two arguments");
    let projection = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args)).expect("projection");
    let matching = tys.mk_list(&[self_ty, self_ty]).expect("matching slots");
    let competing = tys.mk_list(&[closed, overflow]).expect("mismatch before overflow");
    let mut pred = Pred::WellFormed(pointer(&mut tys, &[projection]));
    let result = with alloc = alloc {
        replace_object_projections(
            &mut tys, &mut checker.work, self_ty, &[(item, matching, self_ty), (item, competing, self_ty)],
            &mut pred, &mut Cost::default(), StepId(0),
        )
    };
    assert_eq!(result, Err(CheckError::Solve { step: StepId(0), error: SolveError::Limit(Limit::Walk) }));

    let mut pred = Pred::WellFormed(pointer(&mut tys, &[alias]));
    let result = with alloc = alloc {
        replace_object_projections(
            &mut tys, &mut checker.work, self_ty, &[(item, List::EMPTY, overflow)],
            &mut pred, &mut Cost::default(), StepId(0),
        )
    };
    assert_eq!(result, Err(CheckError::Solve { step: StepId(0), error: SolveError::Limit(Limit::Walk) }));
}

/// A positive trait goal's trait, its self type (resolved) and its arguments.
fn trait_self<T: Tys>(tys: &T, goal: Pred, step: StepId) -> Result<(Def, Ty, List), CheckError> {
    let Pred::Trait { trait_, args, polarity } = goal else { return Err(CheckError::NotTrait { step }) };
    if args.len == 0 {
        return Err(CheckError::NotTrait { step });
    }
    if polarity != Polarity::Positive {
        return Err(CheckError::Negative { step });
    }
    Ok((trait_, tys.shallow_resolve(tys.list_get(args, 0)), args))
}

/// The goal's class for the cycle rule (eval.rs, `step_kind_for_source`).
fn class_of<F: Facts>(ask: &Ask<'_, F>, reads: &mut FactReads<'_>, goal: Pred) -> Result<u8, Stop> {
    Ok(match goal {
        Pred::Trait { trait_, polarity, .. } => {
            let d = ask.trait_def(reads, trait_)?;
            if polarity == Polarity::Positive && (d.flags.has(TraitFlags::AUTO) || d.flags.has(TraitFlags::COINDUCTIVE)) {
                COINDUCTIVE
            } else {
                FORCED
            }
        }
        Pred::Projection { .. } | Pred::NormalizesTo { .. } => PROJECTION,
        Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. } | Pred::WellFormed(_)
        | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. } | Pred::DynCompatible(_)
        | Pred::HostEffect { .. } | Pred::ConstHolds { .. } | Pred::ForFields { .. }
        | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => FORCED,
    })
}

fn list_into<T: Tys>(tys: &T, l: List, out: &mut CapVec<Ty>) using alloc: Alloc<'_> {
    out.clear();
    for i in 0..l.len {
        out.push(tys.list_get(l, i));
    }
}

/// `step_sizedness` (builtin.rs): whether the rule gives `k: {Meta,}Sized`, its one constituent
/// (if any) pushed to `w.cons`.
fn sizedness<T: Tys, F: Facts>(
    tys: &mut T,
    ask: &Ask<'_, F>,
    reads: &mut FactReads<'_>,
    w: &mut Work<'_>,
    k: TyKind,
    meta: bool,
    cost: &mut Cost,
) -> Result<bool, Stop> using alloc: Alloc<'_> {
    Ok(match k {
        TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
        | TyKind::Uint(_)
        | TyKind::Int(_)
        | TyKind::Bool
        | TyKind::Float(_)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(..)
        | TyKind::RawPtr(..)
        | TyKind::Char
        | TyKind::Ref(..)
        | TyKind::OutRef(..)
        | TyKind::Array(..)
        | TyKind::Closure(..)
        | TyKind::Coroutine(..)
        | TyKind::Never
        | TyKind::Pat(..)
        | TyKind::Error => true,
        TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(..) => meta,
        TyKind::Tuple(l) => {
            if l.len > 0 {
                w.cons.get_mut().push(tys.list_get(l, l.len - 1));
            }
            true
        }
        TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                w.cons.get_mut().push(tys.list_get(l, i));
            }
            true
        }
        TyKind::Adt(d, args) => {
            let adt = ask.adt(reads, d)?;
            cost.headers += 1;
            if let Some(t) = adt.sized_tail {
                list_into(tys, args, w.list.get_mut());
                let tail = fold::import(tys, &mut w.scratch, adt.portable, t, Inst { args: w.list.as_slice(), bound: &[] })?;
                w.cons.get_mut().push(tail);
            }
            true
        }
        TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Region | VarKind::Const, .. })
        | TyKind::Foreign(_) | TyKind::Alias(..) | TyKind::Param(_) | TyKind::Placeholder(..)
        | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::ReStatic | TyKind::ReParam(_)
        | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..)
        | TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::ExAuto(_) | TyKind::ExTrait(..)
        | TyKind::ExProj(..) => false,
    })
}

/// `step_copy_clone` (builtin.rs): whether the builtin rule gives `k: Copy`/`Clone`, its
/// constituents pushed to `out`.
fn copy_clone<T: Tys>(tys: &T, k: TyKind, out: &mut CapVec<Ty>) -> bool using alloc: Alloc<'_> {
    match k {
        TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Error => true,
        TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                out.push(tys.list_get(l, i));
            }
            true
        }
        TyKind::Pat(base, _) => {
            out.push(base);
            true
        }
        TyKind::Closure(def, args) if args.len >= 3 => {
            let env = tys.list_get(args, args.len - 1);
            if tys.kind(tys.shallow_resolve(env)) == TyKind::Foreign(def) {
                return false;
            }
            out.push(env);
            true
        }
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..)
        | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Adt(..) | TyKind::Foreign(_)
        | TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::Dynamic(..) | TyKind::Alias(..)
        | TyKind::Param(_) | TyKind::Placeholder(..) | TyKind::Bound(..) | TyKind::Canonical(_)
        | TyKind::Infer(_) | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased
        | TyKind::ReBound(..) | TyKind::RePlaceholder(..) | TyKind::ConstValue(..)
        | TyKind::ConstParam(_) | TyKind::ExAuto(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) => false,
    }
}

/// The pointer case which assembly records as `Certain(Yes)` instead of `Structural(Auto)`.
#[blaze::pure]
pub(crate) fn unconditional_unpin(k: TyKind, lang: Option<Lang>) -> bool {
    lang == Some(Lang::Unpin) && matches!(k, TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::OutRef(..))
}

/// `structural::possible_impl`: inspect only the head shape, regardless of polarity or
/// whether the impl's where-clauses would hold. The bucket remains in Questions::from_solve.
fn possible_impl<F: Facts>(
    ask: &Ask<'_, F>,
    reads: &mut FactReads<'_>,
    trait_: Def,
    shape: Shape,
    goal_base: Option<Shape>,
    cost: &mut Cost,
) -> Result<bool, Stop> {
    let bad = Stop::Error(SolveError::Malformed(bad_pred()));
    for &i in ask.impls(reads, trait_, shape)?.impls {
        let h = ask.impl_header(reads, i)?;
        cost.headers += 1;
        if h.trait_ != trait_ {
            return Err(bad);
        }
        if !h.flags.has(ImplFlags::SCOPED) {
            if h.args.len != 1 {
                return Err(bad);
            }
            let p = h.portable;
            let first = |l: List| {
                if l.len == 0 {
                    return None;
                }
                let t = p.lists.get(idx(l.start))?;
                p.nodes.get(idx(t.0)).copied()
            };
            let head = first(h.args).ok_or(bad)?;
            let found = shape_with_principal(head, first).ok_or(bad)?;
            if found == Shape::Blanket {
                return Ok(true);
            }
            if found == shape {
                // A pattern impl competes only when its base can match the goal's base.
                let TyKind::Pat(b, _) = head else { return Ok(true) };
                let Some(base) = goal_base else { return Ok(true) };
                let kind = *p.nodes.get(idx(b.0)).ok_or(bad)?;
                let Some(other) = shape_with_principal(kind, first) else { return Ok(true) };
                if base == Shape::Blanket || other == Shape::Blanket || base == other {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// `step_auto` (structural.rs) without the summaries' shortcut (the same goals, field by field):
/// whether the structural rule applies to `k`, its constituents pushed to `w.cons`.
fn auto_constituents<T: Tys, F: Facts>(
    tys: &mut T,
    ask: &Ask<'_, F>,
    reads: &mut FactReads<'_>,
    w: &mut Work<'_>,
    k: TyKind,
    trait_: Def,
    lang: Option<Lang>,
    cost: &mut Cost,
) -> Result<bool, Stop> using alloc: Alloc<'_> {
    Ok(match k {
        TyKind::Uint(_)
        | TyKind::Int(_)
        | TyKind::Bool
        | TyKind::Float(_)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(..)
        | TyKind::Never
        | TyKind::Char => true,
        // `str` is `[u8]`.
        TyKind::Str => {
            let u8_ = tys.mk(TyKind::Uint(UintTy::U8))?;
            w.cons.get_mut().push(tys.mk(TyKind::Slice(u8_))?);
            true
        }
        TyKind::RawPtr(e, _) | TyKind::Ref(_, e, _) | TyKind::OutRef(_, e) | TyKind::Array(e, _) | TyKind::Slice(e) | TyKind::Pat(e, _) => {
            w.cons.get_mut().push(e);
            true
        }
        TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                w.cons.get_mut().push(tys.list_get(l, i));
            }
            true
        }
        TyKind::Closure(def, args) if args.len >= 3 => {
            let env = tys.list_get(args, args.len - 1);
            if tys.kind(tys.shallow_resolve(env)) == TyKind::Foreign(def) {
                return Ok(false);
            }
            w.cons.get_mut().push(env);
            true
        }
        TyKind::Coroutine(_, args) if args.len >= 2 => {
            w.cons.get_mut().push(tys.list_get(args, 1));
            true
        }
        TyKind::Adt(d, args) => {
            let adt = ask.adt(reads, d)?;
            cost.headers += 1;
            if lang == Some(Lang::Unpin) && adt.flags.has(AdtFlags::IMMOVABLE) {
                return Ok(false);
            }
            if adt.flags.has(AdtFlags::PHANTOM_DATA) {
                if args.len != 1 {
                    return Ok(false);
                }
                w.cons.get_mut().push(tys.list_get(args, 0));
            } else {
                list_into(tys, args, w.list.get_mut());
                for &f in adt.fields {
                    let t = fold::import(tys, &mut w.scratch, adt.portable, f, Inst { args: w.list.as_slice(), bound: &[] })?;
                    w.cons.get_mut().push(t);
                }
            }
            true
        }
        TyKind::Alias(_, AliasKind::Opaque, d, args) => {
            let op = ask.opaque(reads, d)?;
            if op.bounds.iter().any(|p| matches!(*p, Pred::Trait { trait_: t, .. } if t == trait_)) {
                return Ok(false);
            }
            let op = ask.opaque_hidden(reads, d)?;
            match op.hidden {
                Some(h) => {
                    list_into(tys, args, w.list.get_mut());
                    let t = fold::import(tys, &mut w.scratch, op.portable, h, Inst { args: w.list.as_slice(), bound: &[] })?;
                    w.cons.get_mut().push(t);
                    true
                }
                None => false,
            }
        }
        TyKind::Alias(_, AliasKind::Projection | AliasKind::Inherent | AliasKind::Free | AliasKind::Const, ..)
        | TyKind::Infer(_) | TyKind::Error
        | TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::Dynamic(..) | TyKind::Foreign(_)
        | TyKind::Param(_) | TyKind::Placeholder(..) | TyKind::Bound(..) | TyKind::Canonical(_)
        | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
        | TyKind::ExAuto(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) => false,
    })
}

/// The portable list `l` of `p` with its parameters instantiated by `args`.
pub(crate) fn import_list<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    l: List,
    args: &[Ty],
    out: &mut CapVec<Ty>,
) -> Result<List, SolveError> using alloc: Alloc<'_> {
    out.clear();
    for i in 0..l.len {
        let bad = SolveError::Malformed(Malformed::PortableIndex { node: l.start, len: len32(p.lists.len()).unwrap_or(u32::MAX) });
        let at = l.start.checked_add(i).ok_or(bad)?;
        let Some(&x) = p.lists.get(idx(at)) else { return Err(bad) };
        out.push(fold::import(tys, s, p, x, Inst { args, bound: &[] })?);
    }
    tys.mk_list(out)
}

/// The portable predicate `pred` of `p` with its parameters instantiated by `args` (coherence.rs
/// `import_pred`, the same rule).
fn import_pred<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    pred: Pred,
    args: &[Ty],
    out: &mut CapVec<Ty>,
) -> Result<Pred, SolveError> using alloc: Alloc<'_> {
    let inst = Inst { args, bound: &[] };
    Ok(match pred {
        Pred::Trait { trait_, args: a, polarity } => Pred::Trait { trait_, args: import_list(tys, s, p, a, args, out)?, polarity },
        Pred::ForFields { container, trait_, args_after_self: a } => Pred::ForFields {
            container: fold::import(tys, s, p, container, inst)?,
            trait_,
            args_after_self: import_list(tys, s, p, a, args, out)?,
        },
        Pred::HostEffect { trait_, args: a, constness } => Pred::HostEffect { trait_, args: import_list(tys, s, p, a, args, out)?, constness },
        Pred::ConstHolds { cond, args: a } => Pred::ConstHolds { cond, args: import_list(tys, s, p, a, args, out)? },
        Pred::Projection { alias, term } => Pred::Projection { alias: fold::import(tys, s, p, alias, inst)?, term: fold::import(tys, s, p, term, inst)? },
        Pred::NormalizesTo { alias, term } => Pred::NormalizesTo { alias: fold::import(tys, s, p, alias, inst)?, term: fold::import(tys, s, p, term, inst)? },
        Pred::TypeOutlives { ty, region } => Pred::TypeOutlives { ty: fold::import(tys, s, p, ty, inst)?, region: fold::import(tys, s, p, region, inst)? },
        Pred::RegionOutlives { a, b } => Pred::RegionOutlives { a: fold::import(tys, s, p, a, inst)?, b: fold::import(tys, s, p, b, inst)? },
        Pred::WellFormed(x) => Pred::WellFormed(fold::import(tys, s, p, x, inst)?),
        Pred::ConstEvaluatable(x) => Pred::ConstEvaluatable(fold::import(tys, s, p, x, inst)?),
        Pred::Subtype { a, b } => Pred::Subtype { a: fold::import(tys, s, p, a, inst)?, b: fold::import(tys, s, p, b, inst)? },
        Pred::Coerce { a, b } => Pred::Coerce { a: fold::import(tys, s, p, a, inst)?, b: fold::import(tys, s, p, b, inst)? },
        Pred::ConstArgHasType { ct, ty } => Pred::ConstArgHasType { ct: fold::import(tys, s, p, ct, inst)?, ty: fold::import(tys, s, p, ty, inst)? },
        Pred::DynCompatible(d) => Pred::DynCompatible(d),
        // A where-clause is never an `Eq` (coherence.rs `import_pred`, the same refusal).
        Pred::Eq { .. } => return Err(SolveError::Malformed(bad_pred())),
    })
}

/// `Malformed::Pred` refused at the caller's line (blaze-solve's own helper is crate-private).
#[track_caller]
fn bad_pred() -> Malformed {
    Malformed::Pred { at: core::panic::Location::caller(), goal: None, asked_by: None }
}

/// `k` with its children replaced by a fixed handle (lists keep their length): what two terms
/// must share at one level to be equal.
fn bare(k: TyKind) -> TyKind {
    const Z: Ty = Ty(0);
    let l0 = |l: List| List { start: 0, len: l.len };
    match k {
        TyKind::Tuple(l) => TyKind::Tuple(l0(l)),
        TyKind::Record(s, _, l) => TyKind::Record(s, 0, l0(l)),
        TyKind::Union(l) => TyKind::Union(l0(l)),
        TyKind::Ref(_, _, m) => TyKind::Ref(Z, Z, m),
        TyKind::OutRef(..) => TyKind::OutRef(Z, Z),
        TyKind::RawPtr(_, m) => TyKind::RawPtr(Z, m),
        TyKind::Array(..) => TyKind::Array(Z, Z),
        TyKind::Slice(_) => TyKind::Slice(Z),
        TyKind::Pat(_, l) => TyKind::Pat(Z, l0(l)),
        TyKind::Adt(d, l) => TyKind::Adt(d, l0(l)),
        TyKind::FnDef(d, l) => TyKind::FnDef(d, l0(l)),
        TyKind::FnPtr(l, h) => TyKind::FnPtr(l0(l), h),
        TyKind::Closure(d, l) => TyKind::Closure(d, l0(l)),
        TyKind::Coroutine(d, l) => TyKind::Coroutine(d, l0(l)),
        TyKind::Dynamic(l, _) => TyKind::Dynamic(l0(l), Z),
        TyKind::Alias(r, a, d, l) => TyKind::Alias(r, a, d, l0(l)),
        TyKind::ExTrait(d, l) => TyKind::ExTrait(d, l0(l)),
        TyKind::ExProj(d, l, _) => TyKind::ExProj(d, l0(l), Z),
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Foreign(_) | TyKind::Param(_) | TyKind::Placeholder(..)
        | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
        | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::ExAuto(_) => k,
    }
}

fn push_list<T: Tys>(tys: &T, l: List, m: List, pairs: &mut CapVec<(Ty, Ty)>) using alloc: Alloc<'_> {
    for i in 0..l.len {
        pairs.push((tys.list_get(l, i), tys.list_get(m, i)));
    }
}

/// Signature entries and trait self arguments must be types, never existential rows.
fn non_type(k: TyKind) -> Option<Met> {
    if is_region(k) {
        Some(Met::Region)
    } else if matches!(k, TyKind::Bound(_, i) | TyKind::Placeholder(_, i) if i & CONST_SLOT != 0)
        || matches!(k, TyKind::ConstParam(_) | TyKind::ConstValue(..)
            | TyKind::Alias(_, AliasKind::Const, ..) | TyKind::Infer(Var { kind: VarKind::Const, .. }))
    {
        Some(Met::Const)
    } else if matches!(k, TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_)) {
        Some(Met::Ty)
    } else {
        None
    }
}

/// Erased regions can match a goal, but wildcard matching is not transitive.
/// Competing witnesses must agree exactly, including in nested terms.
#[derive(Clone, Copy)]
enum RegionEq {
    ErasedWildcard,
    Exact,
    /// An already shifted witness can name slots outside the occurrence's binders.
    Projection(u32),
}

fn same<T: Tys>(tys: &T, a: Ty, b: Ty, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    same_with(tys, a, b, RegionEq::ErasedWildcard, pairs, cost)
}

/// Match and validate in one walk. Even identical handles can contain a malformed
/// signature in an arena that does not check the sort and binder at construction.
fn same_with<T: Tys>(
    tys: &T, a: Ty, b: Ty, regions: RegionEq, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost,
) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    pairs.clear();
    pairs.push((a, b));
    // The pending stack returns to its old length when a binder's children end.
    // Existential rows introduce a level without a declared function slot count.
    let mut binders = guard(CapVec::<(usize, Option<u16>)>::new(), alloc);
    let mut walked = 0usize;
    while let Some((x, y)) = pairs.pop() {
        walked += 1;
        if walked > fold::MAX_WALK {
            pairs.clear();
            return Err(SolveError::Limit(Limit::Walk));
        }
        cost.nodes_compared += 1;
        let (x, y) = (tys.shallow_resolve(x), tys.shallow_resolve(y));
        while binders.as_slice().last().is_some_and(|&(base, _)| base > pairs.len()) {
            binders.get_mut().pop().ok_or(SolveError::Malformed(bad_pred()))?;
        }
        let (kx, ky) = (tys.kind(x), tys.kind(y));
        for (t, k) in [(x, kx), (y, ky)] {
            if let TyKind::ReBound(d, slot) | TyKind::Bound(d, slot) = k {
                let Some(&(_, slots)) = binders.iter().rev().nth(idx(d)) else {
                    // Only the very same outer slot can match. Never accept a
                    // captured local or erase a free region during this check.
                    if let RegionEq::Projection(depth) = regions {
                        if x != y || idx(d).saturating_sub(binders.len()) < idx(depth) {
                            return Ok(false);
                        }
                        continue;
                    }
                    return Err(SolveError::Malformed(bad_pred()));
                };
                if let Some(n) = slots {
                    let index = if is_region(k) { slot } else { tys.slot_index(t, slot) };
                    if index >= 0x7ff {
                        return Err(SolveError::Limit(Limit::Arena));
                    }
                    if index >= u32::from(n) {
                        return Err(SolveError::Malformed(Malformed::Param {
                            index, args: u32::from(n), at: core::panic::Location::caller(), goal: None, head: None,
                        }));
                    }
                }
            }
        }
        if matches!(regions, RegionEq::ErasedWildcard | RegionEq::Projection(_))
            && ((kx == TyKind::ReErased && is_region(ky)) || (ky == TyKind::ReErased && is_region(kx)))
        {
            continue;
        }
        if let (TyKind::ReParam(i), TyKind::ReParam(j)) = (kx, ky) {
            if tys.region_param(x, i) != tys.region_param(y, j) {
                return Ok(false);
            }
            continue;
        }
        // The index can be indirect in the arena. Its sort bit remains on the slot.
        if let (TyKind::Bound(d, i), TyKind::Bound(e, j))
            | (TyKind::Placeholder(d, i), TyKind::Placeholder(e, j)) = (kx, ky)
        {
            if d != e || (i ^ j) & CONST_SLOT != 0 || tys.slot_index(x, i) != tys.slot_index(y, j) {
                return Ok(false);
            }
            continue;
        }
        if bare(kx) != bare(ky) {
            pairs.clear();
            return Ok(false);
        }
        if let Children::List(l) | Children::ListThen(l, _) = children(kx) {
            let extra = usize::from(matches!(children(kx), Children::ListThen(..)));
            if idx(l.len) > (fold::MAX_WALK - walked).saturating_sub(pairs.len() + extra) {
                return Err(SolveError::Limit(Limit::Walk));
            }
        }
        if let TyKind::FnPtr(io, _) = kx {
            let binder = tys.fn_binder(x);
            if binder != tys.fn_binder(y) {
                return Ok(false);
            }
            if binder.bound_vars > 0x7ff || binder.effects.is_some_and(|bits| bits > 0x3ff) {
                return Err(SolveError::Limit(Limit::Arena));
            }
            if io.len == 0 {
                return Err(SolveError::Malformed(Malformed::Sort {
                    term: io.start, met: Met::List, at: core::panic::Location::caller(), goal: None,
                }));
            }
            for i in 0..io.len {
                let t = tys.shallow_resolve(tys.list_get(io, i));
                if let Some(met) = non_type(tys.kind(t)) {
                    return Err(SolveError::Malformed(Malformed::Sort {
                        term: t.0, met, at: core::panic::Location::caller(), goal: None,
                    }));
                }
            }
            binders.get_mut().push((pairs.len(), Some(binder.bound_vars)));
        } else if matches!(kx, TyKind::ExTrait(..) | TyKind::ExProj(..)) {
            binders.get_mut().push((pairs.len(), None));
        }
        // Equal bare kinds have the same children's shape.
        match (children(kx), children(ky)) {
            (Children::None, Children::None) => {}
            (Children::One(p), Children::One(q)) => pairs.push((p, q)),
            (Children::Two(p1, p2), Children::Two(q1, q2)) => {
                pairs.push((p1, q1));
                pairs.push((p2, q2));
            }
            (Children::List(l), Children::List(m)) => push_list(tys, l, m, pairs),
            (Children::ListThen(l, p), Children::ListThen(m, q)) => {
                push_list(tys, l, m, pairs);
                pairs.push((p, q));
            }
            (Children::None | Children::One(_) | Children::Two(..) | Children::List(_) | Children::ListThen(..), _) => {
                pairs.clear();
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn same_list<T: Tys>(tys: &T, l: List, m: List, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    same_list_with(tys, l, m, RegionEq::ErasedWildcard, pairs, cost)
}

fn same_list_with<T: Tys>(
    tys: &T, l: List, m: List, regions: RegionEq, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost,
) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    if l.len != m.len {
        return Ok(false);
    }
    for i in 0..l.len {
        if !same_with(tys, tys.list_get(l, i), tys.list_get(m, i), regions, pairs, cost)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two predicates are the same (terms by [`same`]).
fn same_pred<T: Tys>(tys: &T, a: Pred, b: Pred, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    same_pred_with(tys, a, b, RegionEq::ErasedWildcard, pairs, cost)
}

fn same_pred_with<T: Tys>(
    tys: &T, a: Pred, b: Pred, regions: RegionEq, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost,
) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    // Two-term predicates of one variant: their terms, pairwise.
    let two = match (a, b) {
        (Pred::Trait { trait_: t1, args: a1, polarity: p1 }, Pred::Trait { trait_: t2, args: a2, polarity: p2 }) => {
            return Ok(t1 == t2 && p1 == p2 && same_list_with(tys, a1, a2, regions, pairs, cost)?);
        }
        (Pred::ForFields { container: x, trait_: t1, args_after_self: a1 },
         Pred::ForFields { container: y, trait_: t2, args_after_self: a2 }) => {
            return Ok(t1 == t2 && same_with(tys, x, y, regions, pairs, cost)?
                && same_list_with(tys, a1, a2, regions, pairs, cost)?);
        }
        (Pred::HostEffect { trait_: t1, args: a1, constness: c1 }, Pred::HostEffect { trait_: t2, args: a2, constness: c2 }) => {
            return Ok(t1 == t2 && c1 == c2 && same_list_with(tys, a1, a2, regions, pairs, cost)?);
        }
        (Pred::ConstHolds { cond: c1, args: a1 }, Pred::ConstHolds { cond: c2, args: a2 }) => {
            return Ok(c1 == c2 && same_list_with(tys, a1, a2, regions, pairs, cost)?);
        }
        (Pred::WellFormed(x1), Pred::WellFormed(x2)) | (Pred::ConstEvaluatable(x1), Pred::ConstEvaluatable(x2)) => {
            return same_with(tys, x1, x2, regions, pairs, cost);
        }
        (Pred::DynCompatible(d1), Pred::DynCompatible(d2)) => return Ok(d1 == d2),
        (Pred::Projection { alias: x1, term: y1 }, Pred::Projection { alias: x2, term: y2 })
        | (Pred::NormalizesTo { alias: x1, term: y1 }, Pred::NormalizesTo { alias: x2, term: y2 })
        | (Pred::TypeOutlives { ty: x1, region: y1 }, Pred::TypeOutlives { ty: x2, region: y2 })
        | (Pred::RegionOutlives { a: x1, b: y1 }, Pred::RegionOutlives { a: x2, b: y2 })
        | (Pred::Subtype { a: x1, b: y1 }, Pred::Subtype { a: x2, b: y2 })
        | (Pred::Coerce { a: x1, b: y1 }, Pred::Coerce { a: x2, b: y2 })
        | (Pred::Eq { a: x1, b: y1 }, Pred::Eq { a: x2, b: y2 })
        | (Pred::ConstArgHasType { ct: x1, ty: y1 }, Pred::ConstArgHasType { ct: x2, ty: y2 }) => ((x1, x2), (y1, y2)),
        (Pred::Trait { .. } | Pred::Projection { .. } | Pred::NormalizesTo { .. }
        | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. } | Pred::WellFormed(_)
        | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. } | Pred::DynCompatible(_)
        | Pred::HostEffect { .. } | Pred::ConstHolds { .. } | Pred::ForFields { .. }
        | Pred::ConstArgHasType { .. } | Pred::Eq { .. }, _) => return Ok(false),
    };
    Ok(same_with(tys, two.0.0, two.0.1, regions, pairs, cost)?
        && same_with(tys, two.1.0, two.1.1, regions, pairs, cost)?)
}
