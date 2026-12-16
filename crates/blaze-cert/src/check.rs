//! The checker (certificates.md, "The checker"): proves a derivation against today's facts by
//! MATCHING ONLY. It never probes candidates, never binds an inference variable, never
//! backtracks: each row's goal is decoded once, each impl header named is instantiated once with
//! the arguments the row gives, and every comparison is structural equality of terms with
//! regions equal to any region (the solver does not relate regions: solve.md, "Not ported").
//! No normalisation is applied implicitly: where the solver normalised, the derivation says so
//! with a `Normalize` step, and a goal compared with a clause must equal it as written.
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
//! The cost is linear in the rows plus the impl heads inspected, headers instantiated and terms
//! compared; [`Cost`] counts each. Cycles: a back-edge from row `s` to its ancestor `t` (a later
//! row) is allowed exactly where the solver's path kind is coinductive: every row in `(s, t]`
//! (a superset of the cycle's goals, since nested references only go to earlier rows) is a
//! goal of an auto or coinductive trait or a projection, and at least one is a trait's.

use blaze_int::{Int, idx, len32};
use blaze_own::cap::Vec as CapVec;
use blaze_own::Alloc;
use blaze_solve::SolveError;
use blaze_solve::assembly::Clause;
use blaze_solve::canon::Decode;
use blaze_solve::error::{Limit, Malformed, Stop};
use blaze_solve::facts::{AdtFlags, Ask, Facts, ImplFlags, ImplHeader, ImplPolarity, Log, Portable, Question, Read, TraitFlags};
use blaze_solve::fold::{self, Inst, Scratch};
use blaze_solve::object_shape::{shape_of_ty, shape_with_principal};
use blaze_solve::term::{AliasKind, Children, Def, Lang, List, Mutbl, Polarity, Pred, Rigid, Shape, Ty, TyKind, UintTy, Var, VarKind, children, is_region};
use blaze_solve::tys::Tys;

use crate::derivation::{Builtin, Step, StepId, View};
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
    /// A `dyn` with projection bounds (the solver's replacement of projections is not checked
    /// yet): refused, never accepted.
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
        self.0.0.clear();
    }

    fn as_slice(&self) -> &[Read] {
        self.0.0.as_slice()
    }
}

impl Log for FactReads<'_> {
    fn note(&mut self, read: Read) -> Result<(), SolveError> {
        with alloc = self.0.1 {
            self.0.0.push(read);
        }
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
    words: Guarded<'a, CapVec<u32>>,
    terms: Guarded<'a, CapVec<Ty>>,
    goals: Guarded<'a, CapVec<Pred>>,
    expected: Guarded<'a, CapVec<Pred>>,
    /// Per row: 1 a projection, 2 an auto or coinductive trait's goal, 3 anything else.
    class: Guarded<'a, CapVec<u8>>,
    forced: Guarded<'a, CapVec<u32>>,
    coinductive: Guarded<'a, CapVec<u32>>,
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

/// A row's rule as the checker and the emitter share it ([`Checker::expect`]).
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
            words: guard(CapVec::new(), alloc),
            terms: guard(CapVec::new(), alloc),
            goals: guard(CapVec::new(), alloc),
            expected: guard(CapVec::new(), alloc),
            class: guard(CapVec::new(), alloc),
            forced: guard(CapVec::new(), alloc),
            coinductive: guard(CapVec::new(), alloc),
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
        self.goals.0.clear();
        self.class.0.clear();
        for row in 0..view.rows() {
            let step = StepId(row);
            cost.rows += 1;
            let goal = self.decode_goal(tys, view, step, &mut cost)?;
            with alloc = self.alloc {
                self.goals.0.push(goal);
            }
            let class = class_of(&ask, &mut reads, goal).map_err(|s| stop(step, s))?;
            with alloc = self.alloc {
                self.class.0.push(class);
            }
            let rule = match view.step(step) {
                // Checked once every row is decoded: its target is a later row.
                Step::Coinductive { .. } => continue,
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
            self.expect(tys, &ask, &mut reads, env, step, goal, rule, &mut cost)?;
            self.nested_are(tys, view, step, &mut cost)?;
        }
        self.cycles(tys, view, &mut cost)?;
        Ok(Checked { view, reads, cost })
    }

    /// The row `step` proving `goal` by `rule` applies, and `self.expected` is its nested goals
    /// in order. `Impl` and `Normalize` take their arguments from `self.terms`. The one home of
    /// each rule's check: the checker runs it per row, the emitter (emit.rs) runs it to build
    /// the row, so a built row's nested steps are what the check will compare by construction.
    pub(crate) fn expect<T: Tys, F: Facts>(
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
        self.expected.0.clear();
        match rule {
            RowRule::Impl(impl_) => {
                let Pred::Trait { trait_, args: gargs, polarity } = goal else { return Err(CheckError::NotTrait { step }) };
                let h = ask.impl_header(reads, impl_).map_err(|s| stop(step, s))?;
                cost.headers += 1;
                check_impl_header(step, impl_, trait_, h)?;
                if !matches!((h.polarity, polarity), (ImplPolarity::Positive, Polarity::Positive) | (ImplPolarity::Negative, Polarity::Negative)) {
                    return Err(CheckError::Polarity { step, impl_ });
                }
                if len32(self.terms.0.len()) != Ok(h.generics) {
                    return Err(CheckError::ArgCount { step, want: h.generics, have: self.terms.0.len() });
                }
                let w = &mut self.work;
                let header = with alloc = self.alloc { import_list(tys, &mut w.scratch, h.portable, h.args, &self.terms.0, &mut w.list.0) }.map_err(solve(step))?;
                if !(with alloc = self.alloc {
                    same_list(tys, header, gargs, &mut w.pairs.0, cost)
                }).map_err(solve(step))? {
                    return Err(CheckError::HeaderMismatch { step, impl_ });
                }
                for &p in h.where_clauses {
                    let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, h.portable, p, &self.terms.0, &mut w.list.0) }.map_err(solve(step))?;
                    with alloc = self.alloc {
                        self.expected.0.push(p);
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
                    same_pred(tys, c.pred, goal, &mut self.work.pairs.0, cost)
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

    /// The arguments [`Checker::expect`] reads for an `Impl` or `Normalize` row.
    pub(crate) fn set_terms(&mut self, args: &[Ty]) {
        self.terms.0.clear();
        with alloc = self.alloc {
            self.terms.0.extend_from_slice(args);
        }
    }

    /// The nested goals the last [`Checker::expect`] gave, in order.
    pub(crate) fn expected(&self) -> &[Pred] {
        &self.expected.0
    }

    fn decode_words<T: Tys>(
        &mut self,
        tys: &mut T,
        words: crate::derivation::Words<'_>,
        step: StepId,
        cost: &mut Cost,
    ) -> Result<Option<Pred>, CheckError> {
        self.words.0.clear();
        with alloc = self.alloc {
            words.copy_into(&mut self.words.0);
        }
        cost.words_decoded += self.words.0.len().widen_to::<u64>();
        self.decode.run(tys, &self.words.0).map_err(|error| CheckError::Goal { step, error })
    }

    fn decode_goal<T: Tys>(&mut self, tys: &mut T, view: View<'_>, step: StepId, cost: &mut Cost) -> Result<Pred, CheckError> {
        let p = self.decode_words(tys, view.goal(step), step, cost)?;
        let mut extra = false;
        while self.decode.take_ty().is_some() {
            extra = true;
        }
        match p {
            Some(p) if !extra => Ok(p),
            _ => Err(CheckError::GoalWords { step }),
        }
    }

    /// The row's argument terms into `self.terms`, in order.
    fn decode_args<T: Tys>(&mut self, tys: &mut T, args: crate::derivation::Words<'_>, step: StepId, cost: &mut Cost) -> Result<(), CheckError> {
        let p = self.decode_words(tys, args, step, cost)?;
        self.terms.0.clear();
        while let Some(t) = self.decode.take_ty() {
            with alloc = self.alloc {
                self.terms.0.push(t);
            }
        }
        self.terms.0.reverse();
        if p.is_some() {
            return Err(CheckError::ArgWords { step });
        }
        Ok(())
    }

    /// The row's nested steps are exactly `self.expected`, in order.
    fn nested_are<T: Tys>(&mut self, tys: &T, view: View<'_>, step: StepId, cost: &mut Cost) -> Result<(), CheckError> {
        let have = view.nested_len(step);
        if len32(self.expected.0.len()) != Ok(have) {
            return Err(CheckError::NestedCount { step, want: self.expected.0.len(), have });
        }
        for (clause, child) in (0u32..).zip(view.nested(step)) {
            // `child < step` (View::read): decoded already.
            let got = self.goals.0[idx(child.0)];
            let want = self.expected.0[idx(clause)];
            if !(with alloc = self.alloc {
                same_pred(tys, want, got, &mut self.work.pairs.0, cost)
            }).map_err(solve(step))? {
                return Err(CheckError::NestedMismatch { step, clause });
            }
        }
        Ok(())
    }

    /// Every back-edge: its goal is its target's, and the rows between are coinductive (the
    /// module doc). Prefix counts make each one O(1).
    fn cycles<T: Tys>(&mut self, tys: &T, view: View<'_>, cost: &mut Cost) -> Result<(), CheckError> {
        self.forced.0.clear();
        self.coinductive.0.clear();
        let (mut f, mut c) = (0u32, 0u32);
        with alloc = self.alloc {
            self.forced.0.push(0);
            self.coinductive.0.push(0);
        }
        for &k in self.class.0.iter() {
            f += u32::from(k == FORCED);
            c += u32::from(k == COINDUCTIVE);
            with alloc = self.alloc {
                self.forced.0.push(f);
                self.coinductive.0.push(c);
            }
        }
        for row in 0..view.rows() {
            let step = StepId(row);
            let Step::Coinductive { target } = view.step(step) else { continue };
            let (g, t) = (self.goals.0[idx(row)], self.goals.0[idx(target.0)]);
            if !(with alloc = self.alloc {
                same_pred(tys, g, t, &mut self.work.pairs.0, cost)
            }).map_err(solve(step))? {
                return Err(CheckError::BackEdgeGoal { step, target });
            }
            let (lo, hi) = (idx(row) + 1, idx(target.0) + 1);
            if self.forced.0[hi] != self.forced.0[lo] || self.coinductive.0[hi] == self.coinductive.0[lo] {
                return Err(CheckError::InductiveCycle { step });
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
        if len32(self.terms.0.len()) != Ok(h.generics) {
            return Err(CheckError::ArgCount { step, want: h.generics, have: self.terms.0.len() });
        }
        if ad.parent_generics.checked_add(ad.own_generics) != Some(aargs.len) {
            return Err(CheckError::Assoc { step, item });
        }
        let w = &mut self.work;
        let header = with alloc = self.alloc { import_list(tys, &mut w.scratch, h.portable, h.args, &self.terms.0, &mut w.list.0) }.map_err(solve(step))?;
        if header.len != ad.parent_generics {
            return Err(CheckError::HeaderMismatch { step, impl_ });
        }
        for i in 0..header.len {
            let (x, y) = (tys.list_get(header, i), tys.list_get(aargs, i));
            if !(with alloc = self.alloc {
                same(tys, x, y, &mut w.pairs.0, cost)
            }).map_err(solve(step))? {
                return Err(CheckError::HeaderMismatch { step, impl_ });
            }
        }
        let Some(ia) = h.assoc.iter().find(|a| a.trait_item == item) else { return Err(CheckError::Assoc { step, item }) };
        if ia.is_default || ia.own_generics != ad.own_generics {
            return Err(CheckError::Assoc { step, item });
        }
        // The value is over the impl's generics, then the item's own (the alias's tail).
        w.cons.0.clear();
        with alloc = self.alloc {
            w.cons.0.extend_from_slice(&self.terms.0);
        }
        for i in ad.parent_generics..aargs.len {
            with alloc = self.alloc {
                w.cons.0.push(tys.list_get(aargs, i));
            }
        }
        let value = fold::import(tys, &mut w.scratch, h.portable, ia.value, Inst { args: &w.cons.0, bound: &[] }).map_err(solve(step))?;
        if !(with alloc = self.alloc {
            same(tys, value, term, &mut w.pairs.0, cost)
        }).map_err(solve(step))? {
            return Err(CheckError::Projection { step });
        }
        for &p in h.where_clauses {
            let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, h.portable, p, &self.terms.0, &mut w.list.0) }.map_err(solve(step))?;
            with alloc = self.alloc {
                self.expected.0.push(p);
            }
        }
        Ok(())
    }

    /// The expected nested goals `trait_(t)` for each constituent in `self.work.cons`.
    fn constituent_goals<T: Tys>(&mut self, tys: &mut T, step: StepId, trait_: Def) -> Result<(), CheckError> {
        for i in 0..self.work.cons.0.len() {
            let t = self.work.cons.0[i];
            let args = tys.mk_list(&[t]).map_err(solve(step))?;
            with alloc = self.alloc {
                self.expected.0.push(Pred::Trait { trait_, args, polarity: Polarity::Positive });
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
        let (trait_, self_ty, _) = trait_self(tys, goal, step)?;
        let td = ask.trait_def(reads, trait_).map_err(|s| stop(step, s))?;
        let k = tys.kind(self_ty);
        let w = &mut self.work;
        w.cons.0.clear();
        let holds = match rule {
            Builtin::Sized | Builtin::MetaSized => {
                let meta = rule == Builtin::MetaSized;
                let lang = if meta { Lang::MetaSized } else { Lang::Sized };
                td.lang == Some(lang) && (with alloc = self.alloc {
                    sizedness(tys, ask, reads, w, k, meta, cost)
                }).map_err(|s| stop(step, s))?
            }
            Builtin::CopyClone => matches!(td.lang, Some(Lang::Copy | Lang::Clone)) && (with alloc = self.alloc {
                copy_clone(tys, k, &mut w.cons.0)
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
        self.work.cons.0.clear();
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
        let (trait_, self_ty, gargs) = trait_self(tys, goal, step)?;
        let td = ask.trait_def(reads, trait_).map_err(|s| stop(step, s))?;
        if matches!(td.lang, Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized)) {
            return Err(refuse);
        }
        let TyKind::Dynamic(preds, _) = tys.kind(self_ty) else { return Err(refuse) };
        if bound >= preds.len {
            return Err(refuse);
        }
        for i in 0..preds.len {
            if matches!(tys.kind(tys.list_get(preds, i)), TyKind::ExProj(..)) {
                return Err(CheckError::ObjectProjections { step });
            }
        }
        // `assemble_object`: no object candidate at all when the principal is not dyn
        // compatible.
        if let TyKind::ExTrait(pd, _) = tys.kind(tys.list_get(preds, 0)) {
            let principal = ask.trait_def(reads, pd).map_err(|s| stop(step, s))?;
            if !principal.flags.has(TraitFlags::DYN_COMPATIBLE) {
                return Err(refuse);
            }
        }
        let w = &mut self.work;
        w.list.0.clear();
        match tys.kind(tys.list_get(preds, bound)) {
            TyKind::ExAuto(d) if d == trait_ && gargs.len == 1 => with alloc = self.alloc { w.list.0.push(self_ty) },
            TyKind::ExTrait(d, l) if d == trait_ && bound == 0 && Some(gargs.len) == l.len.checked_add(1) => {
                with alloc = self.alloc {
                    w.list.0.push(self_ty);
                }
                for i in 0..l.len {
                    let (x, y) = (tys.list_get(gargs, i + 1), tys.list_get(l, i));
                    if !(with alloc = self.alloc {
                        same(tys, x, y, &mut w.pairs.0, cost)
                    }).map_err(solve(step))? {
                        return Err(refuse);
                    }
                    with alloc = self.alloc {
                        w.list.0.push(x);
                    }
                }
            }
            TyKind::ExAuto(_) | TyKind::ExTrait(..) | TyKind::ExProj(..)
            | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            | TyKind::Str | TyKind::Never | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_)
            | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..) | TyKind::Array(..)
            | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..) | TyKind::Foreign(_)
            | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
            | TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(_) | TyKind::Placeholder(..)
            | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
            | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_) => return Err(refuse),
        }
        cost.headers += 1;
        // `step_object`: the trait's supertraits, then its non-generic associated types' bounds,
        // over the assumption's arguments.
        for &p in td.supertraits {
            let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, td.portable, p, &w.list.0, &mut w.cons.0) }.map_err(solve(step))?;
            with alloc = self.alloc {
                self.expected.0.push(p);
            }
        }
        for at in td.assoc {
            if at.own_generics != 0 {
                continue;
            }
            let (s, e) = (idx(at.bounds_start), idx(at.bounds_start) + idx(at.bounds_len));
            let Some(bs) = td.item_bounds.get(s..e) else { return Err(CheckError::Solve { step, error: SolveError::Malformed(bad_pred()) }) };
            for &p in bs {
                let p = with alloc = self.alloc { import_pred(tys, &mut w.scratch, td.portable, p, &w.list.0, &mut w.cons.0) }.map_err(solve(step))?;
                with alloc = self.alloc {
                    self.expected.0.push(p);
                }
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
        w.list.0.clear();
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
                let Some(&p) = td.item_bounds.get(idx(at.bounds_start) + idx(bound)) else { return Err(refuse) };
                with alloc = self.alloc { list_into(tys, aargs, &mut w.list.0) };
                cost.headers += 1;
                with alloc = self.alloc { import_pred(tys, &mut w.scratch, td.portable, p, &w.list.0, &mut w.cons.0) }.map_err(solve(step))?
            }
            (_, AliasKind::Opaque) => {
                let op = ask.opaque(reads, def).map_err(|s| stop(step, s))?;
                // Where the hidden type is visible, the solver proves through it.
                if op.hidden.is_some() {
                    return Err(refuse);
                }
                let Some(&p) = op.bounds.get(idx(bound)) else { return Err(refuse) };
                with alloc = self.alloc { list_into(tys, args, &mut w.list.0) };
                cost.headers += 1;
                with alloc = self.alloc { import_pred(tys, &mut w.scratch, op.portable, p, &w.list.0, &mut w.cons.0) }.map_err(solve(step))?
            }
            (Rigid::No, AliasKind::Projection)
            | (_, AliasKind::Inherent | AliasKind::Free | AliasKind::Const) => return Err(refuse),
        };
        if !(with alloc = self.alloc {
            same_pred(tys, want, goal, &mut w.pairs.0, cost)
        }).map_err(solve(step))? {
            return Err(refuse);
        }
        Ok(())
    }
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
        Pred::Trait { trait_, .. } => {
            let d = ask.trait_def(reads, trait_)?;
            if d.flags.has(TraitFlags::AUTO) || d.flags.has(TraitFlags::COINDUCTIVE) { COINDUCTIVE } else { FORCED }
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
                w.cons.0.push(tys.list_get(l, l.len - 1));
            }
            true
        }
        TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                w.cons.0.push(tys.list_get(l, i));
            }
            true
        }
        TyKind::Adt(d, args) => {
            let adt = ask.adt(reads, d)?;
            cost.headers += 1;
            if let Some(t) = adt.sized_tail {
                list_into(tys, args, &mut w.list.0);
                let tail = fold::import(tys, &mut w.scratch, adt.portable, t, Inst { args: &w.list.0, bound: &[] })?;
                w.cons.0.push(tail);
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
            w.cons.0.push(tys.mk(TyKind::Slice(u8_))?);
            true
        }
        TyKind::RawPtr(e, _) | TyKind::Ref(_, e, _) | TyKind::OutRef(_, e) | TyKind::Array(e, _) | TyKind::Slice(e) | TyKind::Pat(e, _) => {
            w.cons.0.push(e);
            true
        }
        TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                w.cons.0.push(tys.list_get(l, i));
            }
            true
        }
        TyKind::Closure(def, args) if args.len >= 3 => {
            let env = tys.list_get(args, args.len - 1);
            if tys.kind(tys.shallow_resolve(env)) == TyKind::Foreign(def) {
                return Ok(false);
            }
            w.cons.0.push(env);
            true
        }
        TyKind::Coroutine(_, args) if args.len >= 2 => {
            w.cons.0.push(tys.list_get(args, 1));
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
                w.cons.0.push(tys.list_get(args, 0));
            } else {
                list_into(tys, args, &mut w.list.0);
                for &f in adt.fields {
                    let t = fold::import(tys, &mut w.scratch, adt.portable, f, Inst { args: &w.list.0, bound: &[] })?;
                    w.cons.0.push(t);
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
                    list_into(tys, args, &mut w.list.0);
                    let t = fold::import(tys, &mut w.scratch, op.portable, h, Inst { args: &w.list.0, bound: &[] })?;
                    w.cons.0.push(t);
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
        other => other,
    }
}

fn push_list<T: Tys>(tys: &T, l: List, m: List, pairs: &mut CapVec<(Ty, Ty)>) using alloc: Alloc<'_> {
    for i in 0..l.len.min(m.len) {
        pairs.push((tys.list_get(l, i), tys.list_get(m, i)));
    }
}

/// Whether `a` and `b` are the same term, any region equal to any region: an explicit stack,
/// no binding, at most `fold::MAX_WALK` pairs.
fn same<T: Tys>(tys: &T, a: Ty, b: Ty, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    pairs.clear();
    pairs.push((a, b));
    let mut walked = 0usize;
    while let Some((x, y)) = pairs.pop() {
        walked += 1;
        if walked > fold::MAX_WALK {
            pairs.clear();
            return Err(SolveError::Limit(Limit::Walk));
        }
        cost.nodes_compared += 1;
        let (x, y) = (tys.shallow_resolve(x), tys.shallow_resolve(y));
        if x == y {
            // One handle is one term (the arena hash-conses).
            continue;
        }
        let (kx, ky) = (tys.kind(x), tys.kind(y));
        if is_region(kx) && is_region(ky) {
            continue;
        }
        if bare(kx) != bare(ky) {
            pairs.clear();
            return Ok(false);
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
    if l.len != m.len {
        return Ok(false);
    }
    for i in 0..l.len {
        if !same(tys, tys.list_get(l, i), tys.list_get(m, i), pairs, cost)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two predicates are the same (terms by [`same`]).
fn same_pred<T: Tys>(tys: &T, a: Pred, b: Pred, pairs: &mut CapVec<(Ty, Ty)>, cost: &mut Cost) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    // Two-term predicates of one variant: their terms, pairwise.
    let two = match (a, b) {
        (Pred::Trait { trait_: t1, args: a1, polarity: p1 }, Pred::Trait { trait_: t2, args: a2, polarity: p2 }) => {
            return Ok(t1 == t2 && p1 == p2 && same_list(tys, a1, a2, pairs, cost)?);
        }
        (Pred::HostEffect { trait_: t1, args: a1, constness: c1 }, Pred::HostEffect { trait_: t2, args: a2, constness: c2 }) => {
            return Ok(t1 == t2 && c1 == c2 && same_list(tys, a1, a2, pairs, cost)?);
        }
        (Pred::ConstHolds { cond: c1, args: a1 }, Pred::ConstHolds { cond: c2, args: a2 }) => {
            return Ok(c1 == c2 && same_list(tys, a1, a2, pairs, cost)?);
        }
        (Pred::WellFormed(x1), Pred::WellFormed(x2)) | (Pred::ConstEvaluatable(x1), Pred::ConstEvaluatable(x2)) => {
            return same(tys, x1, x2, pairs, cost);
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
    Ok(same(tys, two.0.0, two.0.1, pairs, cost)? && same(tys, two.1.0, two.1.1, pairs, cost)?)
}
