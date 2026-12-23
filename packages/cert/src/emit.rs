//! The emitter (certificates.md, "The emitter is the next piece"): the derivation of a goal a
//! recording solver (`Solver<'_, Derivations<'_>>`, blaze-solve witness.rs) proved, as the
//! bytes the checker reads.
//!
//! The solver records only its CHOICE per framed goal (the candidate its merge kept); this
//! module rebuilds each row from that choice with the checker's own rule function
//! ([`Checker::apply_rule`]): the impl's arguments by matching its header against the goal, and
//! the row's nested goals as `apply_rule` computes them. So a row's nested steps are what the
//! check compares, by construction, and every row is checked once as it is built (a solver
//! choice the certificate cannot express is a typed [`NotCertifiable`], never a row that fails
//! later). The rules and what each becomes:
//!
//! | solver rule | certificate |
//! |---|---|
//! | trait `Impl` | `Impl` |
//! | trait `Env(i)` | `Env` (a `MetaSized` goal by a `Sized` clause: refused by `apply_rule`) |
//! | builtin `Sizedness`, `CopyClone` | `Builtin` Sized / MetaSized / CopyClone |
//! | builtin `Certain(Yes)` | `Builtin` Error for the error type, childless `Auto` for pointer Unpin, or `Builtin` PointeeSized, Tuple, FnPtr, AnyType by lang |
//! | structural `Auto` | `Auto` |
//! | builtin `Object` | `Object` (the auto bound, or the principal for itself and its supertraits) |
//! | alias `Bound` (self bounds) on a trait goal | `AliasBound` |
//! | alias `Impl` on a projection's `NormalizesTo` | `Normalize` |
//! | alias `Object(i)` on a projection's `NormalizesTo` | `Object` (the selected projection binding) |
//! | everything else (FnTrait, AsyncFnTrait, TraitAlias, Unsize*, WellFormed, alias Env, Rigid, builtin normalizations, coherence) | [`NotCertifiable::Unsupported`] |
//!
//! Cycles: a nested goal already open on the walk is a back-edge row closed with its ancestor
//! (`Builder::close_cycle`). The emitter never decides a cycle is allowed: the checker refuses
//! an inductive one (`InductiveCycle`), so it stays the only trust anchor.
//!
//! Inference: the root is taken through the final substitution when emitted; a variable left
//! is `NotCertifiable::Inference`. An impl parameter the goal does not fix is `Unconstrained`.
//!
//! Every walk is an explicit stack of at most [`MAX_EMIT_DEPTH`] frames; a certificate holds at
//! most [`MAX_EMIT_ROWS`] rows (rule 18).

use blaze_int::len32;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, LinearGuard};
use blaze_solve::assembly::{BuiltinSource, Clause, EnvId, Goal, Rule, Source};
use blaze_solve::error::{SolveError, Stop};
use blaze_solve::eval::Solver;
use blaze_solve::facts::{Ask, Facts};
use blaze_solve::fold::{self, Scratch};
use blaze_solve::term::{Certainty, Def, Flags, Lang, List, Pred, Ty, TyKind, TypingMode, VarKind};
use blaze_solve::tys::{Relate, Tys};
use blaze_solve::witness::Derivations;
use blaze_solve::{alias, builtin, coherence, structural, trait_goals};

use crate::check::{CheckError, Checker, Cost, FactReads, RowRule, import_list};
use crate::derivation::{BuildError, Builder, Builtin, By, StepId};
use crate::guarded::{Guarded, guard};

pub const MAX_EMIT_ROWS: usize = 1 << 16;
pub const MAX_EMIT_DEPTH: usize = 1 << 10;

/// Why a proved goal gets no certificate. The whole certificate is refused: no partial one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotCertifiable {
    /// The solver chose `rule` for `goal` and the certificate has no step for it.
    Unsupported { rule: Rule, goal: Pred },
    /// A nested goal neither a trait goal nor a projection (an outlives clause, say).
    Goal { goal: Pred },
    /// The goal holds an inference variable after the final substitution.
    Inference { goal: Pred },
    /// No `Yes` choice was recorded for a goal the derivation needs.
    NoChoice { goal: Pred },
    /// An impl parameter the goal does not fix.
    Unconstrained { goal: Pred, impl_: Def },
    /// The row the chosen rule gives does not check (the solver and the checker disagree).
    Refused(CheckError),
    Build(BuildError),
    Stop(Stop),
    TooMany { rows: usize },
    RowOverflow(blaze_int::Narrowed),
    TooDeep { depth: usize },
}

impl core::fmt::Display for NotCertifiable {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "blaze-cert: cannot certify goal: {self:?}")
    }
}

impl core::error::Error for NotCertifiable {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::RowOverflow(cause) => Some(cause),
            Self::Refused(cause) => Some(cause),
            Self::Build(cause) => Some(cause),
            Self::Stop(Stop::Error(cause)) => Some(cause),
            Self::Unsupported { .. } | Self::Goal { .. } | Self::Inference { .. }
            | Self::NoChoice { .. } | Self::Unconstrained { .. } | Self::Stop(Stop::Need(_))
            | Self::TooMany { .. } | Self::TooDeep { .. } => None,
        }
    }
}

impl NotCertifiable {
    pub const REASONS: [&'static str; 10] =
        ["unsupported", "goal", "inference", "no_choice", "unconstrained", "refused", "build", "stop", "too_many", "too_deep"];

    pub fn reason(&self) -> usize {
        match self {
            NotCertifiable::Unsupported { .. } => 0,
            NotCertifiable::Goal { .. } => 1,
            NotCertifiable::Inference { .. } => 2,
            NotCertifiable::NoChoice { .. } => 3,
            NotCertifiable::Unconstrained { .. } => 4,
            NotCertifiable::Refused(_) => 5,
            NotCertifiable::Build(_) => 6,
            NotCertifiable::Stop(_) => 7,
            NotCertifiable::TooMany { .. } | NotCertifiable::RowOverflow(_) => 8,
            NotCertifiable::TooDeep { .. } => 9,
        }
    }
}

fn se(e: SolveError) -> NotCertifiable {
    NotCertifiable::Stop(Stop::Error(e))
}

/// What the emitter did, counted: the count line.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Count {
    /// Goals certified.
    pub goals: u64,
    /// Rows written, by tag (certificates.md's order; 7 is the back-edge).
    pub steps: [u64; 8],
    /// Goals refused, by [`NotCertifiable::reason`].
    pub not_certifiable: [u64; 10],
}

const TAGS: [&str; 8] = ["impl", "env", "builtin", "auto", "object", "alias_bound", "normalize", "coinductive"];

impl core::fmt::Display for Count {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "certificates: goals={} steps:", self.goals)?;
        for (n, c) in TAGS.iter().zip(self.steps) {
            write!(f, " {n}={c}")?;
        }
        write!(f, " not_certifiable:")?;
        for (n, c) in NotCertifiable::REASONS.iter().zip(self.not_certifiable) {
            write!(f, " {n}={c}")?;
        }
        Ok(())
    }
}

fn tag(r: RowRule) -> usize {
    match r {
        RowRule::Impl(_) => 0,
        RowRule::Env(_) => 1,
        RowRule::Builtin(_) => 2,
        RowRule::Auto => 3,
        RowRule::Object(_) => 4,
        RowRule::AliasBound(_) => 5,
        RowRule::Normalize(_) => 6,
    }
}

/// An open row of the walk: its nested goals `kids[kids_lo..kids_hi]`, the next one `next`,
/// the rows written for those before it from `ids_lo`.
#[derive(Clone, Copy)]
struct Open {
    goal: Pred,
    rule: RowRule,
    args_lo: usize,
    args_hi: usize,
    kids_hi: usize,
    kids_lo: usize,
    next: usize,
    ids_lo: usize,
}

/// The emitter's reusable tables, in the allocator the caller names.
pub struct Emitter<'a> {
    alloc: Alloc<'a>,
    checker: Checker<'a>,
    scratch: Scratch<'a>,
    reads: FactReads<'a>,
    env: Guarded<'a, CapVec<Clause>>,
    frames: Guarded<'a, CapVec<Open>>,
    args: Guarded<'a, CapVec<Ty>>,
    kids: Guarded<'a, CapVec<Pred>>,
    ids: Guarded<'a, CapVec<StepId>>,
    /// Rows written, by goal (sorted): a goal two rows need is one row.
    memo: Guarded<'a, CapVec<(Pred, StepId)>>,
    /// Back-edges waiting for their ancestor's row: (back-edge, the ancestor's frame index).
    backs: Guarded<'a, CapVec<(StepId, usize)>>,
    list: Guarded<'a, CapVec<Ty>>,
    count: Count,
}

impl<'a> Emitter<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Emitter<'a> {
        Emitter {
            alloc,
            checker: Checker::new_in(alloc),
            scratch: Scratch::new_in(alloc),
            reads: FactReads::new(alloc),
            env: guard(CapVec::new(), alloc),
            frames: guard(CapVec::new(), alloc),
            args: guard(CapVec::new(), alloc),
            kids: guard(CapVec::new(), alloc),
            ids: guard(CapVec::new(), alloc),
            memo: guard(CapVec::new(), alloc),
            backs: guard(CapVec::new(), alloc),
            list: guard(CapVec::new(), alloc),
            count: Count::default(),
        }
    }

    pub fn count(&self) -> Count {
        self.count
    }

    /// Writes to `out` the certificate of `root`, which `solver` answered `Yes` in `env` and
    /// `mode`. The arena's bindings are as they were after (a snapshot is rolled back).
    pub fn emit<'s, T: Tys, F: Facts>(
        &mut self,
        solver: &mut Solver<'s, Derivations<'s>>,
        tys: &mut T,
        facts: &F,
        mode: TypingMode,
        env: EnvId,
        root: Pred,
        out: &mut CapVec<u8>,
    ) -> Result<(), NotCertifiable> using alloc: Alloc<'_> {
        let mut steps = [0u64; 8];
        let r = {
            let snap = tys.snapshot();
            // Restore the caller's bindings even if a fact query or output allocation unwinds.
            let mut arena = LinearGuard::new(tys, |arena| arena.rollback_to(snap));
            self.run(solver, &mut **arena, facts, mode, env, root, out, &mut steps)
        };
        match &r {
            Ok(()) => {
                self.count.goals = self.count.goals.saturating_add(1);
                for (c, s) in self.count.steps.iter_mut().zip(steps) {
                    *c = c.saturating_add(s);
                }
            }
            Err(e) => {
                if let Some(count) = self.count.not_certifiable.get_mut(e.reason()) {
                    *count = count.saturating_add(1);
                }
            }
        }
        r
    }

    fn run<'s, T: Tys, F: Facts>(
        &mut self,
        solver: &mut Solver<'s, Derivations<'s>>,
        tys: &mut T,
        facts: &F,
        mode: TypingMode,
        env: EnvId,
        root: Pred,
        out: &mut CapVec<u8>,
        steps: &mut [u64; 8],
    ) -> Result<(), NotCertifiable> using alloc: Alloc<'_> {
        self.frames.get_mut().clear();
        self.args.get_mut().clear();
        self.kids.get_mut().clear();
        self.ids.get_mut().clear();
        self.memo.get_mut().clear();
        self.backs.get_mut().clear();
        self.reads.clear();
        self.env.get_mut().clear();
        with alloc = self.alloc {
            self.env.get_mut().extend_from_slice(solver.env_clauses(env));
        }
        let ask = Ask::new(facts);
        let root = self.resolved(tys, root)?;
        let mut b = Builder::new_in(self.alloc);
        self.open(solver, tys, &ask, mode, env, root, b.rows())?;
        while let Some(mut top) = self.frames.get_mut().pop() {
            let missing = NotCertifiable::NoChoice { goal: top.goal };
            if top.next < top.kids_hi {
                let &g = self.kids.as_slice().get(top.next).ok_or(missing)?;
                top.next += 1;
                // Keep the ancestor visible while checking for a back-edge.
                with alloc = self.alloc { self.frames.get_mut().push(top) };
                if let Ok(i) = self.memo.as_slice().binary_search_by(|(p, _)| p.cmp(&g)) {
                    let &(_, id) = self.memo.as_slice().get(i).ok_or(missing)?;
                    with alloc = self.alloc {
                        self.ids.get_mut().push(id);
                    }
                } else if let Some(j) = self.frames.iter().position(|f| f.goal == g) {
                    let s = b.back_edge(&*tys, g).map_err(NotCertifiable::Build)?;
                    steps[7] += 1;
                    with alloc = self.alloc {
                        self.backs.get_mut().push((s, j));
                        self.ids.get_mut().push(s);
                    }
                } else {
                    if self.frames.len() >= MAX_EMIT_DEPTH {
                        return Err(NotCertifiable::TooDeep { depth: self.frames.len() });
                    }
                    self.open(solver, tys, &ask, mode, env, g, b.rows())?;
                }
                continue;
            }
            // Every nested step is written: this row.
            let args = self.args.as_slice().get(top.args_lo..top.args_hi).ok_or(missing)?;
            let by = match top.rule {
                RowRule::Impl(impl_) => By::Impl { impl_, args },
                RowRule::Normalize(impl_) => By::Normalize { impl_, args },
                RowRule::Env(clause) => By::Env { clause },
                RowRule::Builtin(r) => By::Builtin(r),
                RowRule::Auto => By::Auto,
                RowRule::Object(bound) => By::Object { bound },
                RowRule::AliasBound(bound) => By::AliasBound { bound },
            };
            let ids = self.ids.as_slice().get(top.ids_lo..).ok_or(missing)?;
            let s = b.push(&*tys, top.goal, by, ids).map_err(NotCertifiable::Build)?;
            *steps.get_mut(tag(top.rule)).ok_or(missing)? += 1;
            if b.rows() > MAX_EMIT_ROWS {
                return Err(NotCertifiable::TooMany { rows: b.rows() });
            }
            self.ids.get_mut().truncate(top.ids_lo);
            self.args.get_mut().truncate(top.args_lo);
            self.kids.get_mut().truncate(top.kids_lo);
            let depth = self.frames.len();
            let mut i = 0;
            while let Some(&(back, ancestor)) = self.backs.as_slice().get(i) {
                if ancestor == depth {
                    b.close_cycle(back, s).map_err(NotCertifiable::Build)?;
                    self.backs.get_mut().remove_swap(i);
                } else {
                    i += 1;
                }
            }
            if let Err(at) = self.memo.as_slice().binary_search_by(|(p, _)| p.cmp(&top.goal)) {
                with alloc = self.alloc {
                    self.memo.get_mut().insert_shift(at, (top.goal, s));
                    self.ids.get_mut().push(s);
                }
            }
        }
        b.finish(out).map_err(NotCertifiable::Build)
    }

    /// `goal` through the final substitution; a variable left refuses it.
    fn resolved<T: Tys>(&mut self, tys: &mut T, goal: Pred) -> Result<Pred, NotCertifiable> {
        let (p, terms) = match goal {
            Pred::Trait { trait_, args, polarity } => {
                self.list.get_mut().clear();
                for i in 0..args.len {
                    let t = tys.list_get(args, i);
                    let t = fold::resolve(tys, &mut self.scratch, t).map_err(se)?;
                    with alloc = self.alloc {
                        self.list.get_mut().push(t);
                    }
                }
                let args = tys.mk_list(self.list.as_slice()).map_err(se)?;
                (Pred::Trait { trait_, args, polarity }, args)
            }
            Pred::Projection { alias, term } => {
                let alias = fold::resolve(tys, &mut self.scratch, alias).map_err(se)?;
                let term = fold::resolve(tys, &mut self.scratch, term).map_err(se)?;
                let both = tys.mk_list(&[alias, term]).map_err(se)?;
                (Pred::Projection { alias, term }, both)
            }
            Pred::NormalizesTo { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
            | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
            | Pred::DynCompatible(_) | Pred::HostEffect { .. } | Pred::ConstHolds { .. }
            | Pred::ForFields { .. } | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => {
                return Err(NotCertifiable::Goal { goal });
            }
        };
        for i in 0..terms.len {
            if tys.flags(tys.list_get(terms, i)).has(Flags::HAS_INFER) {
                return Err(NotCertifiable::Inference { goal: p });
            }
        }
        Ok(p)
    }

    /// Opens the row of `goal`: its rule from the solver's choice, its arguments by matching,
    /// its nested goals by the checker's rule.
    fn open<'s, T: Tys, F: Facts>(
        &mut self,
        solver: &mut Solver<'s, Derivations<'s>>,
        tys: &mut T,
        ask: &Ask<'_, F>,
        mode: TypingMode,
        env: EnvId,
        goal: Pred,
        row: usize,
    ) -> Result<(), NotCertifiable> {
        let step = StepId(len32(row).map_err(NotCertifiable::RowOverflow)?);
        let rule = self.rule_of(solver, tys, ask, mode, env, goal)?;
        let args_lo = self.args.len();
        match rule {
            RowRule::Impl(d) => {
                let Pred::Trait { args, .. } = goal else { return Err(NotCertifiable::Goal { goal }) };
                self.match_header(tys, ask, goal, step, d, args)?;
            }
            RowRule::Normalize(d) => {
                let Pred::Projection { alias, .. } = goal else { return Err(NotCertifiable::Goal { goal }) };
                let TyKind::Alias(_, _, _, aargs) = tys.kind(tys.shallow_resolve(alias)) else {
                    return Err(NotCertifiable::Refused(CheckError::NotProjection { step }));
                };
                self.match_header(tys, ask, goal, step, d, aargs)?;
            }
            RowRule::Env(_) | RowRule::Builtin(_) | RowRule::Auto | RowRule::Object(_) | RowRule::AliasBound(_) => {}
        }
        let args_hi = self.args.len();
        let args = self.args.as_slice().get(args_lo..args_hi).ok_or(NotCertifiable::NoChoice { goal })?;
        self.checker.set_terms(args);
        let mut cost = Cost::default();
        self.checker.apply_rule(tys, ask, &mut self.reads, self.env.as_slice(), step, goal, rule, &mut cost).map_err(NotCertifiable::Refused)?;
        let kids_lo = self.kids.len();
        with alloc = self.alloc {
            self.kids.get_mut().extend_from_slice(self.checker.expected());
        }
        let o = Open { goal, rule, args_lo, args_hi, kids_lo, kids_hi: self.kids.len(), next: kids_lo, ids_lo: self.ids.len() };
        with alloc = self.alloc {
            self.frames.get_mut().push(o);
        }
        Ok(())
    }

    /// The impl's arguments: its header's trait arguments, over fresh variables, related by
    /// structure with `want` (the goal's arguments, or the alias's: its parent's come first),
    /// then resolved; pushed to `self.args`.
    fn match_header<T: Tys, F: Facts>(
        &mut self,
        tys: &mut T,
        ask: &Ask<'_, F>,
        goal: Pred,
        step: StepId,
        impl_: Def,
        want: List,
    ) -> Result<(), NotCertifiable> {
        let h = ask.impl_header(&mut self.reads, impl_).map_err(NotCertifiable::Stop)?;
        let vars = coherence::fresh_for(tys, &mut self.scratch, &h, self.alloc).map_err(se)?;
        let header = with alloc = self.alloc {
            import_list(tys, &mut self.scratch, h.portable, h.args, &vars, self.list.get_mut())
        }.map_err(se)?;
        let mismatch = NotCertifiable::Refused(CheckError::HeaderMismatch { step, impl_ });
        if header.len > want.len {
            return Err(mismatch);
        }
        // Tys::unify requires its concrete output type even though Structural never defers.
        let mut deferred = blaze_own::Vec::new_in(self.alloc);
        for i in 0..header.len {
            let (x, y) = (tys.list_get(header, i), tys.list_get(want, i));
            if !tys.unify(x, y, Relate::Structural, &mut deferred).map_err(se)? {
                return Err(mismatch);
            }
        }
        for &v in vars.iter() {
            let t = fold::resolve(tys, &mut self.scratch, v).map_err(se)?;
            if tys.flags(t).has(Flags::HAS_INFER) {
                return Err(NotCertifiable::Unconstrained { goal, impl_ });
            }
            with alloc = self.alloc {
                self.args.get_mut().push(t);
            }
        }
        Ok(())
    }

    /// The row rule of the solver's choice for `goal` (the module's table).
    fn rule_of<'s, T: Tys, F: Facts>(
        &mut self,
        solver: &mut Solver<'s, Derivations<'s>>,
        tys: &mut T,
        ask: &Ask<'_, F>,
        mode: TypingMode,
        env: EnvId,
        goal: Pred,
    ) -> Result<RowRule, NotCertifiable> {
        match goal {
            Pred::Trait { trait_, args, .. } => {
                let c = solver.choice(&*tys, mode, Goal { env, pred: goal, bound: 0 }).map_err(NotCertifiable::Stop)?;
                let c = c.ok_or(NotCertifiable::NoChoice { goal })?;
                let un = NotCertifiable::Unsupported { rule: c.rule, goal };
                Ok(match c.rule {
                    Rule::Trait(trait_goals::Rule::Impl) => {
                        let Source::Impl(d) = c.source else { return Err(un) };
                        RowRule::Impl(d)
                    }
                    Rule::Trait(trait_goals::Rule::Env(i)) => RowRule::Env(i),
                    Rule::Builtin(builtin::Rule::Sizedness { meta }) => {
                        RowRule::Builtin(if meta { Builtin::MetaSized } else { Builtin::Sized })
                    }
                    Rule::Builtin(builtin::Rule::CopyClone) => RowRule::Builtin(Builtin::CopyClone),
                    Rule::Structural(structural::Rule::Auto) => RowRule::Auto,
                    Rule::Builtin(builtin::Rule::Object) => {
                        // assemble_object records principal and elaborated supertrait
                        // candidates as Object. Only explicit auto bounds use Misc.
                        if c.source == Source::Builtin(BuiltinSource::Object) {
                            RowRule::Object(0)
                        } else {
                            if c.source != Source::Builtin(BuiltinSource::Misc) || args.len == 0 {
                                return Err(un);
                            }
                            let self_ty = tys.shallow_resolve(tys.list_get(args, 0));
                            let TyKind::Dynamic(preds, _) = tys.kind(self_ty) else { return Err(un) };
                            let bound = (0..preds.len).find(|&i| tys.kind(tys.list_get(preds, i)) == TyKind::ExAuto(trait_));
                            RowRule::Object(bound.ok_or(un)?)
                        }
                    }
                    Rule::Alias(alias::Rule::Bound { .. }) => {
                        let Source::AliasBound { self_bounds: true } = c.source else { return Err(un) };
                        RowRule::AliasBound(c.n)
                    }
                    Rule::Certain(Certainty::Yes) => {
                        let Source::Builtin(_) = c.source else { return Err(un) };
                        self.certain_rule(&*tys, ask, trait_, args)?.ok_or(un)?
                    }
                    Rule::Certain(Certainty::Ambiguous | Certainty::Overflow | Certainty::OverflowLimit)
                    | Rule::Structural(structural::Rule::WellFormed)
                    | Rule::Builtin(
                        builtin::Rule::FnTrait(_) | builtin::Rule::TraitAlias | builtin::Rule::UnsizeToDyn
                        | builtin::Rule::UnsizeUpcast | builtin::Rule::UnsizeArray | builtin::Rule::UnsizeStruct
                        | builtin::Rule::AsyncFnTrait(_) | builtin::Rule::FromUnion | builtin::Rule::AutoPubStructural,
                    )
                    | Rule::Alias(
                        alias::Rule::Project | alias::Rule::Env(_) | alias::Rule::Impl | alias::Rule::Object(_)
                        | alias::Rule::Rigid | alias::Rule::GatAmbiguous | alias::Rule::ErrorTerm | alias::Rule::FnOnceOutput
                        | alias::Rule::FutureOutput | alias::Rule::AsyncFn(_) | alias::Rule::Discriminant
                        | alias::Rule::Metadata | alias::Rule::Stash,
                    )
                    | Rule::Coherence(_) | Rule::Other(_) => return Err(un),
                })
            }
            Pred::Projection { alias, .. } => {
                // The solver proved the projection through `NormalizesTo { alias, ?term }`: the
                // same canonical input, whatever the variable.
                let v = tys.fresh(VarKind::Ty).map_err(se)?;
                let q = Goal { env, pred: Pred::NormalizesTo { alias, term: v }, bound: 0 };
                let c = solver.choice(&*tys, mode, q).map_err(NotCertifiable::Stop)?;
                let c = c.ok_or(NotCertifiable::NoChoice { goal })?;
                if let (Source::Builtin(BuiltinSource::Object), Rule::Alias(alias::Rule::Object(i))) = (c.source, c.rule) {
                    return Ok(RowRule::Object(i));
                }
                let (Source::Impl(d), Rule::Alias(alias::Rule::Impl)) = (c.source, c.rule) else {
                    return Err(NotCertifiable::Unsupported { rule: c.rule, goal });
                };
                Ok(RowRule::Normalize(d))
            }
            Pred::NormalizesTo { .. } | Pred::TypeOutlives { .. } | Pred::RegionOutlives { .. }
            | Pred::WellFormed(_) | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
            | Pred::DynCompatible(_) | Pred::HostEffect { .. } | Pred::ConstHolds { .. }
            | Pred::ForFields { .. } | Pred::ConstArgHasType { .. } | Pred::Eq { .. } => Err(NotCertifiable::Goal { goal }),
        }
    }

    /// A builtin candidate that holds with no step (`certain`): which certificate rule, by the
    /// self type and the trait's lang item.
    fn certain_rule<T: Tys, F: Facts>(&mut self, tys: &T, ask: &Ask<'_, F>, trait_: Def, args: List) -> Result<Option<RowRule>, NotCertifiable> {
        if args.len == 0 {
            return Ok(None);
        }
        let k = tys.kind(tys.shallow_resolve(tys.list_get(args, 0)));
        if matches!(k, TyKind::Error) {
            return Ok(Some(RowRule::Builtin(Builtin::Error)));
        }
        let td = ask.trait_def(&mut self.reads, trait_).map_err(NotCertifiable::Stop)?;
        if args.len == 1 && crate::check::unconditional_unpin(k, td.lang) {
            return Ok(Some(RowRule::Auto));
        }
        let builtin = match td.lang {
            Some(Lang::PointeeSized) => Builtin::PointeeSized,
            Some(Lang::Tuple) => Builtin::Tuple,
            Some(Lang::FnPtrTrait) => Builtin::FnPtr,
            Some(Lang::Pointee | Lang::DiscriminantKind | Lang::Destruct) => Builtin::AnyType,
            None | Some(
                Lang::Sized | Lang::MetaSized | Lang::Copy | Lang::Clone | Lang::Send | Lang::Sync | Lang::Unpin
                | Lang::Fn | Lang::FnMut | Lang::FnOnce | Lang::FnOnceOutput | Lang::Metadata | Lang::DynMetadata
                | Lang::Discriminant | Lang::Drop | Lang::Unsize | Lang::CoerceUnsized | Lang::DispatchFromDyn
                | Lang::PhantomData | Lang::OwnedBox | Lang::ManuallyDrop | Lang::Future | Lang::FutureOutput
                | Lang::AsyncFn | Lang::AsyncFnMut | Lang::AsyncFnOnce | Lang::AsyncFnOnceOutput
                | Lang::CallOnceFuture | Lang::CallRefFuture | Lang::From | Lang::Enum | Lang::UnitEnum
                | Lang::TryAsDyn | Lang::PartialEq | Lang::Eq | Lang::Hash | Lang::Debug,
            ) => return Ok(None),
        };
        Ok(Some(RowRule::Builtin(builtin)))
    }
}
