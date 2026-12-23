//! Fulfillment: a set of obligations driven to a fixpoint, the role of the
//! reference's `FulfillmentCtxt` (rustc_trait_selection solve/fulfill.rs, not vendored) over
//! [`Solver::evaluate`]. An obligation left ambiguous is *stalled* on the inference variables
//! its goal mentions (the reference's `GoalStalledOn`); it is evaluated again only once one of
//! them is bound.
//!
//! Two strategies, one seam (rule 78), tested equal: [`Wake`] keeps a wake list per variable
//! and reads the arena's binding log from a cursor, so a pass costs what changed; [`Rescan`]
//! evaluates every pending obligation on every pass, the reference's loop.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, Vec, replace_linear};

use crate::assembly::Goal;
use crate::error::{SolveError, Stop};
use crate::eval::{Answer, Solver};
use crate::facts::{Facts, Read};
use crate::term::{Certainty, Pred, Ty, TyKind, TypingMode};
use crate::tys::Tys;

/// An obligation's state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Pending,
    Holds,
    Fails,
    /// Ambiguous with overflow: not retried on bindings (`Certainty::Overflow*`).
    Overflow,
}

/// How a pass picks the obligations it evaluates.
pub trait Strategy {
    const WAKE: bool;
}

/// Wake lists.
pub struct Wake;
/// Every pending obligation, every pass.
pub struct Rescan;

impl Strategy for Wake {
    const WAKE: bool = true;
}

impl Strategy for Rescan {
    const WAKE: bool = false;
}

const NONE: u32 = u32::MAX;

/// The most passes `select` makes (rule 18): each pass that does not end the loop binds a
/// variable, so a world never comes near it.
pub const MAX_PASSES: u32 = 1 << 20;

/// Obligations in columns.
pub struct Fulfill<'a, S: Strategy> {
    alloc: Alloc<'a>,
    goal: CapVec<Goal>,
    pub state: Vec<State, Alloc<'a>>,
    /// Bumped each time the obligation is evaluated: a wake entry of an older generation is
    /// stale.
    stamp: CapVec<u32>,
    ready: CapVec<u32>,
    /// First unacknowledged entry. A stopped evaluation must retry the same
    /// obligation before consuming the rest of the queue.
    next_ready: usize,
    queued: CapVec<bool>,
    /// Variable index to the first wake entry; entries store `(ob, stamp, next)` in one buffer.
    wait_head: Map<u32, u32, FixedState, Alloc<'a>>,
    wait_entries: CapVec<(u32, u32, u32)>,
    cursor: u32,
    work: CapVec<(Ty, u32)>,
    vars: CapVec<u32>,
    seen_terms: crate::fold::VisitPairs<'a>,
    /// Goal evaluations made (for the cost example).
    pub evaluations: u64,
    /// Obligation indices that transitioned out of `State::Pending` since the caller last cleared
    /// this list, allowing persistent callers (`InferCtx`) to sync state changes in O(resolved)
    /// instead of scanning `0..state.len()`.
    pub resolved: Vec<u32, Alloc<'a>>,
    _s: core::marker::PhantomData<S>,
}

impl<S: Strategy> Drop for Fulfill<'_, S> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.goal, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.stamp, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.ready, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.queued, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.wait_entries, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.work, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.vars, CapVec::new()).drop_with(self.alloc);
    }
}

impl<'a, S: Strategy> Fulfill<'a, S> {
    pub fn new_in(alloc: Alloc<'a>) -> Fulfill<'a, S> {
        Fulfill {
            alloc,
            goal: CapVec::new(),
            state: Vec::new_in(alloc),
            stamp: CapVec::new(),
            ready: CapVec::new(),
            next_ready: 0,
            queued: CapVec::new(),
            wait_head: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            wait_entries: CapVec::new(),
            cursor: 0,
            work: CapVec::new(),
            vars: CapVec::new(),
            seen_terms: crate::fold::VisitPairs::new_in(alloc),
            evaluations: 0,
            resolved: Vec::new_in(alloc),
            _s: core::marker::PhantomData,
        }
    }

    pub fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Resets the queue and wake tables while retaining buffer capacities for reuse across
    /// `select` calls inside one body's bump frame.
    pub fn clear(&mut self) {
        self.goal.clear();
        self.state.clear();
        self.stamp.clear();
        self.ready.clear();
        self.next_ready = 0;
        self.queued.clear();
        self.wait_head.clear();
        self.wait_entries.clear();
        self.cursor = 0;
        self.work.clear();
        self.vars.clear();
        self.seen_terms.clear();
        self.resolved.clear();
    }

    /// The goal and state columns must still match the registered IDs.
    fn validate_columns(&self) -> Result<(), SolveError> {
        if self.goal.len() != self.stamp.len() || self.state.len() != self.stamp.len() || self.queued.len() != self.stamp.len() {
            return Err(SolveError::Malformed(crate::error::bad_pred()));
        }
        Ok(())
    }

    /// Adds an obligation; it is evaluated on the next `select`.
    pub fn register(&mut self, g: Goal) -> Result<u32, SolveError> {
        self.validate_columns()?;
        let id = crate::error::row(self.stamp.len())?;
        self.state.try_reserve(1).map_err(SolveError::Allocation)?;
        with alloc = self.alloc {
            self.stamp.try_reserve(1).map_err(SolveError::Allocation)?;
            self.queued.try_reserve(1).map_err(SolveError::Allocation)?;
            self.ready.try_reserve(1).map_err(SolveError::Allocation)?;
            self.goal.try_push(g).map_err(|e| SolveError::Allocation(e.why))?;
            self.state.push(State::Pending);
            self.stamp.push(0);
            self.queued.push(true);
            self.ready.push(id);
        }
        Ok(id)
    }

    pub fn pending(&self) -> usize {
        self.state.iter().filter(|&&s| s == State::Pending).count()
    }

    /// The unresolved variables of `g`, into `self.vars`.
    fn stalled_on<T: Tys>(&mut self, tys: &T, g: Goal) -> Result<(), SolveError> {
        self.vars.clear();
        self.seen_terms.clear();
        let (work, seen, vars) = (&mut self.work, &mut self.seen_terms, &mut self.vars);
        let mut each = |t: Ty| with alloc = self.alloc {
            crate::fold::visit_with_fuel(tys, work, t, &mut crate::fold::WalkFuel(crate::fold::MAX_WALK), |term, kind, _| {
                if tys.flags(term).no_infer() || !seen.insert((term, term))? {
                    return Ok(false);
                }
                if let TyKind::Infer(v) = kind {
                    vars.try_push(v.index).map_err(|e| SolveError::Allocation(e.why))?;
                    return Ok(false);
                }
                Ok(true)
            })
        };
        match g.pred {
            Pred::Trait { args, .. } | Pred::HostEffect { args, .. } | Pred::ConstHolds { args, .. } => {
                for i in 0..args.len {
                    each(tys.list_get(args, i))?;
                }
            }
            Pred::ForFields { container, args_after_self, .. } => {
                each(container)?;
                for i in 0..args_after_self.len {
                    each(tys.list_get(args_after_self, i))?;
                }
            }
            Pred::Projection { alias: a, term: b }
            | Pred::NormalizesTo { alias: a, term: b }
            | Pred::TypeOutlives { ty: a, region: b }
            | Pred::RegionOutlives { a, b }
            | Pred::Subtype { a, b }
            | Pred::Coerce { a, b }
            | Pred::ConstArgHasType { ct: a, ty: b }
            | Pred::Eq { a, b } => {
                each(a)?;
                each(b)?;
            }
            Pred::WellFormed(t) | Pred::ConstEvaluatable(t) => {
                each(t)?;
            }
            Pred::DynCompatible(_) => {}
        }
        Ok(())
    }

    fn wait(&mut self, ob: u32) -> Result<(), SolveError> {
        let stamp = *self.stamp.get(crate::index(ob)).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        crate::error::row(self.wait_entries.len().saturating_add(self.vars.len()))?;
        self.wait_head.try_reserve(self.vars.len()).map_err(SolveError::Allocation)?;
        with alloc = self.alloc {
            self.wait_entries.try_reserve(self.vars.len()).map_err(SolveError::Allocation)?;
        }
        for &v in self.vars.iter() {
            let e = crate::error::row(self.wait_entries.len())?;
            let prev = self.wait_head.insert(v, e).unwrap_or(NONE);
            with alloc = self.alloc { self.wait_entries.push((ob, stamp, prev)); }
        }
        Ok(())
    }

    /// Queues the obligations waiting on variables bound since the cursor.
    fn wake<T: Tys>(&mut self, tys: &T) -> Result<(), SolveError> {
        let bad = || SolveError::Malformed(crate::error::bad_pred());
        let n = tys.bindings_len();
        if n < self.cursor {
            // The log was rolled back under the cursor: every pending obligation may have
            // changed.
            for (i, (&state, queued)) in self.state.iter().zip(self.queued.iter_mut()).enumerate() {
                if state == State::Pending && !*queued {
                    with alloc = self.alloc { self.ready.try_push(crate::error::row(i)?).map_err(|e| SolveError::Allocation(e.why))?; }
                    *queued = true;
                }
            }
            self.cursor = n;
            return Ok(());
        }
        for i in self.cursor..n {
            let v = tys.binding(i);
            // A refused enqueue must leave the chain reachable for retry.
            let Some(mut e) = self.wait_head.get(&v).copied() else { continue };
            while e != NONE {
                let &(ob, stamp, next) = self.wait_entries.get(crate::index(e)).ok_or_else(bad)?;
                let index = crate::index(ob);
                let queued = self.queued.get_mut(index).ok_or_else(bad)?;
                if *self.stamp.get(index).ok_or_else(bad)? == stamp
                    && *self.state.get(index).ok_or_else(bad)? == State::Pending
                    && !*queued
                {
                    with alloc = self.alloc {
                        self.ready.try_push(ob).map_err(|e| SolveError::Allocation(e.why))?;
                    }
                    *queued = true;
                }
                e = next;
            }
            self.wait_head.remove(&v).ok_or_else(bad)?;
        }
        self.cursor = n;
        Ok(())
    }

    /// Evaluates obligations until no pass binds a variable (`select_where_possible`).
    pub fn select<T: Tys, F: Facts>(
        &mut self,
        solver: &mut Solver<'a>,
        tys: &mut T,
        facts: &F,
        mode: TypingMode,
        reads: &mut Vec<Read, Alloc<'a>>,
    ) -> Result<(), Stop> {
        self.select_from_opt(solver, tys, &mut crate::facts::Stopping(facts), mode, Some(reads))
    }

    /// Like [`Fulfill::select`] over a source that fills missing facts, without exporting solver reads into a caller `Vec<Read>`
    /// (used by typeck where `src` records reads directly and the exported read log is discarded).
    pub fn select_from_quiet<T: Tys, Src: crate::facts::Source<T>>(
        &mut self,
        solver: &mut Solver<'a>,
        tys: &mut T,
        src: &mut Src,
        mode: TypingMode,
    ) -> Result<(), Stop> {
        self.select_from_opt(solver, tys, src, mode, None)
    }

    fn select_from_opt<T: Tys, Src: crate::facts::Source<T>>(
        &mut self,
        solver: &mut Solver<'a>,
        tys: &mut T,
        src: &mut Src,
        mode: TypingMode,
        mut reads: Option<&mut Vec<Read, Alloc<'a>>>,
    ) -> Result<(), Stop> {
        self.validate_columns()?;
        for _ in 0..MAX_PASSES {
            if S::WAKE {
                self.wake(&*tys)?;
            } else {
                self.ready.clear();
                self.next_ready = 0;
                for (i, &state) in self.state.iter().enumerate() {
                    if state == State::Pending {
                        with alloc = self.alloc { self.ready.try_push(crate::error::row(i)?).map_err(|e| SolveError::Allocation(e.why))?; }
                    }
                }
            }
            if self.ready.is_empty() {
                return Ok(());
            }
            let before = tys.bindings_len();
            while let Some(&ob) = self.ready.get(self.next_ready) {
                let bad = || SolveError::Malformed(crate::error::bad_pred());
                let index = crate::index(ob);
                let g = *self.goal.get(index).ok_or_else(bad)?;
                self.evaluations = self.evaluations.saturating_add(1);
                let stamp = self.stamp.get_mut(index).ok_or_else(bad)?;
                *stamp = stamp
                    .checked_add(1)
                    .ok_or(SolveError::Limit(crate::error::Limit::Rounds))?;
                self.resolved.try_reserve(1).map_err(SolveError::Allocation)?;
                let a = match reads.as_deref_mut() {
                    Some(r) => solver.evaluate_from(tys, src, mode, g, r)?,
                    None => solver.evaluate_from_quiet(tys, src, mode, g)?,
                };
                let next_state = match a {
                    Answer::Yes => State::Holds,
                    Answer::No => State::Fails,
                    Answer::Maybe(Certainty::Overflow | Certainty::OverflowLimit) => State::Overflow,
                    Answer::Maybe(Certainty::Ambiguous | Certainty::Yes) => {
                        if S::WAKE {
                            self.stalled_on(&*tys, g)?;
                            self.wait(ob)?;
                        }
                        State::Pending
                    }
                };
                *self.state.get_mut(index).ok_or_else(bad)? = next_state;
                *self.queued.get_mut(index).ok_or_else(bad)? = false;
                self.next_ready += 1;
                if next_state != State::Pending {
                    self.resolved.push(ob);
                }
            }
            self.ready.clear();
            self.next_ready = 0;
            if !S::WAKE && tys.bindings_len() == before {
                return Ok(());
            }
        }
        Err(Stop::Error(SolveError::Limit(crate::error::Limit::Rounds)))
    }
}

#[cfg(test)]
mod tests {
    use super::{Fulfill, Goal, Pred, SolveError, Solver, State, Stop, TyKind, TypingMode, Tys, Vec, Wake};
    use crate::testing::{stagger::staggered, tys::TestTys, world::World};

    #[test]
    fn wake_retries_stopped_obligation_and_keeps_tail() -> Result<(), Stop> {
        let alloc = blaze_own::testing::heap().alloc();
        let Ok(mut s) = staggered(1, 1, |_| 0) else { panic!("invalid staggered fixture") };
        let Ok(missing) = World::build(&[]) else { panic!("invalid empty world") };
        let mut solver = Solver::new_in(alloc);
        let mut reads = Vec::new_in(alloc);
        let env = solver.env(&mut s.tys, &s.world, &[], &mut reads)?;
        let mut f = Fulfill::<Wake>::new_in(alloc);
        for pred in s.goals {
            f.register(Goal { env, pred, bound: 0 })?;
        }
        assert!(matches!(
            f.select(&mut solver, &mut s.tys, &missing, TypingMode::Analysis, &mut reads),
            Err(Stop::Need(_))
        ));
        f.select(&mut solver, &mut s.tys, &s.world, TypingMode::Analysis, &mut reads)?;
        assert_eq!(&f.state[..], &[State::Holds, State::Holds]);
        assert_eq!(f.resolved.len(), 2);
        Ok(())
    }

    #[test]
    fn wake_walk_visits_shared_subterms_once() -> Result<(), SolveError> {
        let mut tys = TestTys::new();
        let mut t = tys.fresh(crate::term::VarKind::Ty)?;
        for _ in 0..32 {
            let pair = tys.mk_list(&[t, t])?;
            t = tys.mk(TyKind::Tuple(pair))?;
        }
        let mut f = Fulfill::<Wake>::new_in(blaze_own::testing::heap().alloc());
        let g = Goal { env: crate::EnvId(0), pred: Pred::Eq { a: t, b: t }, bound: 0 };
        f.stalled_on(&tys, g)?;
        assert_eq!(f.seen_terms.len(), 33);
        assert_eq!(f.vars.len(), 1);
        Ok(())
    }
}
