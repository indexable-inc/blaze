//! Why a goal has no solution: a typed chain from the goal asked to the first goal under it
//! that answers No by itself (`Solver::why_no`).
//!
//! It is on demand, never a mode: the caller asks it only for a goal it reports as unmet, and
//! the solver evaluates that one goal again, framing every goal under it (no fast path, no
//! global cache, no shared answer, no ADT summary, so each step is a frame whose candidates
//! are seen), and keeps per framed input the FIRST of its candidates whose nested goal had no
//! solution, with the goal that failed and how the candidate reached it ([`Reach`]). The walk
//! then goes from the root's input along those rows to the first input with none: the leaf,
//! classified by what its candidates met ([`Leaf`]).
//!
//! The Reference is the spec of each step: "Auto traits": a struct, enum, union or tuple is
//! `Send` if all its fields are, `&T` is `Send` if `T: Sync`, a closure is `Send` if all the
//! variables it captures are; "Implementations": an impl holds where its where-clauses hold.
//! A step is the goal and how it was reached; nothing here is a string (rule 76): the
//! printing is the caller's (front2 check.rs `diag_about`).
//!
//! Every table is bounded (rule 18): past [`MAX_WHY_ROWS`] rows nothing more is kept and a walk
//! that needs a row not kept ends at [`Leaf::NotKept`], named, never a guess.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, Vec};

use crate::guarded::{Guarded, guard};

use crate::assembly::{BuiltinSource, Source};
use crate::term::{Def, GoalSource, TyKind};
use crate::witness::{Choice, Refusal};

/// The most framed inputs one `why_no` keeps a row for.
pub const MAX_WHY_ROWS: usize = 1 << 12;
/// The most steps one chain walks (deeper than any real nesting of where-clauses and fields).
pub const MAX_WHY_DEPTH: usize = 256;

const PATH_WORDS: usize = (MAX_WHY_ROWS + 63) / 64;

/// Rows stay fixed during a diagnostic walk. Track visited row indices so each
/// edge takes constant time, including on a cycle back to the root.
pub(crate) struct Path([u64; PATH_WORDS]);

impl Path {
    pub(crate) fn new() -> Self {
        Self([0; PATH_WORDS])
    }

    pub(crate) fn revisit(&mut self, row: usize) -> bool {
        let Some(word) = self.0.get_mut(row / 64) else { return true };
        let mask = 1u64 << (row % 64);
        let seen = *word & mask != 0;
        *word |= mask;
        seen
    }
}

/// How a candidate's rule added one nested goal: what the goal is of the goal above it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reach {
    /// Where-clause `n` of the impl the candidate is (`trait_goals::step_impl`), in the impl's
    /// order of where-clauses.
    Clause(u32),
    /// Field `n` of the ADT that is the goal's self type (an auto trait's constituent).
    Field(u32),
    /// Type argument `n` of the ADT that is the goal's self type: an auto trait's summary asks
    /// it in place of the fields that hold it (auto_summary.rs).
    AdtArg(u32),
    /// The pointee of a reference or raw pointer, the element of an array, slice or pattern
    /// type, `[u8]` of `str`.
    Pointee,
    /// Element `n` of a tuple.
    Element(u32),
    /// The tuple of a closure's captures (its upvars).
    Captures,
    /// The interior of an async block's future: the tuple of its captures and what it holds
    /// across an `.await`.
    Interior,
    /// `PhantomData<T>`'s `T`.
    Phantom,
    /// An opaque type's hidden type.
    Hidden,
    /// Added by a rule that names no position (the `n`th goal it added), or by a nested
    /// goal's response (`n` = `u32::MAX`).
    Nth(u32),
}

/// What a step's goal is of the goal above it, said for the reader: the candidate's source and
/// the rule's [`Reach`] read together with the self type of the goal above.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reached {
    /// The goal asked.
    Root,
    /// Where-clause `clause` of impl `impl_`.
    ImplClause { impl_: Def, clause: u32 },
    /// Field `field` of the ADT `adt`.
    Field { adt: Def, field: u32 },
    /// Type argument `arg` of the ADT `adt` (its fields hold it).
    AdtArg { adt: Def, arg: u32 },
    /// The target of a reference.
    RefTarget,
    /// The pointee of a raw pointer.
    PtrTarget,
    /// The element of an array, slice or pattern type, or `[u8]` of `str`.
    Element,
    /// Element `index` of a tuple.
    TupleElement { index: u32 },
    /// Capture `capture` of the closure `closure` (in the closure's capture order).
    Capture { closure: Def, capture: u32 },
    /// Slot `slot` of the interior of the async block's future `coroutine` (its captures,
    /// then what it holds across an `.await`, in the witness's order).
    CoroutineSlot { coroutine: Def, slot: u32 },
    /// The captures of `closure` as one tuple (the next step names the capture).
    Captures { closure: Def },
    /// The interior of `coroutine` as one tuple (the next step names the slot).
    Interior { coroutine: Def },
    /// `T` of `PhantomData<T>`.
    Phantom,
    /// The hidden type of the opaque type `opaque`.
    Hidden { opaque: Def },
    /// The `nth` goal a candidate from `source` added for its own reason (`goal_source`): a
    /// where-clause of the environment or an alias's bound, a builtin's requirement; `nth` is
    /// `u32::MAX` for one handed back by a nested goal's response.
    Other { source: Option<Source>, goal_source: GoalSource, nth: u32 },
}

impl Reached {
    /// How a goal added by `cand` (`None`: by the frame before its candidates) with `reach`
    /// stands to the goal above it, whose self type is of kind `above` (one level, resolved).
    pub fn of(cand: Option<Choice>, goal_source: GoalSource, reach: Reach, above: Option<TyKind>) -> Reached {
        match (cand.map(|c| c.source), reach, above) {
            (Some(Source::Impl(impl_)), Reach::Clause(clause), _) => Reached::ImplClause { impl_, clause },
            (_, Reach::Field(field), Some(TyKind::Adt(adt, _))) => Reached::Field { adt, field },
            (_, Reach::AdtArg(arg), Some(TyKind::Adt(adt, _))) => Reached::AdtArg { adt, arg },
            (_, Reach::Pointee, Some(TyKind::Ref(..) | TyKind::OutRef(..))) => Reached::RefTarget,
            (_, Reach::Pointee, Some(TyKind::RawPtr(..))) => Reached::PtrTarget,
            (_, Reach::Pointee, _) => Reached::Element,
            (_, Reach::Element(index), _) => Reached::TupleElement { index },
            (_, Reach::Captures, Some(TyKind::Closure(closure, _))) => Reached::Captures { closure },
            (_, Reach::Interior, Some(TyKind::Coroutine(coroutine, _))) => Reached::Interior { coroutine },
            (_, Reach::Phantom, _) => Reached::Phantom,
            (_, Reach::Hidden, Some(TyKind::Alias(_, _, opaque, _))) => Reached::Hidden { opaque },
            (source, Reach::Nth(nth), _) => Reached::Other { source, goal_source, nth },
            // A reach whose goal above is not of the kind the rule reads it from (never by
            // construction): said as the rule's own order, not guessed.
            (source, Reach::Clause(_) | Reach::Field(_) | Reach::AdtArg(_) | Reach::Captures | Reach::Interior | Reach::Hidden, _) => {
                Reached::Other { source, goal_source, nth: u32::MAX }
            }
        }
    }
}

/// Why the leaf goal answers No by itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leaf {
    /// No candidate at all: no impl names the type, no where-clause or bound says it, no
    /// builtin rule applies.
    NoImpl,
    /// A negative impl names the type (`impl !Send for *const T`): the candidates that were
    /// refused include this impl, refused by its polarity.
    NegativeImpl { impl_: Def },
    /// Every candidate was refused by its rule: `first` the first, `why` how, `count` how many.
    /// An impl refused by its header is an impl for other types; a builtin refused is the
    /// type's own No (a raw pointer is not `Copy`-like here, a coroutine never `Unpin`).
    Refused { first: Choice, why: Refusal, count: u32 },
    /// A builtin rule (no impl) refused the goal and no other candidate came.
    BuiltinNo { source: BuiltinSource },
    /// The walk met a goal already on its path: a cycle the search answered No.
    Cycle,
    /// The goal holds (or is ambiguous) under `why_no`'s evaluation: no chain.
    NotNo,
    /// A row the walk needs was not kept ([`MAX_WHY_ROWS`]), or the chain is deeper than
    /// [`MAX_WHY_DEPTH`]: the chain stops here, said.
    NotKept,
}

/// One step: the goal (its canonical input in this solver: `Solver::why_goal` gives it back
/// as terms) and how it was reached from the step before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WhyStep {
    pub input: u32,
    pub reached: Reached,
}

/// The chain from the goal asked (`steps[0]`, reached [`Reached::Root`]) to the leaf (the last
/// step), and why the leaf has no solution.
pub struct WhyNo<'a> {
    pub steps: Vec<WhyStep, Alloc<'a>>,
    pub leaf: Leaf,
}

/// The first failed nested goal of one framed input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Failed {
    pub child: u32,
    pub reached: Reached,
}

/// What `why_no`'s evaluation kept of one framed input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Row {
    pub input: u32,
    pub failed: Option<Failed>,
    pub refused: u32,
    pub first_refused: Option<(Choice, Refusal)>,
    pub negative: Option<Def>,
}

/// The rows of one `why_no` evaluation.
pub(crate) struct NoLog<'a> {
    rows: Guarded<'a, CapVec<Row>>,
    index: Map<u32, u32, FixedState, Alloc<'a>>,
}

impl<'a> NoLog<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> NoLog<'a> {
        NoLog {
            rows: guard(CapVec::new(), alloc),
            index: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        }
    }

    /// Empty, for the next `why_no`.
    pub fn clear(&mut self) {
        self.rows.0.clear();
        self.index.clear();
    }

    /// Whether `input` already has a recorded row in this `why_no` evaluation.
    pub fn has_row(&self, input: u32) -> bool {
        self.index.get(&input).is_some()
    }

    /// Whether `rows` has reached [`MAX_WHY_ROWS`] and can record no further inputs.
    pub fn is_full(&self) -> bool {
        self.rows.0.len() >= MAX_WHY_ROWS
    }

    /// Drops `input`'s row when its frame succeeded (`ans.is_some()`), so passing subgoals never
    /// occupy [`MAX_WHY_ROWS`] slots needed by the failing chain.
    pub fn discard(&mut self, input: u32) {
        let Some(idx) = self.index.remove(&input) else { return };
        let Ok(i) = usize::try_from(idx) else { return };
        if i >= self.rows.0.len() {
            return;
        }
        self.rows.0.remove_swap(i);
        if let Some(moved) = self.rows.0.get(i) {
            self.index.insert(moved.input, idx);
        }
    }

    fn row_mut(&mut self, input: u32) -> Option<&mut Row> {
        if let Some(&idx) = self.index.get(&input) {
            let Ok(i) = usize::try_from(idx) else { return None };
            return self.rows.0.get_mut(i);
        }
        if self.rows.0.len() >= MAX_WHY_ROWS {
            return None;
        }
        let Ok(idx) = u32::try_from(self.rows.0.len()) else { return None };
        with alloc = self.rows.1 { self.rows.0.push(Row { input, failed: None, refused: 0, first_refused: None, negative: None }) };
        self.index.insert(input, idx);
        self.rows.0.last_mut()
    }

    /// A frame for `input` began: its row exists even if no candidate comes (a leaf of
    /// [`Leaf::NoImpl`]).
    pub fn framed(&mut self, input: u32) {
        // The row budget is best effort. A missing row ends the path at Leaf::NotKept.
        let _ = self.row_mut(input);
    }

    /// Candidate `c` of `input` was refused by its rule (`negative`: an impl refused by its
    /// polarity, a negative impl naming the type).
    pub fn refused(&mut self, input: u32, c: Choice, why: Refusal, negative: bool) {
        let Some(row) = self.row_mut(input) else { return };
        row.refused += 1;
        if row.first_refused.is_none() {
            row.first_refused = Some((c, why));
        }
        if negative && row.negative.is_none() {
            if let Source::Impl(d) = c.source {
                row.negative = Some(d);
            }
        }
    }

    /// A nested goal (input `child`) of `input`'s candidate `cand` had no solution; the first
    /// such is kept (a cycle head's rerun meets the same first).
    pub fn failed(&mut self, input: u32, f: Failed) {
        let Some(row) = self.row_mut(input) else { return };
        if row.failed.is_none() {
            row.failed = Some(f);
        }
    }

    /// The chain from `root` (see the module doc). `holds`: the root's answer was not No.
    pub fn walk(&self, root: u32, holds: bool, alloc: Alloc<'a>) -> WhyNo<'a> {
        let mut steps: Vec<WhyStep, Alloc<'a>> = Vec::new_in(alloc);
        steps.push(WhyStep { input: root, reached: Reached::Root });
        if holds {
            return WhyNo { steps, leaf: Leaf::NotNo };
        }
        let mut input = root;
        let mut path = Path::new();
        let leaf = loop {
            let Some(&idx) = self.index.get(&input) else { break Leaf::NotKept };
            let Ok(i) = usize::try_from(idx) else { break Leaf::NotKept };
            let Some(row) = self.rows.0.get(i) else { break Leaf::NotKept };
            if path.revisit(i) {
                let _ = steps.pop();
                break Leaf::Cycle;
            }
            if steps.len() >= MAX_WHY_DEPTH {
                break Leaf::NotKept;
            }
            match row.failed {
                Some(f) => {
                    steps.push(WhyStep { input: f.child, reached: f.reached });
                    input = f.child;
                }
                None => {
                    break match (row.negative, row.first_refused) {
                        (Some(impl_), _) => Leaf::NegativeImpl { impl_ },
                        (None, Some((first, why))) => match first.source {
                            Source::Builtin(source) if row.refused == 1 => Leaf::BuiltinNo { source },
                            Source::Builtin(_) | Source::ParamEnv { .. } | Source::AliasBound { .. }
                            | Source::Impl(_) | Source::CoherenceUnknowable => Leaf::Refused { first, why, count: row.refused },
                        },
                        (None, None) => Leaf::NoImpl,
                    };
                }
            }
        };
        let len = fold_tuples(&mut steps);
        steps.truncate(len);
        WhyNo { steps, leaf }
    }
}

/// A closure's captures and a future's interior are each one tuple goal under the goal of the
/// closure or future: the step to the tuple and the step to its element are one step, the
/// capture or slot ([`Reached::Capture`], [`Reached::CoroutineSlot`]).
pub(crate) fn fold_tuples(steps: &mut [WhyStep]) -> usize {
    let mut written = 0usize;
    for i in 0..steps.len() {
        let Some(mut step) = steps.get(i).copied() else { return written };
        if let Reached::TupleElement { index } = step.reached {
            if let Some(prev) = written.checked_sub(1).and_then(|j| steps.get(j)).map(|s| s.reached) {
                if let Reached::Captures { closure } = prev {
                    step.reached = Reached::Capture { closure, capture: index };
                    written -= 1;
                } else if let Reached::Interior { coroutine } = prev {
                    step.reached = Reached::CoroutineSlot { coroutine, slot: index };
                    written -= 1;
                }
            }
        }
        let Some(slot) = steps.get_mut(written) else { return written };
        *slot = step;
        written += 1;
    }
    written
}

#[cfg(test)]
#[test]
fn diagnostic_walk_keeps_only_the_first_visit_and_folds_adjacent_pairs() {
    use crate::why_maybe::{Cause, MaybeLog, Verdict};
    let alloc = blaze_own::testing::heap().alloc();
    let mut no = NoLog::new_in(alloc);
    let mut maybe = MaybeLog::new_in(alloc);
    let cand = Choice {
        source: Source::Builtin(BuiltinSource::Misc),
        rule: crate::assembly::Rule::Structural(crate::structural::Rule::Auto),
        def: Def(1),
        n: 0,
    };
    for (input, child, reached) in [
        (90, 91, Reached::Captures { closure: Def(2) }),
        (91, 92, Reached::TupleElement { index: 3 }),
        (92, 93, Reached::Interior { coroutine: Def(4) }),
        (93, 94, Reached::TupleElement { index: 5 }),
        (94, 91, Reached::Element),
    ] {
        no.failed(input, Failed { child, reached });
        maybe.verdict(input, Verdict::Cand { cand, cause: Cause::Nested { child, reached } });
    }
    let expected = [
        WhyStep { input: 90, reached: Reached::Root },
        WhyStep { input: 92, reached: Reached::Capture { closure: Def(2), capture: 3 } },
        WhyStep { input: 94, reached: Reached::CoroutineSlot { coroutine: Def(4), slot: 5 } },
    ];
    let failed = no.walk(90, false, alloc);
    let ambiguous = maybe.walk(90, true, alloc);
    assert_eq!(failed.leaf, Leaf::Cycle);
    assert_eq!(ambiguous.leaf, crate::why_maybe::Leaf::Cycle);
    assert_eq!(&failed.steps[..], &expected);
    assert_eq!(&ambiguous.steps[..], &expected);
}
