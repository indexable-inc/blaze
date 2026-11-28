//! The one answer of a query against the world (docs/v2/plan/design/query-answers.md, decision
//! D224): a looked-up fact is [`Answer<T, Q>`], one of three, and an error is outside it.
//!
//! - **have**: the record is made and holds the fact (`T`);
//! - **absent**: the record is made and says there is none (no such impl, no such clause);
//! - **need**: the record is not made yet. [`Needed<Q>`] carries `Q`, what must be made (a
//!   head, an impl bucket, a constant's value); the driver parks the task, makes it and enters
//!   the task again (end-state.md D161).
//!
//! A query that can also fail (a refused head, a record of another form, two answers where one
//! is meant) returns `Result<Answer<T, Q>, E>`: the error is terminal and reported, the need is
//! resumable and made, the absence is data. Three receivers, three channels; a fourth variant
//! would merge the error and the need into one residual that the receiver splits again, and an
//! `Err(_) =>` there would catch both (classes 1 and 2 of the 2026-11-27 cleanup at once).
//!
//! # How a caller reads one: `?` is the short form, and it is the correct one
//!
//! [`Answer`] implements [`Try`]: `answer?` gives `Option<T>` (have or absent: a TRUE absence,
//! since the need left through the `?`), and sends the need up as the residual
//! `Result<Infallible, Needed<Q>>`. So a query that may also fail reads
//!
//! ```ignore
//! let Some((lifetimes, views)) = selected.trait_clauses(trait_)?? else { return Ok(false) };
//! ```
//!
//! the first `?` the error, the second the need. The residual converts only into
//!
//! - an [`Answer`] or a [`Must`] of the same `Q` (a query that asks a query), or
//! - a `Result<_, F>` whose `F: From<Needed<Q>>`: a driver's or a walk's stop reason, which
//!   holds the need in a variant of its own (blaze-borrow's `Refused::Unmade`).
//!
//! Never into an `Option` (core's `Option: FromResidual<Option<Infallible>>` takes no other
//! residual) and never into a `bool`: a fn returning either cannot `?` an answer at all, so the
//! old shapes (`.ok()?` on a facts query, `matches!(ask(..), Ok(..))`) do not compile with an
//! answer in them. The variants are private: there is no `match` whose `_` arm swallows the
//! need, no `ok()`, no `unwrap_or`, no `is_need()`.
//!
//! # The legitimate conversions
//!
//! - [`Answer::require`]: absence is an error for this caller (`Missing<W>`, naming `W`); the
//!   need stays a need ([`Must`]): `ask(..).require(what)??` gives `T`.
//! - [`Answer::have_or_absent`]: the caller holds a proof that the records are made (a gate's
//!   settled set, a finished prerequisite: rule 74, one check and its proof type), so it has no
//!   need channel; a need it meets anyway is a typed [`GateGap`], never an absence.
//! - [`Answer::map_need`]: the need renamed into another world's words (a local need into the
//!   engine's cell), still a need.
//! - [`Needed::hand_up`]: the one place a need becomes plain data, for the driver (and a stop
//!   reason's `From`). Greppable; every caller is a place that makes or parks.
//! - [`Answer::outranked_by`]: an answer held when a later read of the same question fails is
//!   set aside for the error, which is passed up in its place (an error outranks a need).
//!
//! `Needed` is `#[blaze::linear]` (linear.md): once the linear check runs on the new layer, a
//! need that is dropped (`let _ = ..`, an arm that does not move it) is an error at its line.
//! Until then the private variants and the residual's conversions are what hold it.
//!
//! Sans-IO, no allocation, no dependency: below every crate that asks or answers.

#![no_std]
#![feature(try_trait_v2, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests;

use core::convert::Infallible;
use core::ops::{ControlFlow, FromResidual, Try};

/// What `?` sends up from an [`Answer`] or a [`Must`]: the need, and nothing else.
pub type Residual<Q> = Result<Infallible, Needed<Q>>;

/// The answer to one query: have, absent, or need (the module's comment). Built by
/// [`Answer::have`], [`Answer::absent`] and [`Answer::need`]; read by `?`, [`Answer::require`]
/// and [`Answer::have_or_absent`].
#[must_use = "an answer may be a need: pass it up with `?`, or `require` it"]
pub struct Answer<T, Q>(Form<T, Q>);

/// The three answers. Private: no caller matches on them, so none can drop the need in an arm.
enum Form<T, Q> {
    Have(T),
    Absent,
    Need(Needed<Q>),
}

/// The record that answers is not made: `Q` names what to make. Linear: it is handed up
/// ([`Needed::hand_up`], `?`), never dropped.
#[blaze::linear]
#[must_use = "a need is passed up to the driver, never dropped"]
pub struct Needed<Q> {
    need: Q,
}

impl<Q> Needed<Q> {
    /// What must be made, as data: the driver's (or a stop reason's `From`) one way to take a
    /// need apart. A caller that is neither makes or parks nothing and must not call this.
    #[blaze::consumes]
    #[inline]
    pub fn hand_up(self) -> Q {
        self.need
    }

    /// What must be made, read in place (a message, a key), the need kept.
    #[inline]
    pub const fn what(&self) -> &Q {
        &self.need
    }

    /// The need in another world's words: still a need.
    #[inline]
    pub fn map<R>(self, f: impl FnOnce(Q) -> R) -> Needed<R> {
        Needed { need: f(self.need) }
    }

    /// The first of two needs, when an answer needs both: the driver makes this one and enters
    /// again, where the later one is met again if it is still not made. Consumes the later one
    /// on purpose (the one place a need is set aside, and why).
    #[blaze::consumes]
    #[inline]
    pub fn before(self, later: Needed<Q>) -> Needed<Q> {
        let Needed { need: _ } = later;
        self
    }
}

impl<T, Q> Answer<T, Q> {
    /// The record is made and holds `value`.
    #[inline]
    pub const fn have(value: T) -> Answer<T, Q> {
        Answer(Form::Have(value))
    }

    /// The record is made and says there is none.
    #[inline]
    pub const fn absent() -> Answer<T, Q> {
        Answer(Form::Absent)
    }

    /// The record is not made: `need` names what to make.
    #[inline]
    pub const fn need(need: Q) -> Answer<T, Q> {
        Answer(Form::Need(Needed { need }))
    }

    /// The fact, changed; absence and the need kept.
    #[inline]
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Answer<U, Q> {
        match self.0 {
            Form::Have(t) => Answer(Form::Have(f(t))),
            Form::Absent => Answer(Form::Absent),
            Form::Need(n) => Answer(Form::Need(n)),
        }
    }

    /// A second query over the fact; absence and the need kept.
    #[inline]
    pub fn and_then<U>(self, f: impl FnOnce(T) -> Answer<U, Q>) -> Answer<U, Q> {
        match self.0 {
            Form::Have(t) => f(t),
            Form::Absent => Answer(Form::Absent),
            Form::Need(n) => Answer(Form::Need(n)),
        }
    }

    /// Two facts of one question (a clause list and its lifetime count): have when both are,
    /// the first need when either is not made ([`Needed::before`]), else absent.
    #[inline]
    pub fn zip<U>(self, other: Answer<U, Q>) -> Answer<(T, U), Q> {
        // Each arm names the other side's variants: a `_` beside a `Need` arm would read, to the
        // linearity check, as a `Needed` that may be dropped (it sees one place at a time, not
        // that the arm above took `(Need, Need)`).
        match (self.0, other.0) {
            (Form::Have(t), Form::Have(u)) => Answer(Form::Have((t, u))),
            (Form::Need(n), Form::Need(later)) => Answer(Form::Need(n.before(later))),
            (Form::Need(n), Form::Have(_) | Form::Absent) | (Form::Have(_) | Form::Absent, Form::Need(n)) => Answer(Form::Need(n)),
            (Form::Absent, Form::Have(_) | Form::Absent) | (Form::Have(_), Form::Absent) => Answer(Form::Absent),
        }
    }

    /// This answer set aside because the caller stops on `error`, which it gives back: an error
    /// is terminal and outranks a need met beside it (the driver would make the need for
    /// nothing and meet the error on entering again). With [`Needed::before`], the one place a
    /// need is set aside. For a caller that reads several fallible facts and meets an error
    /// after an answer (blaze-flow-lower one_call.rs `and_head`), where `?` dropped the answer
    /// it held, need and all.
    #[blaze::consumes]
    #[inline]
    pub fn outranked_by<E>(self, error: E) -> E {
        match self.0 {
            Form::Have(_) | Form::Absent => {}
            Form::Need(n) => {
                let Needed { need: _ } = n;
            }
        }
        error
    }

    /// The need in another world's words ([`Needed::map`]); have and absent kept.
    #[inline]
    pub fn map_need<R>(self, f: impl FnOnce(Q) -> R) -> Answer<T, R> {
        match self.0 {
            Form::Have(t) => Answer(Form::Have(t)),
            Form::Absent => Answer(Form::Absent),
            Form::Need(n) => Answer(Form::Need(n.map(f))),
        }
    }

    /// Absence is an error for this caller: `Err(Missing { what })`. Have and the need are a
    /// [`Must`], so `ask(..).require(what)??` gives the fact.
    #[inline]
    pub fn require<W>(self, what: W) -> Result<Must<T, Q>, Missing<W>> {
        match self.0 {
            Form::Have(t) => Ok(Must(MustForm::Have(t))),
            Form::Absent => Err(Missing { what }),
            Form::Need(n) => Ok(Must(MustForm::Need(n))),
        }
    }

    /// For a caller that holds `proof` that the records it asks of are made (rule 74: the
    /// driver's or a finished prerequisite's, which only they can build). Have and absent are
    /// the fact; a need is a [`GateGap`]: [`GateGap::Contradicted`] where the proof claims the
    /// record (the proof or the world is wrong), [`GateGap::Uncovered`] where the caller asked
    /// past what its proof settles. Never an absence.
    #[inline]
    pub fn have_or_absent<P: Covers<Q>>(self, proof: &P) -> Result<Option<T>, GateGap<Q>> {
        match self.0 {
            Form::Have(t) => Ok(Some(t)),
            Form::Absent => Ok(None),
            Form::Need(n) => {
                let need = n.hand_up();
                Err(if proof.covers(&need) { GateGap::Contradicted(need) } else { GateGap::Uncovered(need) })
            }
        }
    }
}

impl<T, Q, E> Answer<Result<T, E>, Q> {
    /// A fact whose reading can fail (a header without its trait reference): the error out,
    /// the answer in.
    #[inline]
    pub fn transpose(self) -> Result<Answer<T, Q>, E> {
        match self.0 {
            Form::Have(Ok(t)) => Ok(Answer(Form::Have(t))),
            Form::Have(Err(e)) => Err(e),
            Form::Absent => Ok(Answer(Form::Absent)),
            Form::Need(n) => Ok(Answer(Form::Need(n))),
        }
    }
}

impl<T, Q> Try for Answer<T, Q> {
    /// Have or absent: true facts once the need has left.
    type Output = Option<T>;
    type Residual = Residual<Q>;

    #[inline]
    fn from_output(output: Option<T>) -> Answer<T, Q> {
        match output {
            Some(t) => Answer(Form::Have(t)),
            None => Answer(Form::Absent),
        }
    }

    #[inline]
    fn branch(self) -> ControlFlow<Residual<Q>, Option<T>> {
        match self.0 {
            Form::Have(t) => ControlFlow::Continue(Some(t)),
            Form::Absent => ControlFlow::Continue(None),
            Form::Need(n) => ControlFlow::Break(Err(n)),
        }
    }
}

impl<T, Q> FromResidual<Residual<Q>> for Answer<T, Q> {
    #[inline]
    fn from_residual(residual: Residual<Q>) -> Answer<T, Q> {
        match residual {
            Ok(never) => match never {},
            Err(n) => Answer(Form::Need(n)),
        }
    }
}

/// An answer whose absence was refused ([`Answer::require`]): have or need. `?` gives the fact.
#[must_use = "a required answer may be a need: pass it up with `?`"]
pub struct Must<T, Q>(MustForm<T, Q>);

enum MustForm<T, Q> {
    Have(T),
    Need(Needed<Q>),
}

impl<T, Q> Try for Must<T, Q> {
    type Output = T;
    type Residual = Residual<Q>;

    #[inline]
    fn from_output(output: T) -> Must<T, Q> {
        Must(MustForm::Have(output))
    }

    #[inline]
    fn branch(self) -> ControlFlow<Residual<Q>, T> {
        match self.0 {
            MustForm::Have(t) => ControlFlow::Continue(t),
            MustForm::Need(n) => ControlFlow::Break(Err(n)),
        }
    }
}

impl<T, Q> FromResidual<Residual<Q>> for Must<T, Q> {
    #[inline]
    fn from_residual(residual: Residual<Q>) -> Must<T, Q> {
        match residual {
            Ok(never) => match never {},
            Err(n) => Must(MustForm::Need(n)),
        }
    }
}

/// A fact that was required and is absent ([`Answer::require`]): `what` names it, in the
/// caller's words.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Missing<W> {
    pub what: W,
}

/// A proof that some records are made, built only by what made them (the driver's gate, a
/// finished prerequisite): which needs it covers. The proof type's own crate keeps its
/// constructor private (rule 74); this trait only reads it.
pub trait Covers<Q> {
    fn covers(&self, need: &Q) -> bool;
}

/// A need met by a caller that proved it would meet none ([`Answer::have_or_absent`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum GateGap<Q> {
    /// The proof covers this record and the world says it is not made: the proof or the world
    /// is wrong (a bug, typed).
    Contradicted(Q),
    /// The record is outside what the proof settles: the caller asked past its gate (a gap of
    /// the gate, counted by its kind: blaze-ask `Census::after_entry`).
    Uncovered(Q),
}
