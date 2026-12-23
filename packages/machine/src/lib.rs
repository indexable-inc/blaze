//! Blaze's sans-IO machine and one-shot lexical algebraic effect ABI
//! (`packages/machine/sans-io-machines.md`).
//!
//! Both **explicit state-graph machines** (protocols, durability journals, transport lifecycles)
//! and **compiled one-shot `suspend` coroutines** lower to this single `#![no_std]`, zero-global-heap,
//! zero-`Pin` representation:
//!
//! - [`Request`]: one linear type per operation, fixing its typed [`Request::Answer`] so no
//!   "out of step" completion arm can be written.
//! - [`Ask`]: a linear request paired with a disjoint [`Waiting`] continuation state. Because each
//!   transition consumes resources (e.g. moving a linear `File` into `Close`, or moving an owned
//!   DMA buffer into `ReadInto`), there are no self-borrows and no `Pin`.
//! - [`Race`], [`Join`], [`Batch`], and [`Chain`]: first-class structured concurrency and linked-SQE
//!   combinators (`select`, `join`, bounded-N `io_uring` fan-out, and `IOSQE_IO_LINK` chaining)
//!   directly as requests.
//! - [`Call`]: structured sub-machine delegation without flattening the child's states or requests.
//! - [`TaskFrame`]: pairs an owned chunked bump arena with a paused machine state for zero-`Pin`
//!   cross-thread migration and enforces that cancelled kernel DMA buffers drain before arena reset.
//! - [`lease`]: zero-copy kernel provided-buffer rings (`IORING_REGISTER_PBUF_RING`) with linear
//!   branded [`LeasedBuf`] handles and [`ReturnBuf`] requests.
//! - [`record`]: deterministic [`RecordHandler`] that captures any live/simulated run into a
//!   zero-IO [`Script`] or copy-pasteable Rust test source.
//! - [`graph`]: unified `#![no_std]` machine state-graph verifier and Lean 4 transition-system
//!   emitter.
//! - [`Handler`] + [`drive`]: the one execution loop shared by `IoUring`, `Kqueue`, `SimHandler`,
//!   and deterministic [`Script`] unit tests.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![cfg_attr(blaze, feature(lang_items))]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub use blaze_fixed::fixed;
pub mod buchi;
pub mod durable;
pub mod graph;
pub mod lease;
pub mod myhill_nerode;
pub use blaze_fixed::planted;
pub mod race;
pub mod record;
pub mod script;
pub mod task_frame;

#[cfg(test)]
mod tests;

use core::fmt;

pub use buchi::{
    BuchiError, BuchiPlant, FairnessRule, LassoCounterexample, LivenessProof, LivenessSpec,
    verify_buchi_liveness, verify_buchi_liveness_with, verify_buchi_liveness_with_terminals,
    verify_buchi_liveness_with_terminals_planted,
};
pub use durable::{
    DEFAULT_JOURNAL_CAP, DEFAULT_PAYLOAD_CAP, DurableCodec, DurableError, DurableHandlerError,
    DurableJournal, DurablePlant, DurableRecorder, DurableReplayHandler, DurableRequest,
    HibernateOutcome, JOURNAL_MAGIC, JOURNAL_VERSION, JournalEntry, JournalKind, SchemaHash,
    drive_and_snapshot,
};
pub use fixed::{FixedIntoIter, FixedIter, FixedVec, Full};
pub use graph::{
    EdgeKind, EmitLeanError, GraphEdge, GraphError, GraphPlant, HandleOp, HandleSlot, MAX_GRAPH_STATES,
    MachineGraph, StateId, StateNode, emit_lean, verify_graph, verify_graph_with,
    verify_graph_with_terminals, verify_graph_with_terminals_planted,
};
pub use lease::{
    Brand, BufferRing, DEFAULT_RING_WORDS, LeaseError, LeasePlant, LeasedBuf, ReturnBuf, RingBufId,
    RingGroupId, with_brand,
};
pub use myhill_nerode::{
    MAX_MINIMIZE_EDGES, MinimalityProof, MinimizeError, MinimizePlant, MinimizedMachine,
    MinimizedMachineGraph, QuotientError, StateEquivalenceMap, StateMappingEntry,
    UnverifiedMinimization, minimize_graph, minimize_graph_unverified_with,
    minimize_graph_with_terminals, minimize_graph_with_terminals_unverified_with,
    verify_minimality, verify_minimality_with_terminals,
};
pub use planted::{NoPlant, Plant, Planted, Plants};
pub use race::{
    BranchFailure, BranchStep, CancelledTransfer, RaceBranch, RacePlant, RaceProgress, RaceSlot,
    RaceVerdict, TransferHandle, VerifiedRace,
};
pub use record::{RecordHandler, RecordableRequest, StepCopy, TranscriptEntry};
pub use script::{DEFAULT_SCRIPT_CAP, Expect, Script, ScriptError};
pub use task_frame::{DmaTicket, FrameBusy, TaskFrame, TaskFramePlant};

/// Something a machine may ask a [`Handler`] to perform.
///
/// Each concrete request type is `#[blaze::linear]` and fixes the exact type of its answer,
/// eliminating the monolithic `Effect`/`Done` surface and preventing mismatched completion arms.
#[cfg_attr(blaze, lang = "blaze_request")]
pub trait Request: Sized {
    /// The typed answer returned to the [`Waiting`] state when this request completes.
    ///
    /// `'s` borrows driver-owned scratch bytes for a single step (`Read`); requests that take
    /// caller-owned DMA buffers (`ReadInto`, `WriteFrom`, `ReadAll`) ignore `'s` and return the
    /// owned buffer directly.
    type Answer<'s>;
}

/// Terminal success outcome of a machine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Done<T>(pub T);

/// Terminal failure outcome of a machine.
///
/// Normal `Fail` exits must close any linear handles (or transfer them inside `E` to the caller);
/// only external [`Stopped`] cancellation abandons handles to driver reclamation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fail<E>(pub E);

/// Why a running machine was stopped externally by its handler.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CancelReason {
    /// Explicitly cancelled by a parent scope or sibling `Race` winner.
    Cancelled,
    /// The task's monotonic deadline expired.
    Deadline,
}

/// Bounded cleanup budget granted to [`Waiting::on_cancel`] when a state overrides default
/// abandonment to perform graceful teardown (closing a handle, removing a temp file, killing a
/// child process; rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct GraceBudget {
    /// Maximum nanoseconds of virtual/monotonic time allowed for cleanup.
    pub max_ns: u64,
    /// Maximum cleanup transitions allowed before forced abandonment.
    pub max_steps: u32,
}

impl GraceBudget {
    /// Zero grace budget: immediate abandonment with no further IO steps.
    pub const NONE: Self = Self { max_ns: 0, max_steps: 0 };

    /// Standard bounded cleanup budget (50 ms, at most 16 cleanup steps).
    pub const DEFAULT: Self = Self { max_ns: 50_000_000, max_steps: 16 };
}

/// Structured child-scope cancellation and concurrency budget (rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ScopeBudget {
    /// Bounded graceful cleanup budget granted to each child on parent cancellation.
    pub grace: GraceBudget,
    /// Maximum concurrent child machines permitted inside one structured scope.
    pub max_children: u16,
}

impl ScopeBudget {
    /// Standard bounded child-scope budget (`GraceBudget::DEFAULT`, at most 64 concurrent children).
    pub const DEFAULT: Self = Self { grace: GraceBudget::DEFAULT, max_children: 64 };
}

/// External cancellation or deadline notice delivered to a waiting state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stopped {
    pub reason: CancelReason,
    pub grace: GraceBudget,
}

impl Stopped {
    #[inline]
    pub const fn cancelled(grace: GraceBudget) -> Self {
        Self { reason: CancelReason::Cancelled, grace }
    }

    #[inline]
    pub const fn deadline(grace: GraceBudget) -> Self {
        Self { reason: CancelReason::Deadline, grace }
    }
}

/// What a [`Waiting`] state chooses to do when externally cancelled.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CancelAction<Next> {
    /// Abandon immediately; the handler reclaims any task-owned handles in its table.
    Abandon,
    /// Run bounded graceful cleanup under [`Stopped::grace`] before terminating.
    Cleanup(Next),
}

/// A linear request paired with the disjoint [`Waiting`] continuation state that receives its
/// answer.
///
/// Producing `(request, waiting)` by value avoids borrowing `self` across IO, so linear handles
/// move cleanly into `Close`, owned DMA buffers move cleanly into `ReadInto`/`WriteFrom`, and
/// paused states stay plain movable values with zero `Pin`.
#[blaze::linear]
#[derive(Debug)]
pub struct Ask<R, W> {
    pub request: R,
    pub waiting: W,
}

impl<#[blaze::linear] R, #[blaze::linear] W> Ask<R, W> {
    #[inline]
    pub const fn new(request: R, waiting: W) -> Self {
        Self { request, waiting }
    }

    #[blaze::consumes]
    #[inline]
    pub fn split(self) -> (R, W) {
        (self.request, self.waiting)
    }
}

/// Structured delegation to a child machine `Child`, resuming continuation `K` with the child's
/// terminal `Result<Child::Out, Child::Err>`.
#[blaze::linear]
#[derive(Debug)]
pub struct Call<Child, K> {
    pub child: Child,
    pub then: K,
}

impl<#[blaze::linear] Child, #[blaze::linear] K> Call<Child, K> {
    #[inline]
    pub const fn new(child: Child, then: K) -> Self {
        Self { child, then }
    }

    #[blaze::consumes]
    #[inline]
    pub fn split(self) -> (Child, K) {
        (self.child, self.then)
    }
}

/// One waiting state of an explicit sans-IO state machine.
///
/// Its associated types (`Waits`, `Next`) state the node's incoming answer type and every outgoing
/// edge directly in the signature. `Ctx` carries explicit non-storable capabilities needed during
/// transitions (such as `&BrandedBump<'id, Frame>` from `drop-with.md`), keeping state structs
/// compact and `#![blaze::sans_io]`-clean.
pub trait Waiting<Ctx = ()>: Sized {
    /// The typed request whose answer resumes this state.
    type Waits: Request;
    /// Every state or terminal outcome this state may transition to.
    ///
    /// Under `#![blaze::error_unions]`, this is an anonymous union (`Ask<Send, Sending> | Done<T> | Fail<E>`);
    /// on standard Rust crates, [`Step`] or a named `<State>Next` enum.
    type Next;

    /// Consumes this state with the answer to [`Self::Waits`] and returns the next transition.
    #[blaze::consumes]
    fn resume(self, answer: <Self::Waits as Request>::Answer<'_>, cx: &mut Ctx) -> Self::Next;

    /// Handles external cancellation or deadline expiry under [`Stopped::grace`].
    ///
    /// Defaults to [`CancelAction::Abandon`], letting the handler reclaim any task-owned handles
    /// once in-flight DMA buffers drain.
    #[blaze::consumes]
    fn on_cancel(self, _stopped: Stopped, _cx: &mut Ctx) -> CancelAction<Self::Next> {
        CancelAction::Abandon
    }
}

/// Portable 3-way transition outcome for Rust-edition crates (interoperable with anonymous unions
/// `Ask<R, W> | Done<T> | Fail<E>` in Blaze-edition crates).
#[derive(Debug)]
pub enum Step<R, W, T, E> {
    /// Submit `R` to the handler and resume `W` with its answer.
    Ask(Ask<R, W>),
    /// Machine completed successfully.
    Done(Done<T>),
    /// Machine failed with a typed domain error (all owned handles closed or returned in `E`).
    Fail(Fail<E>),
}

impl<R, W, T, E> Step<R, W, T, E> {
    #[inline]
    pub const fn ask(request: R, waiting: W) -> Self {
        Self::Ask(Ask { request, waiting })
    }

    #[inline]
    pub const fn done(value: T) -> Self {
        Self::Done(Done(value))
    }

    #[inline]
    pub const fn fail(err: E) -> Self {
        Self::Fail(Fail(err))
    }
}

/// Product request that submits BOTH `first` and `second` concurrently and resumes when the first
/// completes (structured `select`, e.g. `Race<RecvInto, Timer>`).
///
/// The handler cancels the losing branch and guarantees any DMA buffer lent to the loser is
/// returned only after the cancelled operation completes, never before.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct Race<A, B> {
    pub first: A,
    pub second: B,
}

impl<#[blaze::linear] A, #[blaze::linear] B> Race<A, B> {
    #[inline]
    pub const fn new(first: A, second: B) -> Self {
        Self { first, second }
    }

    #[blaze::consumes]
    #[inline]
    pub fn split(self) -> (A, B) {
        (self.first, self.second)
    }
}

/// Which arm of a [`Race`] completed first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RaceOutcome<A, B> {
    First(A),
    Second(B),
}

impl<A: Request, B: Request> Request for Race<A, B> {
    type Answer<'s> = RaceOutcome<A::Answer<'s>, B::Answer<'s>>;
}

/// Product request that submits BOTH `first` and `second` concurrently and resumes only after
/// BOTH have completed (structured `join`, e.g. `Join<ReadFile, ReadFile>`).
///
/// Unlike [`Race`], neither branch is cancelled when the other finishes first; on external
/// cancellation (`Stopped`), the handler cancels any still-in-flight arm and drains its DMA
/// buffers before delivering [`Perform::Stopped`].
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct Join<A, B> {
    pub first: A,
    pub second: B,
}

impl<#[blaze::linear] A, #[blaze::linear] B> Join<A, B> {
    #[inline]
    pub const fn new(first: A, second: B) -> Self {
        Self { first, second }
    }

    #[blaze::consumes]
    #[inline]
    pub fn split(self) -> (A, B) {
        (self.first, self.second)
    }
}

impl<A: Request, B: Request> Request for Join<A, B> {
    type Answer<'s> = (A::Answer<'s>, B::Answer<'s>);
}

/// Linked sequential request (`IOSQE_IO_LINK`): submits `first` and, if `first` succeeds without
/// cancelling, submits `second` in the same kernel submission chain (e.g. `WriteFrom -> Flush`).
///
/// If `first` fails or cancels, the driver skips/cancels `second` (`ECANCELED`) and delivers
/// [`ChainOutcome::FirstOnly`].
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct Chain<A, B> {
    pub first: A,
    pub second: B,
}

impl<#[blaze::linear] A, #[blaze::linear] B> Chain<A, B> {
    #[inline]
    pub const fn new(first: A, second: B) -> Self {
        Self { first, second }
    }

    #[blaze::consumes]
    #[inline]
    pub fn split(self) -> (A, B) {
        (self.first, self.second)
    }
}

/// Outcome of a linked [`Chain`] (`IOSQE_IO_LINK`) request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainOutcome<A, B> {
    /// Both `first` and `second` completed.
    Both(A, B),
    /// Only `first` completed; `second` was skipped/`ECANCELED` because `first` failed or
    /// cancelled.
    FirstOnly(A),
}

impl<A: Request, B: Request> Request for Chain<A, B> {
    type Answer<'s> = ChainOutcome<A::Answer<'s>, B::Answer<'s>>;
}

/// Bounded-N fan-out request (`CAP` inline slots, zero heap allocation) for saturating `io_uring`
/// or handling concurrent duplex streams (e.g. `dir walk`, `tree copy`, `stdout` + `stderr` +
/// `wait` in `spawn-and-collect`).
#[blaze::linear]
#[derive(Debug)]
pub struct Batch<R, const CAP: usize> {
    items: FixedVec<R, CAP>,
}

impl<R, const CAP: usize> Batch<R, CAP> {
    /// Creates an empty batch with `CAP` inline slots.
    #[inline]
    pub const fn new() -> Self {
        Self { items: FixedVec::new() }
    }

    /// Appends one request to the batch; refuses cleanly with the request returned if full.
    #[inline]
    pub fn try_push(#[blaze::consumes] &mut self, #[blaze::consumes] req: R) -> Result<usize, R> {
        let idx = self.items.len();
        if idx >= self.cap() {
            return Err(req);
        }
        self.items.push(req).map(|()| idx).map_err(|full| full.value)
    }

    /// Number of queued requests.
    #[inline]
    pub const fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Maximum requests with distinct, representable [`BatchReady::index`] values.
    #[inline]
    pub const fn cap(&self) -> usize {
        let Some(slots) = 1usize.checked_shl(u16::BITS) else {
            return CAP;
        };
        if CAP < slots { CAP } else { slots }
    }

    /// Borrows the queued request at `index`, or `None` if out of range.
    #[inline]
    pub fn get(&self, index: usize) -> Option<&R> {
        self.items.get(index)
    }

    /// Iterates over the queued requests in submission order.
    #[inline]
    pub fn iter(&self) -> FixedIter<'_, R> {
        self.items.iter()
    }

    /// Consumes the batch and yields its requests in submission order.
    #[blaze::consumes]
    #[inline]
    pub fn into_items(self) -> FixedVec<R, CAP> {
        self.items
    }
}

impl<R, const CAP: usize> Default for Batch<R, CAP> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// One completed entry from a [`Batch`] request, paired with its submission slot index.
#[derive(Debug, PartialEq, Eq)]
pub struct BatchReady<A> {
    pub index: u16,
    pub answer: A,
}

impl<R: Request, const CAP: usize> Request for Batch<R, CAP> {
    type Answer<'s> = FixedVec<BatchReady<R::Answer<'s>>, CAP>;
}

/// One uniform step of a runnable [`Machine`].
#[derive(Debug)]
pub enum Turn<M, R, T, E> {
    /// Perform `request` and resume `next` with its answer.
    Ask { request: R, next: M },
    /// Machine completed successfully.
    Done(T),
    /// Machine failed with a typed domain error.
    Fail(E),
}

/// Uniform executable machine ABI targeted by BOTH explicit state-graph machines and compiled
/// one-shot `suspend` coroutines.
pub trait Machine<Ctx = ()>: Sized {
    /// The typed request union this machine emits.
    type Req: Request;
    /// Output on [`Turn::Done`].
    type Out;
    /// Error on [`Turn::Fail`].
    type Err;

    /// Advances the machine into its first request or immediate terminal result.
    #[blaze::consumes]
    fn start(self, cx: &mut Ctx) -> Turn<Self, Self::Req, Self::Out, Self::Err>;

    /// Resumes the paused machine with the answer to its last emitted request.
    #[blaze::consumes]
    fn resume(
        self,
        answer: <Self::Req as Request>::Answer<'_>,
        cx: &mut Ctx,
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err>;

    /// Notifies the paused machine of external cancellation or deadline expiry.
    #[blaze::consumes]
    fn on_cancel(
        self,
        _stopped: Stopped,
        _cx: &mut Ctx,
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        CancelAction::Abandon
    }
}

/// Result of handling one request inside [`Handler::perform`].
#[derive(Debug)]
pub enum Perform<A> {
    /// The request completed with its typed answer.
    Answered(A),
    /// External cancellation or deadline expired before the request completed.
    Stopped(Stopped),
}

/// One-shot algebraic effect handler / IO driver for a [`Request`] family.
///
/// Implemented by native drivers (`IoUring`, `Kqueue`), deterministic simulation (`SimHandler`),
/// and unit-test [`Script`]s.
pub trait Handler<R: Request> {
    /// Driver-level failure (e.g. script mismatch, handle leak on normal exit, watchdog trip).
    type Error;

    /// Reclaim a request that never reached submission (including exhaustion
    /// of normal or cleanup fuel). Do not perform the requested IO or deliver an answer.
    /// Handlers for linear resources must discharge their obligations here,
    /// and wrappers must forward to the owner. Ordinary values need only drop.
    fn discard(&mut self, #[blaze::consumes] request: R) -> Result<(), Self::Error> {
        core::mem::drop(request);
        Ok(())
    }

    /// Validate the completed run on success, machine failure, or abandonment
    /// (including forced abandonment when cleanup fuel runs out). Replay
    /// handlers can reject an unconsumed history suffix.
    /// Wrappers must forward this to the underlying handler.
    fn finish_run(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    /// Performs `request` and invokes `deliver` with the typed [`Perform`] outcome (letting lent
    /// `&'s [u8]` answers live cleanly on the handler's stack/scratch frame without global alloc).
    /// On failure the handler owns reclamation of `request`. Complete all fallible work before
    /// calling `deliver` and return its linear output intact, as it may own the next request.
    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: R,
        #[blaze::consumes] deliver: impl FnOnce(Perform<R::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error>;
}

/// Outcome of driving a [`Machine`] to completion through [`drive`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DriveError<E, H> {
    /// Machine returned [`Turn::Fail`].
    Machine(E),
    /// Machine was stopped externally (cancellation or deadline) and abandoned cleanly.
    Stopped(Stopped),
    /// Driver/handler itself failed (script mismatch, leaked handle, etc.).
    Handler(H),
    /// Machine exceeded its step fuel bound (rule 18 `bounded-progress`).
    StepBudgetExhausted { max_steps: u32 },
}

impl<E: fmt::Display, H: fmt::Display> fmt::Display for DriveError<E, H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriveError::Machine(e) => write!(f, "machine failed: {e}"),
            DriveError::Stopped(s) => write!(f, "machine stopped ({:?})", s.reason),
            DriveError::Handler(h) => write!(f, "handler failed: {h}"),
            DriveError::StepBudgetExhausted { max_steps } => {
                write!(f, "machine exceeded bounded progress budget of {max_steps} steps")
            }
        }
    }
}

/// Options for [`drive`] (`#[blaze::args]`, rule 83 `options-struct`).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct DriveOpts {
    /// Maximum request/resume steps allowed before returning [`DriveError::StepBudgetExhausted`]
    /// (rule 18 `bounded-progress`).
    pub max_steps: u32,
}

/// A stop switches fuel sources exactly once. A later stop can tighten the
/// remaining grant, even when a different continuation handles it.
enum DriveBudget {
    Running { steps: u32 },
    Cleanup { original: Stopped, left: GraceBudget },
}

impl DriveBudget {
    fn charge<E, H>(&mut self, opts: DriveOpts) -> Result<(), DriveError<E, H>> {
        match self {
            Self::Running { steps } => {
                if *steps >= opts.max_steps {
                    return Err(DriveError::StepBudgetExhausted { max_steps: opts.max_steps });
                }
                *steps += 1;
            }
            Self::Cleanup { original, left } => {
                if left.max_ns == 0 {
                    return Err(DriveError::Stopped(*original));
                }
                left.max_steps = left.max_steps.checked_sub(1).ok_or(DriveError::Stopped(*original))?;
            }
        }
        Ok(())
    }

    fn stop(&mut self, mut notice: Stopped) -> (Stopped, Stopped) {
        let original = match self {
            Self::Running { .. } => notice,
            Self::Cleanup { original, left } => {
                notice.grace.max_steps = notice.grace.max_steps.min(left.max_steps);
                notice.grace.max_ns = notice.grace.max_ns.min(left.max_ns);
                *original
            }
        };
        *self = Self::Cleanup { original, left: notice.grace };
        (original, notice)
    }
}

/// The one driver loop: start, perform, resume, repeat—with bounded step fuel and bounded
/// graceful cancellation cleanup.
/// The handler owns the clock and must enforce elapsed time against the original
/// cleanup deadline. This sans-IO loop enforces step counts and zero time grants.
pub fn drive<M, Ctx, H>(
    #[blaze::consumes] handler: &mut H,
    cx: &mut Ctx,
    #[blaze::consumes] machine: M,
    opts: DriveOpts,
) -> Result<M::Out, DriveError<M::Err, H::Error>>
where
    M: Machine<Ctx>,
    H: Handler<M::Req>,
{
    let terminal = run_sub(&mut *handler, cx, machine, opts);
    match &terminal {
        Ok(_) | Err(DriveError::Machine(_) | DriveError::Stopped(_)) => {
            handler.finish_run().map_err(DriveError::Handler)?;
        }
        Err(DriveError::Handler(_) | DriveError::StepBudgetExhausted { .. }) => {}
    }
    terminal
}

/// Run a [`Call`] child with its own step budget on the parent's handler.
/// Only the outer [`drive`] finalizes the run. The parent may still need to
/// consume further requests from the same replay history.
pub fn run_sub<Child, Ctx, H>(
    #[blaze::consumes] handler: &mut H,
    cx: &mut Ctx,
    #[blaze::consumes] child: Child,
    opts: DriveOpts,
) -> Result<Child::Out, DriveError<Child::Err, H::Error>>
where
    Child: Machine<Ctx>,
    H: Handler<Child::Req>,
{
    let mut turn = child.start(cx);
    let mut budget = DriveBudget::Running { steps: 0 };

    loop {
        match turn {
            Turn::Done(out) => break Ok(out),
            Turn::Fail(err) => break Err(DriveError::Machine(err)),
            Turn::Ask { request, next } => {
                if let Err(exhausted) = budget.charge(opts) {
                    handler.discard(request).map_err(DriveError::Handler)?;
                    return Err(exhausted);
                }
                let outcome = handler
                    .perform(request, |perf| match perf {
                        Perform::Answered(ans) => Ok(next.resume(ans, cx)),
                        Perform::Stopped(stopped) => {
                            let (original, notice) = budget.stop(stopped);
                            match next.on_cancel(notice, cx) {
                                CancelAction::Abandon => Err(original),
                                CancelAction::Cleanup(cleanup_turn) => Ok(cleanup_turn),
                            }
                        }
                    })
                    .map_err(DriveError::Handler)?;
                turn = match outcome {
                    Ok(next_turn) => next_turn,
                    Err(stopped) => break Err(DriveError::Stopped(stopped)),
                };
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Compiled `.do` workflow -> `Machine` / `Handler` caller bridge
// ---------------------------------------------------------------------------

/// Step status code returned by a compiled `.do` machine when suspending with a request (`Ask`;
/// matches `blaze_build::DO_STATUS_ASK`).
pub const DO_STATUS_ASK: u64 = 0;

/// Step status code returned by a compiled `.do` machine when completing (`Done`; matches
/// `blaze_build::DO_STATUS_DONE`).
pub const DO_STATUS_DONE: u64 = 1;

/// Decoded `(status, point)` pair from a compiled `.do` machine's `step` entry ABI.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DoStatus {
    /// Machine suspended at compiler suspend point `point` and wrote its next request to `out`.
    Ask { point: u32 },
    /// Machine completed and wrote its return value to `out`.
    Done,
}

/// Decodes a raw `(status, point)` return pair from a compiled `.do` machine's `step` entry.
/// Returns `None` on an unrecognized status code or a point ordinal past `u32::MAX`.
#[inline]
pub const fn decode_do_status(status: u64, point: u64) -> Option<DoStatus> {
    let [a, b, c, d, 0, 0, 0, 0] = point.to_le_bytes() else {
        return None;
    };
    match status {
        DO_STATUS_ASK => Some(DoStatus::Ask { point: u32::from_le_bytes([a, b, c, d]) }),
        DO_STATUS_DONE => Some(DoStatus::Done),
        _ => None,
    }
}

/// Outcome of one transition of a compiled `.do` workflow ([`DoWorkflow`]).
///
/// Unlike hand-written [`Machine`] state enums that declare one enum variant per suspend point,
/// a compiled `.do` workflow updates its zero-`Pin` state frame in place and yields either the
/// next [`Request`] (`Ask`, tagged with its suspend-point ordinal) or its terminal value (`Done`).
#[derive(Debug)]
pub enum DoStep<R, T> {
    /// Suspended at compiler suspend point `point`, yielding `request` to the [`Handler`].
    Ask { request: R, point: u32 },
    /// Workflow completed with terminal value `T`.
    Done(T),
}

impl<R, T> DoStep<R, T> {
    #[inline]
    pub const fn ask(request: R, point: u32) -> Self {
        Self::Ask { request, point }
    }

    #[inline]
    pub const fn done(value: T) -> Self {
        Self::Done(value)
    }
}

/// Compiled one-shot lexical `.do` state machine ABI (`packages/machine/sans-io-machines.md`).
///
/// Every `.do` workflow lowered through `split_do_machine_body_bounded` compiles to a movable
/// zero-`Pin` state frame (`Self: Sized`), a `step` transition (initial entry when `answer` is
/// `None`; resume at the active suspend point when `answer` is `Some`), and a bounded `on_cancel`
/// entry that executes active lexical `defer` blocks in LIFO order.
///
/// Wrap any `W: DoWorkflow<Ctx>` in [`CompiledMachine`] / [`CompiledResultMachine`] or call
/// [`drive_do`] / [`drive_do_result`] to execute it directly over any [`Handler`] (`IoUring`,
/// `Kqueue`, `DriverHandler`, `SimHandler`, `RecordHandler`, or [`Script`]) with zero manual
/// state-enum boilerplate.
pub trait DoWorkflow<Ctx = ()>: Sized {
    /// Request type (or request union) yielded by `.do` suspension points in this workflow.
    type Req: Request;
    /// Workflow return type on normal completion.
    type Out;

    /// Advances the workflow from `UNRESUMED` (`answer.is_none()`) or resumes the active suspend
    /// point with `answer` (`answer.is_some()`).
    fn step(
        &mut self,
        answer: Option<<Self::Req as Request>::Answer<'_>>,
        cx: &mut Ctx,
    ) -> DoStep<Self::Req, Self::Out>;

    /// Executes bounded cancellation cleanup (`on_cancel` / active lexical `defer` blocks) when
    /// the handler delivers [`Stopped`].
    fn on_cancel(
        &mut self,
        _stopped: Stopped,
        _cx: &mut Ctx,
    ) -> CancelAction<DoStep<Self::Req, Self::Out>> {
        CancelAction::Abandon
    }
}

/// Zero-boilerplate [`Machine`] adapter for any infallible compiled `.do` workflow (`W: DoWorkflow`).
#[derive(Debug)]
pub struct CompiledMachine<W> {
    workflow: W,
    last_point: Option<u32>,
}

impl<W> CompiledMachine<W> {
    #[inline]
    pub const fn new(workflow: W) -> Self {
        Self { workflow, last_point: None }
    }

    /// The compiler suspend-point ordinal of the most recent [`DoStep::Ask`], if paused.
    #[inline]
    pub const fn last_point(&self) -> Option<u32> {
        self.last_point
    }

    #[inline]
    pub const fn workflow(&self) -> &W {
        &self.workflow
    }

    #[inline]
    pub fn into_inner(self) -> W {
        self.workflow
    }

    #[inline]
    fn map_step<R, Out>(mut self, step: DoStep<R, Out>) -> Turn<Self, R, Out, core::convert::Infallible> {
        match step {
            DoStep::Ask { request, point } => {
                self.last_point = Some(point);
                Turn::Ask { request, next: self }
            }
            DoStep::Done(out) => {
                self.last_point = None;
                Turn::Done(out)
            }
        }
    }
}

impl<W, Ctx> Machine<Ctx> for CompiledMachine<W>
where
    W: DoWorkflow<Ctx>,
{
    type Req = W::Req;
    type Out = W::Out;
    type Err = core::convert::Infallible;

    #[inline]
    fn start(mut self, cx: &mut Ctx) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let step = self.workflow.step(None, cx);
        self.map_step(step)
    }

    #[inline]
    fn resume(
        mut self,
        answer: <Self::Req as Request>::Answer<'_>,
        cx: &mut Ctx,
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let step = self.workflow.step(Some(answer), cx);
        self.map_step(step)
    }

    #[inline]
    fn on_cancel(
        mut self,
        stopped: Stopped,
        cx: &mut Ctx,
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        match self.workflow.on_cancel(stopped, cx) {
            CancelAction::Abandon => CancelAction::Abandon,
            CancelAction::Cleanup(step) => CancelAction::Cleanup(self.map_step(step)),
        }
    }
}

/// Zero-boilerplate [`Machine`] adapter for any fallible compiled `.do` workflow
/// (`W: DoWorkflow<Ctx, Out = Result<T, E>>`), mapping `Ok(v)` -> [`Turn::Done`] and
/// `Err(e)` -> [`Turn::Fail`].
#[derive(Debug)]
pub struct CompiledResultMachine<W> {
    workflow: W,
    last_point: Option<u32>,
}

impl<W> CompiledResultMachine<W> {
    #[inline]
    pub const fn new(workflow: W) -> Self {
        Self { workflow, last_point: None }
    }

    /// The compiler suspend-point ordinal of the most recent [`DoStep::Ask`], if paused.
    #[inline]
    pub const fn last_point(&self) -> Option<u32> {
        self.last_point
    }

    #[inline]
    pub const fn workflow(&self) -> &W {
        &self.workflow
    }

    #[inline]
    pub fn into_inner(self) -> W {
        self.workflow
    }

    #[inline]
    fn map_step<R, T, E>(mut self, step: DoStep<R, Result<T, E>>) -> Turn<Self, R, T, E> {
        match step {
            DoStep::Ask { request, point } => {
                self.last_point = Some(point);
                Turn::Ask { request, next: self }
            }
            DoStep::Done(Ok(out)) => {
                self.last_point = None;
                Turn::Done(out)
            }
            DoStep::Done(Err(err)) => {
                self.last_point = None;
                Turn::Fail(err)
            }
        }
    }
}

impl<W, T, E, Ctx> Machine<Ctx> for CompiledResultMachine<W>
where
    W: DoWorkflow<Ctx, Out = Result<T, E>>,
{
    type Req = W::Req;
    type Out = T;
    type Err = E;

    #[inline]
    fn start(mut self, cx: &mut Ctx) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let step = self.workflow.step(None, cx);
        self.map_step(step)
    }

    #[inline]
    fn resume(
        mut self,
        answer: <Self::Req as Request>::Answer<'_>,
        cx: &mut Ctx,
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let step = self.workflow.step(Some(answer), cx);
        self.map_step(step)
    }

    #[inline]
    fn on_cancel(
        mut self,
        stopped: Stopped,
        cx: &mut Ctx,
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        match self.workflow.on_cancel(stopped, cx) {
            CancelAction::Abandon => CancelAction::Abandon,
            CancelAction::Cleanup(step) => CancelAction::Cleanup(self.map_step(step)),
        }
    }
}

/// [`DoWorkflow`] built directly from a movable zero-`Pin` state frame `S` and its compiled
/// `step` and `on_cancel` entry functions, requiring no manual state enum or trait impl.
pub struct FnDoWorkflow<S, R, Out, Ctx, StepF, CancelF> {
    state: S,
    step_fn: StepF,
    cancel_fn: CancelF,
    _marker: core::marker::PhantomData<fn(&mut Ctx) -> (R, Out)>,
}

impl<S, R, Out, Ctx, StepF, CancelF> FnDoWorkflow<S, R, Out, Ctx, StepF, CancelF> {
    #[inline]
    pub const fn new(state: S, step_fn: StepF, cancel_fn: CancelF) -> Self {
        Self {
            state,
            step_fn,
            cancel_fn,
            _marker: core::marker::PhantomData,
        }
    }

    #[inline]
    pub const fn state(&self) -> &S {
        &self.state
    }

    #[inline]
    pub fn state_mut(&mut self) -> &mut S {
        &mut self.state
    }

    #[inline]
    pub fn into_state(self) -> S {
        self.state
    }
}

impl<S, R, Out, Ctx, StepF, CancelF> DoWorkflow<Ctx> for FnDoWorkflow<S, R, Out, Ctx, StepF, CancelF>
where
    R: Request,
    StepF: for<'s> FnMut(&mut S, Option<R::Answer<'s>>, &mut Ctx) -> DoStep<R, Out>,
    CancelF: FnMut(&mut S, Stopped, &mut Ctx) -> CancelAction<DoStep<R, Out>>,
{
    type Req = R;
    type Out = Out;

    #[inline]
    fn step(
        &mut self,
        answer: Option<<Self::Req as Request>::Answer<'_>>,
        cx: &mut Ctx,
    ) -> DoStep<Self::Req, Self::Out> {
        (self.step_fn)(&mut self.state, answer, cx)
    }

    #[inline]
    fn on_cancel(
        &mut self,
        stopped: Stopped,
        cx: &mut Ctx,
    ) -> CancelAction<DoStep<Self::Req, Self::Out>> {
        (self.cancel_fn)(&mut self.state, stopped, cx)
    }
}

/// Drives an infallible compiled `.do` workflow (`W: DoWorkflow<Ctx>`) to completion over any
/// [`Handler`] (`IoUring`, `Kqueue`, `DriverHandler`, `SimHandler`, `RecordHandler`, or
/// [`Script`]) with zero manual state-enum boilerplate.
pub fn drive_do<W, Ctx, H>(
    handler: &mut H,
    cx: &mut Ctx,
    workflow: W,
    opts: DriveOpts,
) -> Result<W::Out, DriveError<core::convert::Infallible, H::Error>>
where
    W: DoWorkflow<Ctx>,
    H: Handler<W::Req>,
{
    drive(handler, cx, CompiledMachine::new(workflow), opts)
}

/// Drives a fallible compiled `.do` workflow (`W: DoWorkflow<Ctx, Out = Result<T, E>>`) to
/// completion over any [`Handler`], surfacing `Ok(T)` or `Err(DriveError::Machine(E))`.
pub fn drive_do_result<W, T, E, Ctx, H>(
    handler: &mut H,
    cx: &mut Ctx,
    workflow: W,
    opts: DriveOpts,
) -> Result<T, DriveError<E, H::Error>>
where
    W: DoWorkflow<Ctx, Out = Result<T, E>>,
    H: Handler<W::Req>,
{
    drive(handler, cx, CompiledResultMachine::new(workflow), opts)
}

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected Ok, got Err({error:?})"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T: fmt::Debug, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("expected Err, got Ok({value:?})"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_some<T>(option: Option<T>) -> T {
    match option {
        Some(value) => value,
        None => panic!("expected Some, got None"),
    }
}

#[cfg(test)]
#[test]
fn last_cleanup_step_is_charged_once() {
    let grace = GraceBudget { max_steps: 1, max_ns: 1 };
    let original = Stopped::cancelled(grace);
    let mut budget = DriveBudget::Cleanup { original, left: grace };
    let opts = DriveOpts { max_steps: 0 };
    assert_eq!(budget.charge::<(), ()>(opts), Ok(()));
    assert_eq!(budget.charge::<(), ()>(opts), Err(DriveError::Stopped(original)));
}
