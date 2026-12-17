//! Consumer-side quiescent turn-boundary hot-reload state machine (`blaze run --vfs --live`).
//!
//! [`ReloadHost`] is strictly a **read-only consumer** of committed Git generations
//! ([`CommittedGen`]) — it holds zero write/commit effects against `.bgit` or `vfs.bgws`.
//!
//! # Lifecycle & Safety Invariants
//!
//! 1. **Monotonic committed generations:** only accepts `target.generation > current.generation`
//!    with valid real Git commit provenance (`commit_b3`, `commit_oid`, `work_tree_b3`).
//! 2. **Quiescent turn boundary:** buffers incoming events in a bounded `VecDeque` during
//!    `Quiescing` and `Migrating`, waiting until `in_flight == 0` before snapshotting/migrating
//!    state (keeping OS sockets/handles alive in the thin driver!).
//! 3. **Linear typestate handles (`#[blaze::linear]`):**
//!    - [`TurnPermit`]: handed out in [`ReloadEffect::RunTurn`] and consumed when returned in
//!      [`ReloadEvent::TurnFinished`].
//!    - [`StagedJitToken`]: handed out in [`ReloadEffect::CommitSwap`] or
//!      [`ReloadEffect::Rollback`] and consumed via [`StagedJitToken::commit`] or
//!      [`StagedJitToken::abort`].
//! 4. **Atomic rollback:** any staging failure, quiesce timeout, migration error, or invariant
//!    failure aborts the staged JIT transaction, preserves V1 code & state untouched, and drains
//!    all buffered events cleanly on V1 with zero lost events.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_data::Map;
use blaze_format_core::SchemaHash;
use blaze_ids::ContentId;
use blaze_machine::{DoStep, DoWorkflow, Request};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::cap::VecDeque;
use blaze_own::{Arc, DropWith, Erased, Vec as OwnVec, replace_linear};

use crate::StateError;
use crate::diff::{AutoOp, BreakingDelta, MAX_SCHEMA_WALK, MigrationPlan};
use crate::plant::StatePlant;
use crate::root::{StateSnapshot, decode_snapshot_envelope, encode_snapshot_envelope};
use crate::schema::{SchemaDesc, compute_type_hash};
use crate::vfs_tx::{CommittedGen, ReceivedSchema};

// A driver may deliver an arbitrarily deep plan even on a stale generation.
// Release only a verified, depth-bounded plan into the host state machine.
struct ReceivedPlan<A: Allocator + Copy>(MigrationPlan<A>);

impl<A: Allocator + Copy> Drop for ReceivedPlan<A> {
    fn drop(&mut self) {
        let ops = match &mut self.0 {
            MigrationPlan::Trivial { .. } => return,
            MigrationPlan::AutoMigratable(auto) => &mut auto.ops,
            MigrationPlan::NeedsSynthesizedMigration { report, prompt_spec } => {
                prompt_spec.from_schema.clear_iteratively();
                prompt_spec.to_schema.clear_iteratively();
                for delta in report.breaking.as_mut_slice().iter_mut()
                    .chain(prompt_spec.breaking.as_mut_slice().iter_mut())
                {
                    match delta {
                        BreakingDelta::AddedRequiredFieldNoDefault { ty, .. } => ty.clear_iteratively(),
                        BreakingDelta::IncompatibleTypeChange { old_ty, new_ty, .. } => {
                            old_ty.clear_iteratively();
                            new_ty.clear_iteratively();
                        }
                        BreakingDelta::NarrowingConversion { .. }
                        | BreakingDelta::RemovedEnumVariant { .. }
                        | BreakingDelta::AmbiguousRenameOrSplit { .. } => {}
                    }
                }
                &mut report.auto_ops
            }
        };
        // Use the vacated child vectors as back links. Only empty variant lists
        // reach ordinary drop, even when the allocator refused an earlier request.
        let mut parents = OwnVec::new_in(*ops.allocator());
        loop {
            if let Some(AutoOp::EnumPreserve { variant_ops, .. }) = ops.last_mut() {
                if !variant_ops.is_empty() {
                    core::mem::swap(variant_ops, &mut parents);
                    core::mem::swap(ops, &mut parents);
                    continue;
                }
            }
            if ops.is_empty() {
                let Some(AutoOp::EnumPreserve { variant_ops, .. }) = parents.last_mut() else {
                    return;
                };
                core::mem::swap(variant_ops, ops);
                core::mem::swap(ops, &mut parents);
            }
            drop(ops.pop());
        }
    }
}

/// Bounded progress caps for [`ReloadHost`] (rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReloadLimits {
    /// Maximum application events buffered while quiescing/migrating (`EventQueueFull` past it).
    pub max_queued_events: usize,
    /// Maximum monotonic nanoseconds to wait for in-flight turns to drain before aborting reload.
    pub quiesce_timeout_ns: u64,
    /// Maximum canonical CBOR snapshot byte size permitted across a reload swap.
    pub max_snapshot_bytes: usize,
    /// Maximum iterative schema walk steps permitted.
    pub max_schema_walk: usize,
}

impl ReloadLimits {
    /// Shipped defaults: 4,096 queued events, 250 ms quiesce timeout, 64 MiB snapshot cap.
    pub const SHIPPED: Self = Self {
        max_queued_events: 4096,
        quiesce_timeout_ns: 250_000_000,
        max_snapshot_bytes: 64 << 20,
        max_schema_walk: MAX_SCHEMA_WALK,
    };
}

/// Linear permit proving an active application turn is executing on `generation`.
///
/// Compact, `#[blaze::handle]`, `#[blaze::linear]`, NO `Drop`, NO `Copy`, NO `Clone`: must be
/// returned to the issuing [`ReloadHost`] in [`ReloadEvent::TurnFinished`]. A different host
/// returns it intact in [`ReloadError::RejectedTurn`].
#[blaze::handle]
#[blaze::linear]
pub struct TurnPermit<A: Allocator> {
    owner: Arc<(), A>,
    generation: u64,
    turn_id: u64,
}

impl<A: Allocator> fmt::Debug for TurnPermit<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurnPermit")
            .field("generation", &self.generation)
            .field("turn_id", &self.turn_id)
            .finish()
    }
}

impl<A: Allocator> PartialEq for TurnPermit<A> {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.owner, &other.owner)
            && self.generation == other.generation
            && self.turn_id == other.turn_id
    }
}

impl<A: Allocator> Eq for TurnPermit<A> {}

impl<A: Allocator> TurnPermit<A> {
    #[inline]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    #[inline]
    pub const fn turn_id(&self) -> u64 {
        self.turn_id
    }

    /// Consume this permit upon clean turn completion, yielding a [`FinishedTurn`] proof.
    #[blaze::consumes]
    #[inline]
    pub(crate) fn finish(self) -> FinishedTurn {
        FinishedTurn { generation: self.generation, turn_id: self.turn_id }
    }
}

/// Proof that a linear [`TurnPermit`] completed cleanly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FinishedTurn {
    pub generation: u64,
    pub turn_id: u64,
}

/// Linear token representing a staged dual-version JIT transaction (`blaze_launch::Launch::stage`).
///
/// Compact, `#[blaze::handle]`, `#[blaze::linear]`, NO `Drop`, NO `Copy`, NO `Clone`: the driver
/// must consume it via [`StagedJitToken::commit`] (`blaze_launch::Write::Commit`) on
/// [`ReloadEffect::CommitSwap`], or [`StagedJitToken::abort`] (`blaze_launch::Launch::abort`) on
/// [`ReloadEffect::Rollback`].
#[blaze::handle]
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct StagedJitToken {
    txn_id: u64,
    target: CommittedGen,
}

impl StagedJitToken {
    #[inline]
    pub const fn txn_id(&self) -> u64 {
        self.txn_id
    }

    #[inline]
    pub const fn target(&self) -> CommittedGen {
        self.target
    }

    /// Consume this token when atomically committing the staged dual-version JIT edit.
    #[blaze::consumes]
    #[inline]
    pub fn commit(self) -> (u64, CommittedGen) {
        (self.txn_id, self.target)
    }

    /// Consume this token when aborting the staged dual-version JIT edit (rollback).
    #[blaze::consumes]
    #[inline]
    pub fn abort(self) -> u64 {
        self.txn_id
    }
}

/// Public snapshot of [`ReloadHost`]'s current lifecycle phase.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReloadPhase {
    Running {
        generation: u64,
        schema: SchemaHash,
        in_flight: u32,
    },
    ReloadPending {
        generation: u64,
        target: CommittedGen,
        target_schema: SchemaHash,
    },
    Quiescing {
        generation: u64,
        target: CommittedGen,
        txn_id: u64,
        in_flight: u32,
        queued_events: u32,
    },
    Migrating {
        generation: u64,
        target: CommittedGen,
        txn_id: u64,
    },
}

/// A refused completion returns its linear permit for retry on the issuing host.
pub enum ReloadError<A: Allocator> {
    State(StateError),
    RejectedTurn(TurnPermit<A>),
}

impl<A: Allocator> fmt::Debug for ReloadError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::State(err) => fmt::Debug::fmt(err, f),
            Self::RejectedTurn(permit) => f.debug_tuple("RejectedTurn").field(permit).finish(),
        }
    }
}

impl<A: Allocator> From<StateError> for ReloadError<A> {
    fn from(error: StateError) -> Self {
        Self::State(error)
    }
}

impl<A: Allocator> From<blaze_own::AllocFailure> for ReloadError<A> {
    fn from(error: blaze_own::AllocFailure) -> Self {
        Self::State(StateError::Alloc(error))
    }
}

/// Incoming events fed to [`ReloadHost::step`].
pub enum ReloadEvent<E, A: Allocator> {
    /// Incoming application event: admitted immediately in `Running`/`ReloadPending`, buffered
    /// in FIFO order during `Quiescing`/`Migrating`.
    AppEvent(E),
    /// An in-flight turn finished cleanly, returning its linear [`TurnPermit`].
    TurnFinished { permit: TurnPermit<A> },
    /// Read-only notification that `vfs.bgws` flipped to a new committed Git generation.
    VfsFlipped {
        target: CommittedGen,
        new_schema: SchemaDesc<A>,
        plan: MigrationPlan<A>,
        /// Optional pre-verified synthesized migration code digest produced by `VfsTxGate`.
        synthesized_code: Option<ContentId>,
    },
    /// `blaze_launch::Launch::stage(together: true)` succeeded for `target`.
    /// The driver must not reuse an ID while a result from its previous attempt can still arrive.
    JitStaged { txn_id: u64 },
    /// `blaze_launch::Launch::stage` failed before entering quiescence.
    JitStageFailed { reason: StateError },
    /// Driver finished snapshotting V1, running auto/synthesized migration, and verifying V2.
    /// Echo the transaction from `ExecuteMigration` on both success and failure.
    MigrationDone { txn_id: u64, result: Result<StateSnapshot<A>, StateError> },
    /// Explicit monotonic clock tick (never ambient) enforcing `quiesce_timeout_ns`.
    Tick { now_ns: u64 },
}

impl<E: fmt::Debug, A: Allocator> fmt::Debug for ReloadEvent<E, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReloadEvent::AppEvent(ev) => f.debug_tuple("AppEvent").field(ev).finish(),
            ReloadEvent::TurnFinished { permit } => {
                f.debug_struct("TurnFinished").field("permit", permit).finish()
            }
            ReloadEvent::VfsFlipped { target, new_schema, synthesized_code, .. } => f
                .debug_struct("VfsFlipped")
                .field("target", target)
                .field("new_schema", &new_schema.hash)
                .field("synthesized_code", synthesized_code)
                .finish(),
            ReloadEvent::JitStaged { txn_id } => {
                f.debug_struct("JitStaged").field("txn_id", txn_id).finish()
            }
            ReloadEvent::JitStageFailed { reason } => {
                f.debug_struct("JitStageFailed").field("reason", reason).finish()
            }
            ReloadEvent::MigrationDone { txn_id, result } => f
                .debug_struct("MigrationDone")
                .field("txn_id", txn_id)
                .field("result", result)
                .finish(),
            ReloadEvent::Tick { now_ns } => {
                f.debug_struct("Tick").field("now_ns", now_ns).finish()
            }
        }
    }
}

/// Sans-IO effects emitted by [`ReloadHost`] to the `blaze run --live` driver.
///
/// Strictly read-only with respect to `.bgit` / `vfs.bgws` (zero commit/write effects).
pub enum ReloadEffect<E, A: Allocator> {
    /// Execute one application turn on the active generation, tracked by linear [`TurnPermit`].
    RunTurn { permit: TurnPermit<A>, event: E },
    /// Stage dual-version JIT code via `blaze_launch::Launch::stage(together: true)`.
    StageJit { target: CommittedGen, synthesized_code: Option<ContentId> },
    /// Quiescence reached (`in_flight == 0`): snapshot live V1 state & execute migration plan.
    ExecuteMigration {
        from: CommittedGen,
        target: CommittedGen,
        txn_id: u64,
        plan: MigrationPlan<A>,
    },
    /// Atomically commit dual-version JIT gate (`blaze_launch::Write::Commit`) and install V2
    /// state root stamped with real Git commit provenance `new_committed`.
    CommitSwap {
        token: StagedJitToken,
        new_committed: CommittedGen,
        v2_snapshot: StateSnapshot<A>,
    },
    /// Rollback: abort staged JIT (`blaze_launch::Launch::abort` when `token.is_some()`), keep
    /// V1 state & code untouched, and report `reason`.
    Rollback {
        token: Option<StagedJitToken>,
        kept: CommittedGen,
        reason: StateError,
    },
}

impl<E, A: Allocator> ReloadEffect<E, A> {
    /// Explicitly consume and discard any linear handle ([`TurnPermit`] or [`StagedJitToken`])
    /// carried by this effect (e.g. on allocation refusal or test teardown).
    #[blaze::consumes]
    pub fn discard(self) {
        match self {
            ReloadEffect::RunTurn { permit, .. } => {
                let _ = permit.finish();
            }
            ReloadEffect::CommitSwap { token, .. } => {
                let _ = token.abort();
            }
            ReloadEffect::Rollback { token, .. } => {
                if let Some(tok) = token {
                    let _ = tok.abort();
                }
            }
            ReloadEffect::StageJit { .. } | ReloadEffect::ExecuteMigration { .. } => {}
        }
    }
}

fn push_effect<E, A: Allocator>(
    out: &mut OwnVec<ReloadEffect<E, A>, A>,
    #[blaze::consumes] effect: ReloadEffect<E, A>,
) -> Result<(), StateError> {
    match out.try_push(effect) {
        Ok(()) => Ok(()),
        Err(refused) => {
            let why = refused.why;
            refused.value.discard();
            Err(StateError::Alloc(why))
        }
    }
}

impl<E: fmt::Debug, A: Allocator> fmt::Debug for ReloadEffect<E, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReloadEffect::RunTurn { permit, event } => {
                f.debug_struct("RunTurn").field("permit", permit).field("event", event).finish()
            }
            ReloadEffect::StageJit { target, synthesized_code } => f
                .debug_struct("StageJit")
                .field("target", target)
                .field("synthesized_code", synthesized_code)
                .finish(),
            ReloadEffect::ExecuteMigration { from, target, txn_id, .. } => f
                .debug_struct("ExecuteMigration")
                .field("from", from)
                .field("target", target)
                .field("txn_id", txn_id)
                .finish(),
            ReloadEffect::CommitSwap { token, new_committed, v2_snapshot } => f
                .debug_struct("CommitSwap")
                .field("token", token)
                .field("new_committed", new_committed)
                .field("v2_snapshot", v2_snapshot)
                .finish(),
            ReloadEffect::Rollback { token, kept, reason } => f
                .debug_struct("Rollback")
                .field("token", token)
                .field("kept", kept)
                .field("reason", reason)
                .finish(),
        }
    }
}

/// Batch of [`ReloadEffect`]s emitted by one [`ReloadHost`] transition, implementing
/// [`blaze_machine::Request`] for direct [`DoWorkflow`] / `Machine` composition.
pub struct ReloadBatch<E, A: Allocator> {
    pub effects: OwnVec<ReloadEffect<E, A>, A>,
}

impl<E, A: Allocator> Request for ReloadBatch<E, A> {
    type Answer<'s> = ReloadEvent<E, A>;
}

enum HostState<A: Allocator> {
    Running,
    ReloadPending {
        target: CommittedGen,
        target_schema: SchemaHash,
        plan: MigrationPlan<A>,
    },
    Quiescing {
        target: CommittedGen,
        target_schema: SchemaHash,
        txn_id: u64,
        plan: MigrationPlan<A>,
        started_ns: Option<u64>,
    },
    Migrating {
        target: CommittedGen,
        target_schema: SchemaHash,
        txn_id: u64,
    },
}

/// Sans-IO quiescent turn-boundary hot-reload host (`blaze run --vfs repo.bgit [--live]`).
pub struct ReloadHost<E, A: Allocator + Copy> {
    current: CommittedGen,
    current_schema: SchemaHash,
    limits: ReloadLimits,
    in_flight: u32,
    next_turn_id: u64,
    last_now_ns: u64,
    state: HostState<A>,
    owner: Option<Arc<(), A>>,
    queued: VecDeque<(E, Arc<(), A>)>,
    // Reserve both post-stage batches before handing the transaction to the driver.
    migration: OwnVec<ReloadEffect<E, A>, A>,
    completion: OwnVec<ReloadEffect<E, A>, A>,
    alloc: A,
}

impl<E, A: Allocator + Copy> Drop for ReloadHost<E, A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        replace_linear(&mut self.queued, VecDeque::new()).drop_with(storage.handle());
    }
}

impl<E, A: Allocator + Copy> ReloadHost<E, A> {
    /// Initialize a read-only [`ReloadHost`] pinned to initial committed generation `initial`
    /// and its verified [`SchemaHash`].
    pub fn new(
        initial: CommittedGen,
        initial_schema: SchemaHash,
        limits: ReloadLimits,
        alloc: A,
    ) -> Self {
        Self {
            current: initial,
            current_schema: initial_schema,
            limits,
            in_flight: 0,
            next_turn_id: 1,
            last_now_ns: 0,
            state: HostState::Running,
            owner: None,
            queued: VecDeque::new(),
            migration: OwnVec::new_in(alloc),
            completion: OwnVec::new_in(alloc),
            alloc,
        }
    }

    #[inline]
    pub const fn current(&self) -> CommittedGen {
        self.current
    }

    #[inline]
    pub const fn current_schema(&self) -> SchemaHash {
        self.current_schema
    }

    #[inline]
    pub const fn in_flight(&self) -> u32 {
        self.in_flight
    }

    #[inline]
    pub fn queued_len(&self) -> usize {
        self.queued.len()
    }

    #[inline]
    pub const fn limits(&self) -> ReloadLimits {
        self.limits
    }

    /// Snapshot of the current lifecycle phase.
    pub fn phase(&self) -> ReloadPhase {
        match &self.state {
            HostState::Running => ReloadPhase::Running {
                generation: self.current.generation,
                schema: self.current_schema,
                in_flight: self.in_flight,
            },
            HostState::ReloadPending { target, target_schema, .. } => ReloadPhase::ReloadPending {
                generation: self.current.generation,
                target: *target,
                target_schema: *target_schema,
            },
            HostState::Quiescing { target, txn_id, .. } => ReloadPhase::Quiescing {
                generation: self.current.generation,
                target: *target,
                txn_id: *txn_id,
                in_flight: self.in_flight,
                queued_events: u32::try_from(self.queued.len()).unwrap_or(u32::MAX),
            },
            HostState::Migrating { target, txn_id, .. } => ReloadPhase::Migrating {
                generation: self.current.generation,
                target: *target,
                txn_id: *txn_id,
            },
        }
    }

    fn check_turn_capacity(&self, count: usize) -> Result<(), StateError> {
        let Ok(count) = u32::try_from(count) else {
            return Err(StateError::invariant("turn batch exceeds u32"));
        };
        if self.in_flight.checked_add(count).is_none()
            || self.next_turn_id.checked_add(u64::from(count)).is_none()
        {
            return Err(StateError::invariant("reload turn counter exhausted"));
        }
        Ok(())
    }

    // Generations and turn numbers can coincide on independent hosts. Allocate
    // identity on first admission, before either queuing or starting the turn.
    fn turn_owner(&mut self) -> Result<Arc<(), A>, StateError>
    where
        Arc<(), A>: Clone,
    {
        if let Some(owner) = &self.owner {
            return Ok(Arc::clone(owner));
        }
        let owner = Arc::try_new_in((), self.alloc).map_err(|r| StateError::Alloc(r.why))?;
        self.owner = Some(Arc::clone(&owner));
        Ok(owner)
    }

    fn issue_turn(&mut self, event: E, owner: Arc<(), A>) -> ReloadEffect<E, A> {
        let turn_id = self.next_turn_id;
        self.next_turn_id += 1;
        self.in_flight += 1;
        ReloadEffect::RunTurn {
            permit: TurnPermit { owner, generation: self.current.generation, turn_id },
            event,
        }
    }

    fn drain_queued_turns(
        &mut self,
        out: &mut OwnVec<ReloadEffect<E, A>, A>,
        drop_one_bug: bool,
    ) -> Result<(), StateError> {
        if drop_one_bug {
            // Planted bug: silently drop one queued event during reload drain!
            let _ = self.queued.pop_front();
        }
        while let Some((ev, owner)) = self.queued.pop_front() {
            let effect = self.issue_turn(ev, owner);
            push_effect(out, effect)?;
        }
        Ok(())
    }

    /// Advance the sans-IO hot-reload host by one event, returning all effects to execute in order.
    pub fn step(
        &mut self,
        event: ReloadEvent<E, A>,
    ) -> Result<OwnVec<ReloadEffect<E, A>, A>, ReloadError<A>>
    where
        Arc<(), A>: Clone,
    {
        self.step_planted(event, NoPlant)
    }

    /// [`Self::step`] with a planted-bug control seam (rule 43 `dst-not-review`).
    pub fn step_planted(
        &mut self,
        event: ReloadEvent<E, A>,
        plant: impl Planted<StatePlant>,
    ) -> Result<OwnVec<ReloadEffect<E, A>, A>, ReloadError<A>>
    where
        Arc<(), A>: Clone,
    {
        let mut out: OwnVec<ReloadEffect<E, A>, A> = OwnVec::new_in(self.alloc);

        match event {
            ReloadEvent::AppEvent(ev) => match &self.state {
                HostState::Running | HostState::ReloadPending { .. } => {
                    self.check_turn_capacity(1)?;
                    out.try_reserve(1)?;
                    let owner = self.turn_owner()?;
                    let eff = self.issue_turn(ev, owner);
                    push_effect(&mut out, eff)?;
                }
                HostState::Quiescing { .. } | HostState::Migrating { .. } => {
                    if self.queued.len() >= self.limits.max_queued_events {
                        return Err(ReloadError::State(StateError::EventQueueFull {
                            limit: self.limits.max_queued_events,
                        }));
                    }
                    // A timeout can resume every queued turn alongside all active turns.
                    let pending = self.queued.len() + 1;
                    self.check_turn_capacity(pending)?;
                    let batch = pending.checked_add(1)
                        .ok_or_else(|| StateError::invariant("reload batch too large"))?;
                    self.completion.try_reserve(batch)?;
                    let owner = self.turn_owner()?;
                    let storage = Erased::new(self.alloc);
                    with alloc = storage.handle() { self.queued.try_push_back((ev, owner)) }
                        .map_err(|r| StateError::Alloc(r.why))?;
                }
            },
            ReloadEvent::TurnFinished { permit } => {
                let local = self.owner.as_ref().is_some_and(|o| Arc::ptr_eq(o, &permit.owner));
                if !local || permit.generation != self.current.generation || self.in_flight == 0 {
                    return Err(ReloadError::RejectedTurn(permit));
                }
                let _ = permit.finish();
                self.in_flight -= 1;

                if self.in_flight == 0 && matches!(self.state, HostState::Quiescing { .. }) {
                    let prev = core::mem::replace(&mut self.state, HostState::Running);
                    if let HostState::Quiescing { target, target_schema, txn_id, plan, .. } = prev {
                        core::mem::swap(&mut out, &mut self.migration);
                        self.state = HostState::Migrating { target, target_schema, txn_id };
                        push_effect(
                            &mut out,
                            ReloadEffect::ExecuteMigration {
                                from: self.current,
                                target,
                                txn_id,
                                plan,
                            },
                        )?;
                    }
                }
            }
            ReloadEvent::VfsFlipped { target, new_schema, plan, synthesized_code } => {
                let new_schema = ReceivedSchema(new_schema);
                let mut received = ReceivedPlan(plan);
                if !matches!(self.state, HostState::Running) {
                    return Err(ReloadError::State(StateError::invalid_phase(
                        "cannot start reload while another reload is in progress",
                    )));
                }
                if !target.has_real_commit() {
                    return Err(ReloadError::State(StateError::invalid_provenance(
                        "observed VFS generation lacks real Git commit provenance",
                    )));
                }
                if target.generation <= self.current.generation
                    && !plant.has(StatePlant::IgnoreStaleVfsGeneration)
                {
                    return Err(ReloadError::State(StateError::StaleGeneration {
                        current: self.current.generation,
                        observed: target.generation,
                    }));
                }
                let limit = self.limits.max_schema_walk.min(MAX_SCHEMA_WALK);
                new_schema.0.verify_hash_with_limit(self.alloc, limit)?;
                let (from, to) = match &received.0 {
                    MigrationPlan::Trivial { schema_hash } => (*schema_hash, *schema_hash),
                    MigrationPlan::AutoMigratable(auto) => {
                        if auto.ops.len() > limit {
                            return Err(StateError::WalkLimitExceeded { limit }.into());
                        }
                        auto.verify(self.alloc)?;
                        (auto.from_hash, auto.to_hash)
                    }
                    MigrationPlan::NeedsSynthesizedMigration { report, prompt_spec } => {
                        if synthesized_code.map_or(true, |id| id == ContentId::default())
                            || prompt_spec.from_schema.hash != report.from_hash
                            || prompt_spec.to_schema.hash != report.to_hash
                        {
                            return Err(ReloadError::State(StateError::invariant(
                                "unverified synthesized migration",
                            )));
                        }
                        prompt_spec.from_schema.verify_hash_with_limit(self.alloc, limit)?;
                        prompt_spec.to_schema.verify_hash_with_limit(self.alloc, limit)?;
                        if report.auto_ops.len() > limit
                            || report.breaking.len() > limit
                            || prompt_spec.breaking.len() > limit
                        {
                            return Err(StateError::WalkLimitExceeded { limit }.into());
                        }
                        for op in report.auto_ops.as_slice() {
                            if let AutoOp::EnumPreserve { path, variant_ops } = op {
                                if !variant_ops.is_empty() {
                                    return Err(StateError::migration_failed(
                                        path.as_str(), "missing variant selector",
                                    ).into());
                                }
                            }
                        }
                        let report_limit = |err| {
                            if matches!(err, StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK }) {
                                StateError::WalkLimitExceeded { limit }
                            } else {
                                err
                            }
                        };
                        for deltas in [&report.breaking, &prompt_spec.breaking] {
                            // Each side may independently use the full schema budget.
                            let mut from_steps = MAX_SCHEMA_WALK - limit;
                            let mut to_steps = MAX_SCHEMA_WALK - limit;
                            for delta in deltas.as_slice() {
                                match delta {
                                    BreakingDelta::AddedRequiredFieldNoDefault { ty, .. } => {
                                        compute_type_hash(ty, &mut to_steps, self.alloc)
                                            .map_err(report_limit)?;
                                    }
                                    BreakingDelta::IncompatibleTypeChange { old_ty, new_ty, .. } => {
                                        compute_type_hash(old_ty, &mut from_steps, self.alloc)
                                            .map_err(report_limit)?;
                                        compute_type_hash(new_ty, &mut to_steps, self.alloc)
                                            .map_err(report_limit)?;
                                    }
                                    BreakingDelta::NarrowingConversion { .. }
                                    | BreakingDelta::RemovedEnumVariant { .. }
                                    | BreakingDelta::AmbiguousRenameOrSplit { .. } => {}
                                }
                            }
                        }
                        // Compare only after bounding both descriptor walks above.
                        if prompt_spec.auto_ops_count != report.auto_ops.len()
                            || prompt_spec.breaking.as_slice() != report.breaking.as_slice()
                        {
                            return Err(StateError::invariant(
                                "migration prompt disagrees with schema diff",
                            ).into());
                        }
                        (report.from_hash, report.to_hash)
                    }
                };
                if from != self.current_schema {
                    return Err(ReloadError::State(StateError::SchemaMismatch {
                        found: from,
                        wanted: self.current_schema,
                    }));
                }
                if to != new_schema.0.hash {
                    return Err(ReloadError::State(StateError::SchemaMismatch {
                        found: to,
                        wanted: new_schema.0.hash,
                    }));
                }
                self.migration.try_reserve(1)?;
                self.completion.try_reserve(1)?;
                push_effect(&mut out, ReloadEffect::StageJit { target, synthesized_code })?;
                self.state = HostState::ReloadPending {
                    target,
                    target_schema: to,
                    plan: core::mem::replace(
                        &mut received.0, MigrationPlan::Trivial { schema_hash: to },
                    ),
                };
            }
            ReloadEvent::JitStaged { txn_id } => {
                if !matches!(self.state, HostState::ReloadPending { .. }) {
                    return Err(ReloadError::State(StateError::invalid_phase(
                        "JitStaged requires ReloadPending phase",
                    )));
                }
                let prev = core::mem::replace(&mut self.state, HostState::Running);
                let HostState::ReloadPending { target, target_schema, plan } = prev else {
                    return Err(StateError::invalid_phase("expected ReloadPending").into());
                };
                let enter_migrating_now =
                    self.in_flight == 0 || plant.has(StatePlant::SwapBeforeQuiesce);
                if enter_migrating_now {
                    core::mem::swap(&mut out, &mut self.migration);
                    self.state = HostState::Migrating { target, target_schema, txn_id };
                    push_effect(
                        &mut out,
                        ReloadEffect::ExecuteMigration {
                            from: self.current,
                            target,
                            txn_id,
                            plan,
                        },
                    )?;
                } else {
                    self.state = HostState::Quiescing {
                        target,
                        target_schema,
                        txn_id,
                        plan,
                        started_ns: Some(self.last_now_ns),
                    };
                }
            }
            ReloadEvent::JitStageFailed { reason } => {
                if !matches!(self.state, HostState::ReloadPending { .. }) {
                    return Err(ReloadError::State(StateError::invalid_phase(
                        "JitStageFailed requires ReloadPending phase",
                    )));
                }
                core::mem::swap(&mut out, &mut self.completion);
                self.state = HostState::Running;
                push_effect(
                    &mut out,
                    ReloadEffect::Rollback { token: None, kept: self.current, reason },
                )?;
                self.drain_queued_turns(&mut out, false)?;
            }
            ReloadEvent::Tick { now_ns } => {
                if now_ns > self.last_now_ns {
                    self.last_now_ns = now_ns;
                }
                let timed_out = match &mut self.state {
                    HostState::Quiescing { started_ns, .. } => {
                        let start = *started_ns.get_or_insert(now_ns);
                        let elapsed = now_ns.saturating_sub(start);
                        if elapsed >= self.limits.quiesce_timeout_ns {
                            Some(elapsed)
                        } else {
                            None
                        }
                    }
                    HostState::Running
                    | HostState::ReloadPending { .. }
                    | HostState::Migrating { .. } => None,
                };
                if let Some(elapsed_ns) = timed_out {
                    core::mem::swap(&mut out, &mut self.completion);
                    let prev = core::mem::replace(&mut self.state, HostState::Running);
                    if let HostState::Quiescing { target, txn_id, .. } = prev {
                        let reason = StateError::QuiesceTimeout {
                            in_flight: self.in_flight,
                            elapsed_ns,
                            timeout_ns: self.limits.quiesce_timeout_ns,
                        };
                        push_effect(
                            &mut out,
                            ReloadEffect::Rollback {
                                token: Some(StagedJitToken { txn_id, target }),
                                kept: self.current,
                                reason,
                            },
                        )?;
                        self.drain_queued_turns(&mut out, false)?;
                    }
                }
            }
            ReloadEvent::MigrationDone { txn_id: completed, result } => {
                // Reject stale failures as well as successes before taking the staged edit.
                let HostState::Migrating { txn_id: active, .. } = &self.state else {
                    return Err(ReloadError::State(StateError::invalid_phase(
                        "MigrationDone requires Migrating phase",
                    )));
                };
                if completed != *active {
                    return Err(ReloadError::State(StateError::invalid_phase(
                        "MigrationDone transaction does not match active migration",
                    )));
                }
                let prev = core::mem::replace(&mut self.state, HostState::Running);
                let HostState::Migrating { target, target_schema, txn_id } = prev else {
                    return Err(StateError::invalid_phase("expected Migrating").into());
                };

                core::mem::swap(&mut out, &mut self.completion);
                // Provenance is part of the hashed CBOR. Rebuild it before publishing
                // either state or code, routing every failure through the same rollback.
                let validated = result.and_then(|snap| {
                    let limit = self.limits.max_snapshot_bytes;
                    if snap.schema_hash != target_schema {
                        return Err(StateError::SchemaMismatch {
                            found: snap.schema_hash,
                            wanted: target_schema,
                        });
                    }
                    let limits = blaze_cbor::Limits {
                        most_bytes: limit,
                        ..blaze_cbor::Limits::SHIPPED
                    };
                    let env = decode_snapshot_envelope(
                        snap.cbor.as_slice(),
                        Some(snap.digest),
                        limits,
                        self.alloc,
                    )?;
                    if env.schema_hash != target_schema {
                        return Err(StateError::SchemaMismatch {
                            found: env.schema_hash,
                            wanted: target_schema,
                        });
                    }
                    if env.generation != snap.generation
                        || env.committed != snap.committed
                        || env.preserved_unknown != snap.preserved_unknown
                    {
                        return Err(StateError::invariant("migration snapshot metadata mismatch"));
                    }
                    let related = match env.committed {
                        Some(cg) => cg == self.current || cg == target,
                        None => {
                            env.generation == self.current.generation
                                || env.generation == target.generation
                        }
                    };
                    if !related {
                        return Err(StateError::invalid_provenance("unrelated migration snapshot"));
                    }
                    encode_snapshot_envelope(
                        target_schema,
                        target.generation,
                        Some(target),
                        env.value,
                        &env.preserved_unknown,
                        limits,
                        self.alloc,
                    )
                });

                match validated {
                    Ok(mut v2_snapshot) => {
                        let committed_stamp = if plant.has(StatePlant::SkipCommitProvenance) {
                            // Planted bug: fails to advance real Git commit provenance!
                            CommittedGen {
                                generation: target.generation,
                                commit_b3: ContentId::default(),
                                commit_oid: [0u8; 20],
                                work_tree_b3: target.work_tree_b3,
                            }
                        } else {
                            target
                        };

                        if committed_stamp != target {
                            v2_snapshot.committed = Some(committed_stamp);
                        }

                        self.current = committed_stamp;
                        self.current_schema = target_schema;

                        push_effect(
                            &mut out,
                            ReloadEffect::CommitSwap {
                                token: StagedJitToken { txn_id, target: committed_stamp },
                                new_committed: committed_stamp,
                                v2_snapshot,
                            },
                        )?;

                        self.drain_queued_turns(
                            &mut out,
                            plant.has(StatePlant::DropQueuedEventOnReload),
                        )?;
                    }
                    Err(reason) => {
                        if plant.has(StatePlant::SkipRollbackOnMigrateErr) {
                            // Planted bug: commits swap & advances generation despite migration error!
                            self.current = target;
                            self.current_schema = target_schema;
                            let bogus_snap = StateSnapshot {
                                committed: Some(target),
                                schema_hash: target_schema,
                                generation: target.generation,
                                cbor: OwnVec::new_in(self.alloc),
                                digest: ContentId::default(),
                                preserved_unknown: Map::new_in(self.alloc),
                            };
                            push_effect(
                                &mut out,
                                ReloadEffect::CommitSwap {
                                    token: StagedJitToken { txn_id, target },
                                    new_committed: target,
                                    v2_snapshot: bogus_snap,
                                },
                            )?;
                            self.drain_queued_turns(&mut out, false)?;
                        } else {
                            // Clean atomic rollback: abort staged JIT, keep V1 untouched, drain events on V1.
                            push_effect(
                                &mut out,
                                ReloadEffect::Rollback {
                                    token: Some(StagedJitToken { txn_id, target }),
                                    kept: self.current,
                                    reason,
                                },
                            )?;
                            self.drain_queued_turns(&mut out, false)?;
                        }
                    }
                }
            }
        }

        Ok(out)
    }
}

impl<E, A: Allocator + Copy> DoWorkflow for ReloadHost<E, A>
where
    Arc<(), A>: Clone,
{
    type Req = ReloadBatch<E, A>;
    type Out = Result<CommittedGen, ReloadError<A>>;

    fn step(
        &mut self,
        answer: Option<ReloadEvent<E, A>>,
        _cx: &mut (),
    ) -> DoStep<Self::Req, Self::Out> {
        let Some(event) = answer else {
            // Initial yield: empty effect batch waiting for the first incoming ReloadEvent.
            return DoStep::Ask {
                request: ReloadBatch { effects: OwnVec::new_in(self.alloc) },
                point: 0,
            };
        };
        match ReloadHost::step(self, event) {
            Ok(effects) => {
                let point = match &self.state {
                    HostState::Running => 1,
                    HostState::ReloadPending { .. } => 2,
                    HostState::Quiescing { .. } => 3,
                    HostState::Migrating { .. } => 4,
                };
                DoStep::Ask { request: ReloadBatch { effects }, point }
            }
            Err(err) => DoStep::Done(Err(err)),
        }
    }
}
