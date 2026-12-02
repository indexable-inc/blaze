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
use blaze_own::{Vec as OwnVec, VecDeque};

use crate::StateError;
use crate::diff::{MAX_SCHEMA_WALK, MigrationPlan};
use crate::plant::StatePlant;
use crate::root::StateSnapshot;
use crate::schema::SchemaDesc;
use crate::vfs_tx::CommittedGen;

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
/// returned to [`ReloadHost`] in [`ReloadEvent::TurnFinished`] (or explicitly consumed via
/// [`TurnPermit::finish`]).
#[blaze::handle]
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct TurnPermit {
    generation: u64,
    turn_id: u64,
}

impl TurnPermit {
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
    pub fn finish(self) -> FinishedTurn {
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

/// Incoming events fed to [`ReloadHost::step`].
pub enum ReloadEvent<E, A: Allocator> {
    /// Incoming application event: admitted immediately in `Running`/`ReloadPending`, buffered
    /// in FIFO order during `Quiescing`/`Migrating`.
    AppEvent(E),
    /// An in-flight turn finished cleanly, returning its linear [`TurnPermit`].
    TurnFinished { permit: TurnPermit },
    /// Read-only notification that `vfs.bgws` flipped to a new committed Git generation.
    VfsFlipped {
        target: CommittedGen,
        new_schema: SchemaDesc<A>,
        plan: MigrationPlan<A>,
        /// Optional pre-verified synthesized migration code digest produced by `VfsTxGate`.
        synthesized_code: Option<ContentId>,
    },
    /// `blaze_launch::Launch::stage(together: true)` succeeded for `target`.
    JitStaged { txn_id: u64 },
    /// `blaze_launch::Launch::stage` failed before entering quiescence.
    JitStageFailed { reason: StateError },
    /// Driver finished snapshotting V1, running auto/synthesized migration, and verifying V2.
    MigrationDone { result: Result<StateSnapshot<A>, StateError> },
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
            ReloadEvent::MigrationDone { result } => {
                f.debug_struct("MigrationDone").field("result", result).finish()
            }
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
    RunTurn { permit: TurnPermit, event: E },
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
        plan: Option<MigrationPlan<A>>,
    },
    Quiescing {
        target: CommittedGen,
        target_schema: SchemaHash,
        txn_id: u64,
        plan: Option<MigrationPlan<A>>,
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
    queued: VecDeque<E, A>,
    alloc: A,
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
            queued: VecDeque::new_in(alloc),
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

    fn issue_turn(&mut self, event: E) -> ReloadEffect<E, A> {
        let turn_id = self.next_turn_id;
        self.next_turn_id = self.next_turn_id.saturating_add(1);
        self.in_flight = self.in_flight.saturating_add(1);
        ReloadEffect::RunTurn {
            permit: TurnPermit { generation: self.current.generation, turn_id },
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
        while let Some(ev) = self.queued.pop_front() {
            let effect = self.issue_turn(ev);
            push_effect(out, effect)?;
        }
        Ok(())
    }

    /// Advance the sans-IO hot-reload host by one event, returning all effects to execute in order.
    pub fn step(
        &mut self,
        event: ReloadEvent<E, A>,
    ) -> Result<OwnVec<ReloadEffect<E, A>, A>, StateError> {
        self.step_planted(event, NoPlant)
    }

    /// [`Self::step`] with a planted-bug control seam (rule 43 `dst-not-review`).
    pub fn step_planted(
        &mut self,
        event: ReloadEvent<E, A>,
        plant: impl Planted<StatePlant>,
    ) -> Result<OwnVec<ReloadEffect<E, A>, A>, StateError> {
        let mut out: OwnVec<ReloadEffect<E, A>, A> = OwnVec::new_in(self.alloc);

        match event {
            ReloadEvent::AppEvent(ev) => match &self.state {
                HostState::Running | HostState::ReloadPending { .. } => {
                    let eff = self.issue_turn(ev);
                    push_effect(&mut out, eff)?;
                }
                HostState::Quiescing { .. } | HostState::Migrating { .. } => {
                    if self.queued.len() >= self.limits.max_queued_events {
                        return Err(StateError::EventQueueFull {
                            limit: self.limits.max_queued_events,
                        });
                    }
                    self.queued
                        .try_push_back(ev)
                        .map_err(|r| StateError::Alloc(r.why))?;
                }
            },
            ReloadEvent::TurnFinished { permit } => {
                let finished = permit.finish();
                if finished.generation != self.current.generation || self.in_flight == 0 {
                    return Err(StateError::invalid_phase(
                        "TurnFinished does not match active generation or in-flight count",
                    ));
                }
                self.in_flight -= 1;

                if self.in_flight == 0 && matches!(self.state, HostState::Quiescing { .. }) {
                    let prev = core::mem::replace(&mut self.state, HostState::Running);
                    if let HostState::Quiescing { target, target_schema, txn_id, plan, .. } = prev {
                        let Some(migration_plan) = plan else {
                            return Err(StateError::invalid_phase("missing migration plan"));
                        };
                        self.state = HostState::Migrating { target, target_schema, txn_id };
                        push_effect(
                            &mut out,
                            ReloadEffect::ExecuteMigration {
                                from: self.current,
                                target,
                                txn_id,
                                plan: migration_plan,
                            },
                        )?;
                    }
                }
            }
            ReloadEvent::VfsFlipped { target, new_schema, plan, synthesized_code } => {
                if !matches!(self.state, HostState::Running) {
                    return Err(StateError::invalid_phase(
                        "cannot start reload while another reload is in progress",
                    ));
                }
                if !target.has_real_commit() {
                    return Err(StateError::invalid_provenance(
                        "observed VFS generation lacks real Git commit provenance",
                    ));
                }
                if target.generation <= self.current.generation
                    && !plant.has(StatePlant::IgnoreStaleVfsGeneration)
                {
                    return Err(StateError::StaleGeneration {
                        current: self.current.generation,
                        observed: target.generation,
                    });
                }
                self.state = HostState::ReloadPending {
                    target,
                    target_schema: new_schema.hash,
                    plan: Some(plan),
                };
                push_effect(&mut out, ReloadEffect::StageJit { target, synthesized_code })?;
            }
            ReloadEvent::JitStaged { txn_id } => {
                if !matches!(self.state, HostState::ReloadPending { .. }) {
                    return Err(StateError::invalid_phase("JitStaged requires ReloadPending phase"));
                }
                let prev = core::mem::replace(&mut self.state, HostState::Running);
                let HostState::ReloadPending { target, target_schema, plan } = prev else {
                    return Err(StateError::invalid_phase("expected ReloadPending"));
                };
                let enter_migrating_now =
                    self.in_flight == 0 || plant.has(StatePlant::SwapBeforeQuiesce);
                if enter_migrating_now {
                    let Some(migration_plan) = plan else {
                        return Err(StateError::invalid_phase("missing migration plan"));
                    };
                    self.state = HostState::Migrating { target, target_schema, txn_id };
                    push_effect(
                        &mut out,
                        ReloadEffect::ExecuteMigration {
                            from: self.current,
                            target,
                            txn_id,
                            plan: migration_plan,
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
                    return Err(StateError::invalid_phase(
                        "JitStageFailed requires ReloadPending phase",
                    ));
                }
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
            ReloadEvent::MigrationDone { result } => {
                if !matches!(self.state, HostState::Migrating { .. }) {
                    return Err(StateError::invalid_phase("MigrationDone requires Migrating phase"));
                }
                let prev = core::mem::replace(&mut self.state, HostState::Running);
                let HostState::Migrating { target, target_schema, txn_id } = prev else {
                    return Err(StateError::invalid_phase("expected Migrating"));
                };

                // Validate result + snapshot size + schema hash match.
                let validated = match result {
                    Ok(snap) => {
                        if snap.cbor.len() > self.limits.max_snapshot_bytes {
                            Err(StateError::SnapshotTooLarge {
                                len: snap.cbor.len(),
                                limit: self.limits.max_snapshot_bytes,
                            })
                        } else if snap.schema_hash != target_schema {
                            Err(StateError::SchemaMismatch {
                                found: snap.schema_hash,
                                wanted: target_schema,
                            })
                        } else {
                            Ok(snap)
                        }
                    }
                    Err(e) => Err(e),
                };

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

                        v2_snapshot.generation = committed_stamp.generation;
                        v2_snapshot.committed = Some(committed_stamp);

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

impl<E, A: Allocator + Copy> DoWorkflow for ReloadHost<E, A> {
    type Req = ReloadBatch<E, A>;
    type Out = Result<CommittedGen, StateError>;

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
