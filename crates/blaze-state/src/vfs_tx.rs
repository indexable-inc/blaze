//! Producer-side commit-per-transaction VFS verification gate (`bgit tx commit --verify`).
//!
//! [`VfsTxGate`] is a pure `#![no_std]` `#![blaze::sans_io]` state machine (compatible with
//! [`blaze_machine::DoWorkflow`]) enforcing that:
//!
//! 1. **Every successful transaction produces a real Git commit** ([`CommittedGen`]: monotonic
//!    `generation`, `B3Commit` [`ContentId`], real SHA-1 `commit_oid`, and immutable
//!    `work_tree_b3`).
//! 2. [`VfsTxEffect::AtomicCommitAndFlipVfs`] is ONLY emitted after **both** `blaze check` AND
//!    schema diff + migration dry-run/verification succeed (never on failure!).
//! 3. A linear [`TxLease`] (`#[blaze::handle]`, `#[blaze::linear]`) is moved into either
//!    [`VfsTxEffect::AtomicCommitAndFlipVfs`] or [`VfsTxEffect::AbortTx`], preventing drivers from
//!    silently dropping an open transaction or committing and aborting the same lease.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_data::Value;
use blaze_format_core::SchemaHash;
use blaze_ids::ContentId;
use blaze_machine::{DoStep, DoWorkflow, Request};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Erased, cap};

use crate::StateError;
use crate::diff::{AutoPlan, MigrationPlan, diff_schemas};
use crate::migrate::build_migration_prompt_tab;
use crate::plant::StatePlant;
use crate::schema::SchemaDesc;

/// One committed `bgit tx commit` generation: corresponds 1-to-1 with a real Git commit
/// (`B3Commit` + SHA-1 `Oid`, unsquashed by default) in the DAG and its immutable
/// `work_tree_b3` snapshot.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CommittedGen {
    /// Monotonic `vfs.bgws` superblock generation (`1, 2, 3, ...`).
    pub generation: u64,
    /// Content-addressed `B3Commit` ID in `.bgit` (parented on `generation - 1`'s `commit_b3`).
    pub commit_b3: ContentId,
    /// Real Git SHA-1 commit OID (unsquashed by default; `bgit log` / `bgit squash` compatible).
    pub commit_oid: [u8; 20],
    /// Immutable `B3Tree` root of this commit's working tree.
    pub work_tree_b3: ContentId,
}

impl CommittedGen {
    /// Whether this generation carries non-zero Git commit and tree provenance.
    #[inline]
    pub fn has_real_commit(&self) -> bool {
        self.generation > 0
            && self.commit_b3 != ContentId::default()
            && self.commit_oid != [0u8; 20]
            && self.work_tree_b3 != ContentId::default()
    }
}

impl fmt::Display for CommittedGen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "gen={} commit={} oid={} tree={}",
            self.generation,
            self.commit_b3,
            blaze_hex::Hex(&self.commit_oid),
            self.work_tree_b3
        )
    }
}

/// Backwards-compatible alias for [`CommittedGen`].
pub type VfsGeneration = CommittedGen;

/// Linear handle proving a staged `bgit` VFS transaction must be either atomically committed
/// ([`TxLease::commit`]) or explicitly aborted ([`TxLease::abort`]).
///
/// Compact, `#[blaze::handle]`, `#[blaze::linear]`, NO `Drop`, NO `Copy`, NO `Clone`.
#[blaze::handle]
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct TxLease {
    tx_id: u64,
    expected_generation: u64,
    tx_root_b3: ContentId,
}

impl TxLease {
    #[inline]
    pub const fn tx_id(&self) -> u64 {
        self.tx_id
    }

    #[inline]
    pub const fn expected_generation(&self) -> u64 {
        self.expected_generation
    }

    #[inline]
    pub const fn tx_root_b3(&self) -> ContentId {
        self.tx_root_b3
    }

    /// Consume this lease when committing the real Git commit + superblock flip.
    #[blaze::consumes]
    #[inline]
    pub fn commit(self) -> (u64, u64, ContentId) {
        (self.tx_id, self.expected_generation, self.tx_root_b3)
    }

    /// Consume this lease when aborting/discarding the staged transaction.
    #[blaze::consumes]
    #[inline]
    pub fn abort(self) -> (u64, ContentId) {
        (self.tx_id, self.tx_root_b3)
    }
}

/// Current lifecycle phase of [`VfsTxGate`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VfsTxPhase {
    Staged,
    VerifyingCode,
    ExtractingSchema,
    CheckingMigration,
    AwaitingSynthesizedMigration,
    VerifyingSynthesizedMigration,
    CommittingSuperblock,
    Committed,
    RolledBack,
}

/// Sans-IO effects emitted by [`VfsTxGate`] to its `bgit` driver.
/// The driver owns any prompt or source buffer and must release it with the gate allocator.
pub enum VfsTxEffect<A: Allocator> {
    /// Run `blaze check` against the immutable staged tree `tx_root_b3`.
    RunBlazeCheck { tx_root_b3: ContentId },
    /// Extract the V2 [`SchemaDesc`] from `tx_root_b3`.
    ExtractStateSchema { tx_root_b3: ContentId },
    /// Dry-run `migrate_auto` on a cloned snapshot of live V1 state.
    DryRunAutoMigration { plan: AutoPlan<A> },
    /// Ask the agent/LLM to synthesize `fn migrate(V1) -> Result<V2, StateError>`.
    RequestLlmMigration { prompt_tab: cap::String, v1: SchemaHash, v2: SchemaHash },
    /// JIT-compile and verify synthesized migration source via `verify_synthesized_migration`.
    CompileAndVerifyMigration { source_rust: cap::String, v1: SchemaHash, v2: SchemaHash },
    /// Atomic producer commit: write real `B3Commit` + SHA-1 `Oid`, advance branch ref, and
    /// CAS-flip `vfs.bgws` superblock — ONLY emitted once BOTH `blaze check` AND migration
    /// verification succeed.
    AtomicCommitAndFlipVfs {
        lease: TxLease,
        parent_commit_b3: Option<ContentId>,
        parent_commit_oid: Option<[u8; 20]>,
        expected_generation: u64,
        next_generation: u64,
        work_tree_b3: ContentId,
        schema_hash: SchemaHash,
        plan_digest: ContentId,
    },
    /// Abort the staged transaction; NO Git commit is created and `vfs.bgws` stays untouched.
    AbortTx { lease: TxLease, tx_root_b3: ContentId, reason: StateError },
}

impl<A: Allocator> fmt::Debug for VfsTxEffect<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VfsTxEffect::RunBlazeCheck { tx_root_b3 } => {
                f.debug_struct("RunBlazeCheck").field("tx_root_b3", tx_root_b3).finish()
            }
            VfsTxEffect::ExtractStateSchema { tx_root_b3 } => {
                f.debug_struct("ExtractStateSchema").field("tx_root_b3", tx_root_b3).finish()
            }
            VfsTxEffect::DryRunAutoMigration { plan } => {
                f.debug_struct("DryRunAutoMigration").field("plan", plan).finish()
            }
            VfsTxEffect::RequestLlmMigration { v1, v2, .. } => {
                f.debug_struct("RequestLlmMigration").field("v1", v1).field("v2", v2).finish()
            }
            VfsTxEffect::CompileAndVerifyMigration { v1, v2, .. } => f
                .debug_struct("CompileAndVerifyMigration")
                .field("v1", v1)
                .field("v2", v2)
                .finish(),
            VfsTxEffect::AtomicCommitAndFlipVfs {
                lease,
                expected_generation,
                next_generation,
                work_tree_b3,
                schema_hash,
                plan_digest,
                ..
            } => f
                .debug_struct("AtomicCommitAndFlipVfs")
                .field("lease", lease)
                .field("expected_generation", expected_generation)
                .field("next_generation", next_generation)
                .field("work_tree_b3", work_tree_b3)
                .field("schema_hash", schema_hash)
                .field("plan_digest", plan_digest)
                .finish(),
            VfsTxEffect::AbortTx { lease, tx_root_b3, reason } => f
                .debug_struct("AbortTx")
                .field("lease", lease)
                .field("tx_root_b3", tx_root_b3)
                .field("reason", reason)
                .finish(),
        }
    }
}

/// Incoming driver completions delivered to [`VfsTxGate::step`].
pub enum VfsTxEvent<'s, A: Allocator> {
    /// Start verifying the staged transaction (`bgit tx commit --verify`).
    BeginVerify,
    /// Result of `blaze check` against `tx_root_b3`.
    BlazeCheckDone { result: Result<(), StateError> },
    /// Result of extracting the V2 [`SchemaDesc`] from `tx_root_b3`.
    SchemaExtracted { result: Result<SchemaDesc<A>, StateError> },
    /// Result of dry-running `migrate_auto` (returns verified V2 snapshot digest).
    AutoDryRunDone { result: Result<ContentId, StateError> },
    /// LLM returned synthesized Rust migration source code.
    SynthesizedSourceReady { source_rust: &'s str },
    /// Result of JIT-compiling and verifying synthesized migration (returns code/snapshot digest).
    SynthesizedVerifyDone { result: Result<ContentId, StateError> },
    /// Result of `bgit` writing the real Git commit + flipping `vfs.bgws`.
    CommitAndFlipDone { result: Result<CommittedGen, StateError> },
    /// External cancellation before commit.
    Cancel { reason: StateError },
}

impl<A: Allocator> fmt::Debug for VfsTxEvent<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VfsTxEvent::BeginVerify => f.write_str("BeginVerify"),
            VfsTxEvent::BlazeCheckDone { result } => {
                f.debug_struct("BlazeCheckDone").field("result", result).finish()
            }
            VfsTxEvent::SchemaExtracted { result } => {
                f.debug_struct("SchemaExtracted").field("result", result).finish()
            }
            VfsTxEvent::AutoDryRunDone { result } => {
                f.debug_struct("AutoDryRunDone").field("result", result).finish()
            }
            VfsTxEvent::SynthesizedSourceReady { source_rust } => f
                .debug_struct("SynthesizedSourceReady")
                .field("len", &source_rust.len())
                .finish(),
            VfsTxEvent::SynthesizedVerifyDone { result } => {
                f.debug_struct("SynthesizedVerifyDone").field("result", result).finish()
            }
            VfsTxEvent::CommitAndFlipDone { result } => {
                f.debug_struct("CommitAndFlipDone").field("result", result).finish()
            }
            VfsTxEvent::Cancel { reason } => {
                f.debug_struct("Cancel").field("reason", reason).finish()
            }
        }
    }
}

impl<A: Allocator> Request for VfsTxEffect<A> {
    type Answer<'s> = VfsTxEvent<'s, A>;
}

// Driver-provided schemas can be discarded before validation, including on a
// phase mismatch. Keep the drop guard private so SchemaDesc fields stay movable.
pub(crate) struct ReceivedSchema<A: Allocator + Copy>(pub(crate) SchemaDesc<A>);

impl<A: Allocator + Copy> Drop for ReceivedSchema<A> {
    fn drop(&mut self) {
        self.0.clear_iteratively();
    }
}

/// Sans-IO commit-per-transaction verification gate (`bgit tx commit --verify`).
pub struct VfsTxGate<A: Allocator + Copy> {
    tx_id: u64,
    base: Option<CommittedGen>,
    base_schema: ReceivedSchema<A>,
    live_sample: Value<A>,
    tx_root_b3: ContentId,
    max_sample_rows: usize,
    phase: VfsTxPhase,
    lease_outstanding: bool,
    code_checked: bool,
    migration_verified: bool,
    target_schema_hash: Option<SchemaHash>,
    plan_digest: Option<ContentId>,
    committed: Option<CommittedGen>,
    failure_reason: Option<StateError>,
    alloc: A,
}

impl<A: Allocator + Copy> VfsTxGate<A> {
    /// Create a new staged transaction gate over `base` (the current committed HEAD generation,
    /// or `None` for the initial root commit) and staged working-tree root `tx_root_b3`.
    pub fn new(
        tx_id: u64,
        base: Option<CommittedGen>,
        base_schema: SchemaDesc<A>,
        live_sample: Value<A>,
        tx_root_b3: ContentId,
        max_sample_rows: usize,
        alloc: A,
    ) -> Self {
        Self {
            tx_id,
            base,
            base_schema: ReceivedSchema(base_schema),
            live_sample,
            tx_root_b3,
            max_sample_rows,
            phase: VfsTxPhase::Staged,
            lease_outstanding: true,
            code_checked: false,
            migration_verified: false,
            target_schema_hash: None,
            plan_digest: None,
            committed: None,
            failure_reason: None,
            alloc,
        }
    }

    #[inline]
    pub const fn phase(&self) -> VfsTxPhase {
        self.phase
    }

    #[inline]
    pub const fn code_checked(&self) -> bool {
        self.code_checked
    }

    #[inline]
    pub const fn migration_verified(&self) -> bool {
        self.migration_verified
    }

    #[inline]
    pub const fn base(&self) -> Option<CommittedGen> {
        self.base
    }

    #[inline]
    pub const fn tx_root_b3(&self) -> ContentId {
        self.tx_root_b3
    }

    #[inline]
    pub const fn committed(&self) -> Option<CommittedGen> {
        self.committed
    }

    #[inline]
    pub const fn failure_reason(&self) -> Option<StateError> {
        self.failure_reason
    }

    #[inline]
    pub const fn expected_generation(&self) -> u64 {
        match self.base {
            Some(b) => b.generation,
            None => 0,
        }
    }

    #[inline]
    pub const fn next_generation(&self) -> u64 {
        self.expected_generation().saturating_add(1)
    }

    fn take_lease(&mut self) -> Result<TxLease, StateError> {
        if !self.lease_outstanding {
            return Err(StateError::invalid_phase("transaction lease was already consumed"));
        }
        self.lease_outstanding = false;
        Ok(TxLease {
            tx_id: self.tx_id,
            expected_generation: self.expected_generation(),
            tx_root_b3: self.tx_root_b3,
        })
    }

    fn emit_commit_effect(
        &mut self,
        schema_hash: SchemaHash,
        plan_digest: ContentId,
    ) -> Result<VfsTxEffect<A>, StateError> {
        let lease = self.take_lease()?;
        self.phase = VfsTxPhase::CommittingSuperblock;
        Ok(VfsTxEffect::AtomicCommitAndFlipVfs {
            lease,
            parent_commit_b3: self.base.map(|b| b.commit_b3),
            parent_commit_oid: self.base.map(|b| b.commit_oid),
            expected_generation: self.expected_generation(),
            next_generation: self.next_generation(),
            work_tree_b3: self.tx_root_b3,
            schema_hash,
            plan_digest,
        })
    }

    fn emit_abort_effect(&mut self, reason: StateError) -> Result<VfsTxEffect<A>, StateError> {
        let lease = self.take_lease()?;
        self.phase = VfsTxPhase::RolledBack;
        self.failure_reason = Some(reason);
        Ok(VfsTxEffect::AbortTx { lease, tx_root_b3: self.tx_root_b3, reason })
    }

    /// Advance the sans-IO transaction verification gate by one event.
    pub fn step(&mut self, event: VfsTxEvent<'_, A>) -> Result<Option<VfsTxEffect<A>>, StateError> {
        self.step_planted(event, NoPlant)
    }

    /// [`Self::step`] with a planted-bug control seam (rule 43 `dst-not-review`).
    pub fn step_planted(
        &mut self,
        event: VfsTxEvent<'_, A>,
        plant: impl Planted<StatePlant>,
    ) -> Result<Option<VfsTxEffect<A>>, StateError> {
        match event {
            VfsTxEvent::Cancel { reason } => match self.phase {
                VfsTxPhase::Committed | VfsTxPhase::RolledBack => {
                    Err(StateError::invalid_phase("cannot cancel terminal transaction"))
                }
                VfsTxPhase::CommittingSuperblock => Err(StateError::invalid_phase(
                    "commit lease already issued, awaiting CommitAndFlipDone",
                )),
                VfsTxPhase::Staged
                | VfsTxPhase::VerifyingCode
                | VfsTxPhase::ExtractingSchema
                | VfsTxPhase::CheckingMigration
                | VfsTxPhase::AwaitingSynthesizedMigration
                | VfsTxPhase::VerifyingSynthesizedMigration => {
                    Ok(Some(self.emit_abort_effect(reason)?))
                }
            },
            VfsTxEvent::BeginVerify => {
                if self.phase != VfsTxPhase::Staged {
                    return Err(StateError::invalid_phase("BeginVerify requires Staged phase"));
                }
                if self.expected_generation() == u64::MAX
                    || self.tx_root_b3 == ContentId::default()
                    || self.base.is_some_and(|parent| !parent.has_real_commit())
                {
                    return Ok(Some(self.emit_abort_effect(StateError::invalid_provenance(
                        "invalid transaction root, invalid parent or exhausted generation",
                    ))?));
                }
                if plant.has(StatePlant::FlipVfsBeforeCheck) {
                    // Planted bug: prematurely emits AtomicCommitAndFlipVfs before blaze check
                    // and migration verification have completed!
                    let effect = self.emit_commit_effect(
                        self.base_schema.0.hash,
                        self.base_schema.0.hash.0,
                    )?;
                    return Ok(Some(effect));
                }
                self.phase = VfsTxPhase::VerifyingCode;
                Ok(Some(VfsTxEffect::RunBlazeCheck { tx_root_b3: self.tx_root_b3 }))
            }
            VfsTxEvent::BlazeCheckDone { result } => {
                if self.phase != VfsTxPhase::VerifyingCode {
                    return Err(StateError::invalid_phase(
                        "BlazeCheckDone requires VerifyingCode phase",
                    ));
                }
                match result {
                    Ok(()) => {
                        self.code_checked = true;
                        self.phase = VfsTxPhase::ExtractingSchema;
                        Ok(Some(VfsTxEffect::ExtractStateSchema { tx_root_b3: self.tx_root_b3 }))
                    }
                    Err(reason) => Ok(Some(self.emit_abort_effect(reason)?)),
                }
            }
            VfsTxEvent::SchemaExtracted { result } => {
                let result = result.map(ReceivedSchema);
                if self.phase != VfsTxPhase::ExtractingSchema {
                    return Err(StateError::invalid_phase(
                        "SchemaExtracted requires ExtractingSchema phase",
                    ));
                }
                let v2_schema = match result {
                    Ok(s) => s,
                    Err(reason) => return Ok(Some(self.emit_abort_effect(reason)?)),
                };
                self.target_schema_hash = Some(v2_schema.0.hash);
                let plan = match diff_schemas(&self.base_schema.0, &v2_schema.0, self.alloc) {
                    Ok(p) => p,
                    Err(reason) => return Ok(Some(self.emit_abort_effect(reason)?)),
                };
                match plan {
                    MigrationPlan::Trivial { schema_hash } => {
                        let digest = MigrationPlan::<A>::Trivial { schema_hash }.plan_digest();
                        self.plan_digest = Some(digest);
                        self.migration_verified = true;
                        Ok(Some(self.emit_commit_effect(schema_hash, digest)?))
                    }
                    MigrationPlan::AutoMigratable(auto_plan) => {
                        self.plan_digest = Some(auto_plan.plan_digest);
                        self.phase = VfsTxPhase::CheckingMigration;
                        Ok(Some(VfsTxEffect::DryRunAutoMigration { plan: auto_plan }))
                    }
                    MigrationPlan::NeedsSynthesizedMigration { prompt_spec, .. } => {
                        let erased = Erased::new(self.alloc);
                        let prompt = with alloc = erased.handle() {
                            build_migration_prompt_tab(
                                &prompt_spec,
                                &self.live_sample,
                                self.max_sample_rows,
                                self.alloc,
                            )
                        };
                        let prompt_tab = match prompt {
                            Ok(t) => t,
                            Err(reason) => return Ok(Some(self.emit_abort_effect(reason)?)),
                        };
                        self.phase = VfsTxPhase::AwaitingSynthesizedMigration;
                        Ok(Some(VfsTxEffect::RequestLlmMigration {
                            prompt_tab,
                            v1: self.base_schema.0.hash,
                            v2: v2_schema.0.hash,
                        }))
                    }
                }
            }
            VfsTxEvent::AutoDryRunDone { result } => {
                if self.phase != VfsTxPhase::CheckingMigration {
                    return Err(StateError::invalid_phase(
                        "AutoDryRunDone requires CheckingMigration phase",
                    ));
                }
                match result {
                    Ok(verified_digest) => {
                        if verified_digest == ContentId::default() {
                            return Ok(Some(self.emit_abort_effect(StateError::invariant(
                                "empty dry-run digest",
                            ))?));
                        }
                        let (Some(target_hash), Some(digest)) =
                            (self.target_schema_hash, self.plan_digest)
                        else {
                            return Ok(Some(self.emit_abort_effect(StateError::invalid_phase(
                                "missing auto migration target or plan digest",
                            ))?));
                        };
                        self.migration_verified = true;
                        Ok(Some(self.emit_commit_effect(target_hash, digest)?))
                    }
                    Err(reason) => Ok(Some(self.emit_abort_effect(reason)?)),
                }
            }
            VfsTxEvent::SynthesizedSourceReady { source_rust } => {
                if self.phase != VfsTxPhase::AwaitingSynthesizedMigration {
                    return Err(StateError::invalid_phase(
                        "SynthesizedSourceReady requires AwaitingSynthesizedMigration phase",
                    ));
                }
                let v2_hash = self.target_schema_hash.ok_or_else(|| {
                    StateError::invalid_phase("missing target schema hash for synthesized migration")
                })?;
                // A request survives suspension, but the driver's answer is only borrowed
                // for this step. Allocate after checking the phase and before publication.
                let erased = Erased::new(self.alloc);
                let source = with alloc = erased.handle() { cap::String::try_from_str(source_rust) };
                let source_rust = match source {
                    Ok(text) => text,
                    Err(why) => return Ok(Some(self.emit_abort_effect(StateError::Alloc(why))?)),
                };
                self.phase = VfsTxPhase::VerifyingSynthesizedMigration;
                Ok(Some(VfsTxEffect::CompileAndVerifyMigration {
                    source_rust,
                    v1: self.base_schema.0.hash,
                    v2: v2_hash,
                }))
            }
            VfsTxEvent::SynthesizedVerifyDone { result } => {
                if self.phase != VfsTxPhase::VerifyingSynthesizedMigration {
                    return Err(StateError::invalid_phase(
                        "SynthesizedVerifyDone requires VerifyingSynthesizedMigration phase",
                    ));
                }
                match result {
                    Ok(code_digest) => {
                        if code_digest == ContentId::default() {
                            return Ok(Some(self.emit_abort_effect(StateError::invariant(
                                "empty synthesized migration digest",
                            ))?));
                        }
                        let Some(target_hash) = self.target_schema_hash else {
                            return Ok(Some(self.emit_abort_effect(StateError::invalid_phase(
                                "missing synthesized migration target",
                            ))?));
                        };
                        self.migration_verified = true;
                        self.plan_digest = Some(code_digest);
                        Ok(Some(self.emit_commit_effect(target_hash, code_digest)?))
                    }
                    Err(reason) => Ok(Some(self.emit_abort_effect(reason)?)),
                }
            }
            VfsTxEvent::CommitAndFlipDone { result } => {
                if self.phase != VfsTxPhase::CommittingSuperblock {
                    return Err(StateError::invalid_phase(
                        "CommitAndFlipDone requires CommittingSuperblock phase",
                    ));
                }
                match result {
                    Ok(cg) => {
                        if cg.generation != self.next_generation()
                            || cg.work_tree_b3 != self.tx_root_b3
                            || !cg.has_real_commit()
                        {
                            let err = StateError::invalid_provenance(
                                "committed generation does not match real Git commit and work_tree_b3",
                            );
                            self.phase = VfsTxPhase::RolledBack;
                            self.failure_reason = Some(err);
                            return Err(err);
                        }
                        if self.base.is_some_and(|parent| {
                            cg.commit_b3 == parent.commit_b3 || cg.commit_oid == parent.commit_oid
                        }) {
                            let err = StateError::invalid_provenance(
                                "transaction commit did not advance commit_b3 and commit_oid",
                            );
                            self.phase = VfsTxPhase::RolledBack;
                            self.failure_reason = Some(err);
                            return Err(err);
                        }
                        self.committed = Some(cg);
                        self.phase = VfsTxPhase::Committed;
                        Ok(None)
                    }
                    Err(reason) => {
                        self.phase = VfsTxPhase::RolledBack;
                        self.failure_reason = Some(reason);
                        Err(reason)
                    }
                }
            }
        }
    }
}

impl<A: Allocator + Copy> DoWorkflow for VfsTxGate<A> {
    type Req = VfsTxEffect<A>;
    type Out = Result<CommittedGen, StateError>;

    fn step(
        &mut self,
        answer: Option<VfsTxEvent<'_, A>>,
        _cx: &mut (),
    ) -> DoStep<Self::Req, Self::Out> {
        // AbortTx transfers the lease to the driver. Its acknowledgement must not
        // replace the original failure with a second cancellation error.
        if let (VfsTxPhase::RolledBack, Some(reason)) = (self.phase, self.failure_reason) {
            if let Some(VfsTxEvent::SchemaExtracted { result: Ok(schema) }) = answer {
                drop(ReceivedSchema(schema));
            }
            return DoStep::Done(Err(reason));
        }
        let ev = match answer {
            None => VfsTxEvent::BeginVerify,
            Some(a) => a,
        };
        match VfsTxGate::step(self, ev) {
            Ok(Some(effect)) => {
                let point = match self.phase {
                    VfsTxPhase::Staged => 0,
                    VfsTxPhase::VerifyingCode => 1,
                    VfsTxPhase::ExtractingSchema => 2,
                    VfsTxPhase::CheckingMigration => 3,
                    VfsTxPhase::AwaitingSynthesizedMigration => 4,
                    VfsTxPhase::VerifyingSynthesizedMigration => 5,
                    VfsTxPhase::CommittingSuperblock => 6,
                    VfsTxPhase::Committed => 7,
                    VfsTxPhase::RolledBack => 8,
                };
                DoStep::Ask { request: effect, point }
            }
            Ok(None) => match self.committed {
                Some(cg) => DoStep::Done(Ok(cg)),
                None => DoStep::Done(Err(self
                    .failure_reason
                    .unwrap_or_else(|| StateError::invalid_phase("transaction ended without commit")))),
            },
            Err(err) => DoStep::Done(Err(err)),
        }
    }
}
