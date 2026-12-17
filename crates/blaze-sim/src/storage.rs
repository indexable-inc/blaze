//! Durable-storage fault and corruption injection helpers for deterministic simulation tests.
//!
//! Covers the recurring failure classes that escape unit tests and naive crash tests:
//!
//! 1. **Missing / unlinked artifact** (`StorageFault::MissingArtifact`): an older segment, index,
//!    or sidecar file is evicted or deleted externally while a manifest/root still names it.
//! 2. **Torn tail write** (`StorageFault::TornTail`): an unsynced segment/WAL tail is truncated at
//!    an arbitrary byte or 512-byte sector boundary by power loss.
//! 3. **Stale manifest root** (`StorageFault::StaleManifestRoot`): the manifest/root pointer lags
//!    behind newer synced segments or reverts to an earlier committed generation.
//! 4. **Reordered syncs** (`StorageFault::ReorderedSync`): a newer file or manifest sync becomes
//!    durable before an earlier segment or index sync.
//! 5. **Mid-GC / compaction crash** (`StorageFault::CrashMidGc`): power loss strikes mid-GC or
//!    mid-compaction before or after root swap / unlink, followed by crash-recovery reopen.
//!
//! Pair [`StorageFaultSwarm`] with [`StorageFaultPoint`] (passed to `Config::must_reach_points`)
//! and [`crate::SimLimits`] so every durable-store DST proves it actually reached and survived
//! every fault class under hostile tiny caps.

#![blaze::sans_io]

use crate::tape::Tape;

/// Sector size in bytes used for sector-aligned torn tail writes.
pub const STORAGE_SECTOR_BYTES: usize = 512;

/// The five durable-storage fault classes injected by [`StorageFaultSwarm`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum StorageFaultKind {
    /// An older segment, index, or sidecar file is unlinked or evicted under the store.
    MissingArtifact = 0,
    /// An unsynced write's tail is truncated or partially landed on crash.
    TornTail = 1,
    /// The manifest/root pointer lags behind newer committed data or reverts to an earlier root.
    StaleManifestRoot = 2,
    /// A later file/manifest sync completes ahead of an earlier unsynced write.
    ReorderedSync = 3,
    /// Power loss hits mid-GC or mid-compaction, triggering crash-recovery reopen.
    CrashMidGc = 4,
}

impl StorageFaultKind {
    /// All durable-storage fault classes in canonical order.
    pub const ALL: &'static [StorageFaultKind] = &[
        StorageFaultKind::MissingArtifact,
        StorageFaultKind::TornTail,
        StorageFaultKind::StaleManifestRoot,
        StorageFaultKind::ReorderedSync,
        StorageFaultKind::CrashMidGc,
    ];

    /// Bit flag of this fault class in [`StorageFaultSwarm`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn bit(self) -> u8 {
        match self {
            StorageFaultKind::MissingArtifact => 1 << 0,
            StorageFaultKind::TornTail => 1 << 1,
            StorageFaultKind::StaleManifestRoot => 1 << 2,
            StorageFaultKind::ReorderedSync => 1 << 3,
            StorageFaultKind::CrashMidGc => 1 << 4,
        }
    }

    /// Stable human-readable label for tape draws and failure reports.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn name(self) -> &'static str {
        match self {
            StorageFaultKind::MissingArtifact => "missing artifact",
            StorageFaultKind::TornTail => "torn tail write",
            StorageFaultKind::StaleManifestRoot => "stale manifest root",
            StorageFaultKind::ReorderedSync => "reordered syncs",
            StorageFaultKind::CrashMidGc => "crash mid gc",
        }
    }

    /// The corresponding typed reach point for [`crate::Config::must_reach_points`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn point(self) -> StorageFaultPoint {
        match self {
            StorageFaultKind::MissingArtifact => StorageFaultPoint::MissingArtifact,
            StorageFaultKind::TornTail => StorageFaultPoint::TornTail,
            StorageFaultKind::StaleManifestRoot => StorageFaultPoint::StaleManifestRoot,
            StorageFaultKind::ReorderedSync => StorageFaultPoint::ReorderedSync,
            StorageFaultKind::CrashMidGc => StorageFaultPoint::CrashMidGc,
        }
    }
}

points! {
    /// Typed reach points proving a durable-store DST actually injected and exercised each
    /// storage fault class. Pass `<StorageFaultPoint as Point>::IDS` (or a subset) to
    /// `Config::must_reach_points`.
    pub enum StorageFaultPoint {
        /// A live/older segment, index, or sidecar was unlinked under the store.
        MissingArtifact,
        /// An unsynced tail write was truncated/torn.
        TornTail,
        /// The manifest/root pointer lagged or reverted to an earlier generation.
        StaleManifestRoot,
        /// A later sync was persisted ahead of an earlier unsynced write.
        ReorderedSync,
        /// A crash struck mid-GC or mid-compaction followed by recovery.
        CrashMidGc,
    }
}

/// Swarm-drawn subset of active [`StorageFaultKind`]s for one simulation case.
///
/// Calm (`0` for every coin) is [`StorageFaultSwarm::CALM`] (no faults active), so shrinking
/// disables unused fault classes first.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StorageFaultSwarm {
    bits: u8,
}

impl StorageFaultSwarm {
    /// No storage faults enabled (what the calm tape draws).
    pub const CALM: StorageFaultSwarm = StorageFaultSwarm { bits: 0 };

    /// Every durable-storage fault class enabled.
    pub const ALL: StorageFaultSwarm = StorageFaultSwarm {
        bits: StorageFaultKind::MissingArtifact.bit()
            | StorageFaultKind::TornTail.bit()
            | StorageFaultKind::StaleManifestRoot.bit()
            | StorageFaultKind::ReorderedSync.bit()
            | StorageFaultKind::CrashMidGc.bit(),
    };

    /// Draws a swarm subset of storage fault classes from `tape` (calm = none enabled).
    pub fn draw(tape: &Tape) -> StorageFaultSwarm {
        tape.span("storage fault swarm", |tape| {
            let mut swarm = StorageFaultSwarm::CALM;
            for &kind in StorageFaultKind::ALL {
                if tape.coin(kind.name()) {
                    swarm = swarm.with(kind);
                }
            }
            swarm
        })
    }

    /// Returns a copy with `kind` enabled.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn with(self, kind: StorageFaultKind) -> StorageFaultSwarm {
        StorageFaultSwarm { bits: self.bits | kind.bit() }
    }

    /// Whether `kind` is enabled in this swarm.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn has(self, kind: StorageFaultKind) -> bool {
        (self.bits & kind.bit()) != 0
    }

    /// Whether no fault class is enabled.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn is_empty(self) -> bool {
        self.bits == 0
    }

    /// Number of enabled fault classes.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn count(self) -> u32 {
        self.bits.count_ones()
    }

    /// Draws at most one applicable [`StorageFault`] given the store's current injectable `state`.
    ///
    /// Calm (`0`) always returns `None` (no fault injected on this step). Returns `None` without
    /// drawing when no enabled fault class is applicable to `state`.
    pub fn draw_fault(self, tape: &Tape, state: StorageFaultState) -> Option<StorageFault> {
        let mut eligible = [StorageFaultKind::MissingArtifact; 5];
        let mut len = 0usize;

        if self.has(StorageFaultKind::MissingArtifact) && state.artifacts > 0 {
            *eligible.get_mut(len)? = StorageFaultKind::MissingArtifact;
            len += 1;
        }
        if self.has(StorageFaultKind::TornTail)
            && state.artifacts > 0
            && state.unsynced_tail_bytes > 0
        {
            *eligible.get_mut(len)? = StorageFaultKind::TornTail;
            len += 1;
        }
        if self.has(StorageFaultKind::StaleManifestRoot) && state.prior_generations > 0 {
            *eligible.get_mut(len)? = StorageFaultKind::StaleManifestRoot;
            len += 1;
        }
        if self.has(StorageFaultKind::ReorderedSync) && state.pending_syncs >= 2 {
            *eligible.get_mut(len)? = StorageFaultKind::ReorderedSync;
            len += 1;
        }
        if self.has(StorageFaultKind::CrashMidGc) && state.gc_phases > 0 {
            *eligible.get_mut(len)? = StorageFaultKind::CrashMidGc;
            len += 1;
        }

        if len == 0 {
            return None;
        }

        // 0 is calm (no fault this step); 1..=len selects one of the eligible fault kinds.
        let choice = tape.index(len + 1, "storage fault");
        if choice == 0 {
            return None;
        }
        let kind = *eligible.get(choice - 1)?;
        let fault = match kind {
            StorageFaultKind::MissingArtifact => {
                let artifact_slot = if state.artifacts > 1 {
                    tape.index(state.artifacts, "missing artifact slot")
                } else {
                    0
                };
                StorageFault::MissingArtifact { artifact_slot }
            }
            StorageFaultKind::TornTail => {
                let artifact_slot = if state.artifacts > 1 {
                    tape.index(state.artifacts, "torn artifact slot")
                } else {
                    0
                };
                let granularity = if tape.below(2, "tear granularity") == 0 {
                    TearGranularity::AnyByte
                } else {
                    TearGranularity::Sector512
                };
                let raw_keep = if state.unsynced_tail_bytes > 1 {
                    tape.index(state.unsynced_tail_bytes, "torn keep bytes")
                } else {
                    0
                };
                let keep_bytes = match granularity {
                    TearGranularity::AnyByte => raw_keep,
                    TearGranularity::Sector512 => {
                        (raw_keep / STORAGE_SECTOR_BYTES) * STORAGE_SECTOR_BYTES
                    }
                };
                StorageFault::TornTail { artifact_slot, keep_bytes, granularity }
            }
            StorageFaultKind::StaleManifestRoot => {
                let offset = if state.prior_generations > 1 {
                    tape.index(state.prior_generations, "stale root lag")
                } else {
                    0
                };
                StorageFault::StaleManifestRoot { lag_generations: offset + 1 }
            }
            StorageFaultKind::ReorderedSync => {
                let defer_max = state.pending_syncs - 1;
                let defer_slot = if defer_max > 1 {
                    tape.index(defer_max, "defer sync slot")
                } else {
                    0
                };
                let span = state.pending_syncs - defer_slot - 1;
                let promote_offset = if span > 1 {
                    tape.index(span, "promote sync slot")
                } else {
                    0
                };
                StorageFault::ReorderedSync { promote_slot: defer_slot + 1 + promote_offset, defer_slot }
            }
            StorageFaultKind::CrashMidGc => {
                let phase = if state.gc_phases > 1 {
                    u8::try_from(tape.below(u64::from(state.gc_phases), "gc crash phase"))
                        .unwrap_or(0)
                } else {
                    0
                };
                StorageFault::CrashMidGc { phase }
            }
        };
        Some(fault)
    }
}

/// How an unsynced tail write is truncated by [`StorageFault::TornTail`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum TearGranularity {
    /// Truncated at any byte boundary strictly below the written tail length.
    AnyByte,
    /// Truncated down to a 512-byte drive sector boundary.
    Sector512,
}

/// Snapshot of what storage artifacts and pending durability state can currently be faulted.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StorageFaultState {
    /// Number of existing files/segments/indexes eligible to be unlinked or torn.
    pub artifacts: usize,
    /// Tearable byte count common to every eligible artifact, never a sum across files.
    /// For heterogeneous tails, select one candidate first and pass its length with
    /// `artifacts = 1`. Zero disables tears.
    pub unsynced_tail_bytes: usize,
    /// Number of earlier committed manifest/root generations available to revert/lag to.
    pub prior_generations: usize,
    /// Number of pending unsynced writes (`>= 2` required to reorder a later sync before an earlier one).
    pub pending_syncs: usize,
    /// Number of injectable GC/compaction crash phases (`0` when GC cannot be faulted).
    pub gc_phases: u8,
}

/// A concrete storage fault or corruption action drawn from a [`Tape`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StorageFault {
    /// Unlink or drop an existing segment, index, or sidecar file at `artifact_slot`.
    MissingArtifact { artifact_slot: usize },
    /// Truncate/tear an unsynced tail at `artifact_slot` down to `keep_bytes`.
    TornTail { artifact_slot: usize, keep_bytes: usize, granularity: TearGranularity },
    /// Revert or lag the manifest/root pointer back by `lag_generations` (`>= 1`).
    StaleManifestRoot { lag_generations: usize },
    /// Persist sync `promote_slot` ahead of earlier unsynced write `defer_slot` (`defer_slot < promote_slot`).
    ReorderedSync { promote_slot: usize, defer_slot: usize },
    /// Crash mid-GC / compaction at `phase` and reopen via crash recovery.
    CrashMidGc { phase: u8 },
}

impl StorageFault {
    /// The fault class of this concrete fault action.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn kind(self) -> StorageFaultKind {
        match self {
            StorageFault::MissingArtifact { .. } => StorageFaultKind::MissingArtifact,
            StorageFault::TornTail { .. } => StorageFaultKind::TornTail,
            StorageFault::StaleManifestRoot { .. } => StorageFaultKind::StaleManifestRoot,
            StorageFault::ReorderedSync { .. } => StorageFaultKind::ReorderedSync,
            StorageFault::CrashMidGc { .. } => StorageFaultKind::CrashMidGc,
        }
    }

    /// The typed reach point corresponding to this fault.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn point(self) -> StorageFaultPoint {
        self.kind().point()
    }

    /// Marks this fault's [`StorageFaultPoint`] reached on `tape`.
    pub fn record_reach(self, tape: &Tape) {
        tape.reach(self.point());
    }

    /// Records reachability only after the target confirms the injection.
    pub fn apply<T: StorageFaultTarget>(self, target: &mut T, tape: &Tape) -> Result<(), T::Error> {
        target.inject_storage_fault(self)?;
        self.record_reach(tape);
        Ok(())
    }
}

/// Hook implemented by a simulated durable store or driver harness to apply [`StorageFault`]s.
pub trait StorageFaultTarget {
    /// Error returned when the store fails to tolerate or apply a fault cleanly.
    type Error;

    /// Injects `fault` into the simulated storage state (or crashes and recovers).
    /// Return an error if the selected fault could not be applied.
    fn inject_storage_fault(&mut self, fault: StorageFault) -> Result<(), Self::Error>;
}
