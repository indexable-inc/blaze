//! 3-tier speculative JIT policy and Tier-0 `blaze_air::interp` dispatch.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` state machine:
//! - Routes 1-shot cold functions (`call_count < tier1_call_threshold` and no hot loop) directly
//!   to [`crate::interp::eval_stage_b_with_config`] in microseconds with zero native codegen.
//! - Promotes functions crossing call-count or loop-backedge thresholds synchronously to Tier-1
//!   fast JIT (`CompileTier1Sync`) and asynchronously to Tier-2 optimizing JIT
//!   (`EnqueueTier2Async`), and records loop-safepoint OSR swaps (`SwapOsr`).
//! - Tracks exact causal counters (`cold_compiles_avoided`, `interp_executions`,
//!   `tier1_promotions`, `tier2_promotions`, `osr_swaps`) with zero stored allocators.
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

use blaze_lir::View;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith};

use crate::interp::{EvalMem, EvalOutcome, EvalReport, InterpConfig, SimVal, eval_stage_b_with_config};
use crate::opt::CalleeProvider;

/// Dense identifier for a function managed by the 3-tier JIT policy and OSR table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct FnId(pub u32);

/// Identifier for a loop header safepoint (`#[blaze::hot_loop]`) within a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct LoopId(pub u32);

/// Active execution tier for a function in Blaze's 3-tier JIT pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ExecTier {
    /// Tier 0: direct Stage-B AIR interpreter (`blaze_air::interp`), zero native codegen.
    Tier0Interp = 0,
    /// Tier 1: synchronous fast baseline JIT with loop-backedge instrumentation.
    Tier1FastJit = 1,
    /// Tier 2: asynchronous optimizing JIT (E-Graph/BCE/SIMD/regalloc), persisted for warm runs.
    Tier2OptJit = 2,
}

impl ExecTier {
    /// Stable 2-bit wire/slot encoding (`0`, `1`, `2`).
    #[inline]
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::Tier0Interp => 0,
            Self::Tier1FastJit => 1,
            Self::Tier2OptJit => 2,
        }
    }

    /// Decodes a 2-bit wire/slot tag back into an [`ExecTier`].
    #[inline]
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Tier0Interp),
            1 => Some(Self::Tier1FastJit),
            2 => Some(Self::Tier2OptJit),
            3..=u8::MAX => None,
        }
    }

    /// Next strictly higher execution tier, if any.
    #[inline]
    #[must_use]
    pub const fn next_tier(self) -> Option<Self> {
        match self {
            Self::Tier0Interp => Some(Self::Tier1FastJit),
            Self::Tier1FastJit => Some(Self::Tier2OptJit),
            Self::Tier2OptJit => None,
        }
    }

    /// Human-readable static tier name.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tier0Interp => "tier0-interp",
            Self::Tier1FastJit => "tier1-fast-jit",
            Self::Tier2OptJit => "tier2-opt-jit",
        }
    }
}

/// Threshold configuration governing Tier-0 -> Tier-1 -> Tier-2 promotion and interpreter budgets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TierPolicyConfig {
    /// Call count at which a Tier-0 function promotes synchronously to Tier-1 fast JIT.
    pub tier1_call_threshold: u32,
    /// Loop backedges at which a Tier-0 function promotes synchronously to Tier-1 fast JIT.
    pub tier1_loop_backedges: u32,
    /// Call count at which a hot function enqueues background Tier-2 optimizing JIT compilation.
    pub tier2_call_threshold: u32,
    /// Loop backedges at which a hot function enqueues background Tier-2 optimizing JIT compilation.
    pub tier2_loop_backedges: u32,
    /// Step cap for Tier-0 Stage-B interpretation before promoting an unexpectedly long 1-shot body.
    pub cold_fn_max_interp_ops: u32,
}

impl TierPolicyConfig {
    /// Default balanced 3-tier JIT thresholds.
    pub const DEFAULT: Self = Self {
        tier1_call_threshold: 5,
        tier1_loop_backedges: 64,
        tier2_call_threshold: 256,
        tier2_loop_backedges: 4096,
        cold_fn_max_interp_ops: 2048,
    };

    /// Validates monotonicity and non-zero thresholds once up front.
    pub const fn validate(self) -> Result<(), TierPolicyError> {
        if self.tier1_call_threshold == 0 {
            return Err(TierPolicyError::ZeroThreshold("tier1_call_threshold"));
        }
        if self.tier1_loop_backedges == 0 {
            return Err(TierPolicyError::ZeroThreshold("tier1_loop_backedges"));
        }
        if self.cold_fn_max_interp_ops == 0 {
            return Err(TierPolicyError::ZeroThreshold("cold_fn_max_interp_ops"));
        }
        if self.tier2_call_threshold < self.tier1_call_threshold {
            return Err(TierPolicyError::InvertedThresholds {
                lower_name: "tier1_call_threshold",
                lower: self.tier1_call_threshold,
                upper_name: "tier2_call_threshold",
                upper: self.tier2_call_threshold,
            });
        }
        if self.tier2_loop_backedges < self.tier1_loop_backedges {
            return Err(TierPolicyError::InvertedThresholds {
                lower_name: "tier1_loop_backedges",
                lower: self.tier1_loop_backedges,
                upper_name: "tier2_loop_backedges",
                upper: self.tier2_loop_backedges,
            });
        }
        Ok(())
    }
}

impl Default for TierPolicyConfig {
    #[inline]
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Typed validation errors for [`TierPolicyConfig`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TierPolicyError {
    /// A threshold or interpreter op cap was zero.
    ZeroThreshold(&'static str),
    /// A Tier-2 threshold was strictly smaller than its corresponding Tier-1 threshold.
    InvertedThresholds {
        lower_name: &'static str,
        lower: u32,
        upper_name: &'static str,
        upper: u32,
    },
}

impl fmt::Display for TierPolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroThreshold(name) => write!(f, "tier policy threshold `{name}` must be > 0"),
            Self::InvertedThresholds { lower_name, lower, upper_name, upper } => write!(
                f,
                "tier policy `{upper_name}` ({upper}) must be >= `{lower_name}` ({lower})"
            ),
        }
    }
}

impl core::error::Error for TierPolicyError {}

/// Explicit decision returned by [`TierController`] on each call, loop backedge, or OSR transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TierAction {
    /// Execute directly in Tier-0 `blaze_air::interp` with zero native codegen.
    RunInterp,
    /// Execute already-installed compiled native code at the given tier.
    RunCompiled(ExecTier),
    /// Synchronously compile to Tier-1 fast JIT before continuing execution.
    CompileTier1Sync,
    /// Enqueue asynchronous background Tier-2 optimizing JIT compilation (zero foreground stall).
    EnqueueTier2Async,
    /// Swap an in-progress loop at `loop_id` from `from_tier` to `to_tier` via OSR.
    SwapOsr {
        from_tier: ExecTier,
        to_tier: ExecTier,
        loop_id: LoopId,
    },
}

/// Result of routing a verified Stage-B function through [`TierController::dispatch_stage_b`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchOutcome {
    /// Function ran to completion (or trap/UB) directly in Tier-0 `blaze_air::interp`.
    Interpreted(EvalReport),
    /// Function must be executed natively or promoted according to the returned [`TierAction`].
    ActionRequired(TierAction),
}

/// Per-function tier state and hotness counters tracked by [`TierController`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnTierEntry {
    pub fn_id: FnId,
    pub active_tier: ExecTier,
    pub call_count: u32,
    pub loop_backedges: u32,
    pub tier1_requested: bool,
    pub tier2_requested: bool,
    pub counted_cold_avoided: bool,
}

impl FnTierEntry {
    #[inline]
    const fn new(fn_id: FnId) -> Self {
        Self {
            fn_id,
            active_tier: ExecTier::Tier0Interp,
            call_count: 0,
            loop_backedges: 0,
            tier1_requested: false,
            tier2_requested: false,
            counted_cold_avoided: false,
        }
    }
}

/// Exact causal telemetry counters for Rule-23 verification of the 3-tier JIT policy.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TierStats {
    /// Unique cold functions that executed in Tier-0 without incurring a Tier-1/Tier-2 compile.
    pub cold_compiles_avoided: u64,
    /// Total Tier-0 interpreter invocations routed to `blaze_air::interp`.
    pub interp_executions: u64,
    /// Total Tier-1 synchronous promotion decisions issued.
    pub tier1_promotions: u64,
    /// Total Tier-2 asynchronous background promotion decisions issued.
    pub tier2_promotions: u64,
    /// Total loop-safepoint OSR swaps completed.
    pub osr_swaps: u64,
}

#[inline]
fn revoke_cold_avoided(entry: &mut FnTierEntry, stats: &mut TierStats) {
    if entry.counted_cold_avoided {
        entry.counted_cold_avoided = false;
        stats.cold_compiles_avoided = stats.cold_compiles_avoided.saturating_sub(1);
    }
}

#[inline]
fn decide_promotion(
    config: TierPolicyConfig,
    entry: &mut FnTierEntry,
    stats: &mut TierStats,
    count_as_interp_call: bool,
) -> TierAction {
    let hits_tier1 = entry.call_count >= config.tier1_call_threshold
        || entry.loop_backedges >= config.tier1_loop_backedges;
    let hits_tier2 = entry.call_count >= config.tier2_call_threshold
        || entry.loop_backedges >= config.tier2_loop_backedges;

    match entry.active_tier {
        ExecTier::Tier0Interp => {
            if hits_tier1 && !entry.tier1_requested {
                entry.tier1_requested = true;
                revoke_cold_avoided(entry, stats);
                stats.tier1_promotions = stats.tier1_promotions.saturating_add(1);
                return TierAction::CompileTier1Sync;
            }
            if entry.tier1_requested && hits_tier2 && !entry.tier2_requested {
                entry.tier2_requested = true;
                stats.tier2_promotions = stats.tier2_promotions.saturating_add(1);
                return TierAction::EnqueueTier2Async;
            }
            if entry.tier1_requested {
                return TierAction::CompileTier1Sync;
            }
            if count_as_interp_call {
                if !entry.counted_cold_avoided {
                    entry.counted_cold_avoided = true;
                    stats.cold_compiles_avoided = stats.cold_compiles_avoided.saturating_add(1);
                }
                stats.interp_executions = stats.interp_executions.saturating_add(1);
            }
            TierAction::RunInterp
        }
        ExecTier::Tier1FastJit => {
            if hits_tier2 && !entry.tier2_requested {
                entry.tier2_requested = true;
                stats.tier2_promotions = stats.tier2_promotions.saturating_add(1);
                TierAction::EnqueueTier2Async
            } else {
                TierAction::RunCompiled(ExecTier::Tier1FastJit)
            }
        }
        ExecTier::Tier2OptJit => TierAction::RunCompiled(ExecTier::Tier2OptJit),
    }
}

/// Pure sans-IO 3-tier JIT policy controller with zero stored allocators.
///
/// Entries are kept sorted by [`FnId`] for deterministic `O(log N)` lookup (and `O(1)` fast-path
/// append for ascending function IDs). Free with [`DropWith::drop_with`].
pub struct TierController {
    config: TierPolicyConfig,
    entries: Vec<FnTierEntry>,
    stats: TierStats,
}

impl DropWith<Alloc<'_>> for TierController {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.entries.drop_with(alloc);
    }
}

impl Default for TierController {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for TierController {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TierController")
            .field("config", &self.config)
            .field("tracked_fns", &self.entries.len())
            .field("stats", &self.stats)
            .finish()
    }
}

impl TierController {
    /// Creates a new controller with [`TierPolicyConfig::DEFAULT`].
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            config: TierPolicyConfig::DEFAULT,
            entries: Vec::new(),
            stats: TierStats {
                cold_compiles_avoided: 0,
                interp_executions: 0,
                tier1_promotions: 0,
                tier2_promotions: 0,
                osr_swaps: 0,
            },
        }
    }

    /// Creates a new controller after validating `config`.
    pub const fn try_new(config: TierPolicyConfig) -> Result<Self, TierPolicyError> {
        if let Err(err) = config.validate() {
            return Err(err);
        }
        Ok(Self {
            config,
            entries: Vec::new(),
            stats: TierStats {
                cold_compiles_avoided: 0,
                interp_executions: 0,
                tier1_promotions: 0,
                tier2_promotions: 0,
                osr_swaps: 0,
            },
        })
    }

    /// Active threshold configuration.
    #[inline]
    #[must_use]
    pub const fn config(&self) -> TierPolicyConfig {
        self.config
    }

    /// Exact causal telemetry snapshot.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> TierStats {
        self.stats
    }

    /// Number of distinct functions tracked by this controller.
    #[inline]
    #[must_use]
    pub fn tracked_len(&self) -> usize {
        self.entries.len()
    }

    /// Inspects the current state of `fn_id`, if tracked.
    #[must_use]
    pub fn state(&self, fn_id: FnId) -> Option<FnTierEntry> {
        let slice = self.entries.as_slice();
        match slice.binary_search_by_key(&fn_id, |entry| entry.fn_id) {
            Ok(idx) => slice.get(idx).copied(),
            Err(_) => None,
        }
    }

    fn ensure_entry(&mut self, fn_id: FnId) -> Result<usize, AllocFailure> using alloc: Alloc<'_> {
        if let Some(last) = self.entries.as_slice().last() {
            if last.fn_id == fn_id {
                return Ok(self.entries.len() - 1);
            }
            if last.fn_id < fn_id {
                let idx = self.entries.len();
                self.entries.try_push(FnTierEntry::new(fn_id)).map_err(|r| r.why)?;
                return Ok(idx);
            }
        } else {
            self.entries.try_push(FnTierEntry::new(fn_id)).map_err(|r| r.why)?;
            return Ok(0);
        }
        match self.entries.as_slice().binary_search_by_key(&fn_id, |entry| entry.fn_id) {
            Ok(idx) => Ok(idx),
            Err(idx) => {
                self.entries.try_insert_shift(idx, FnTierEntry::new(fn_id)).map_err(|r| r.why)?;
                Ok(idx)
            }
        }
    }

    /// Records one invocation of `fn_id` and returns the required [`TierAction`].
    pub fn record_call(&mut self, fn_id: FnId) -> Result<TierAction, AllocFailure>
    using alloc: Alloc<'_>
    {
        let idx = self.ensure_entry(fn_id)?;
        let Some(entry) = self.entries.as_mut_slice().get_mut(idx) else {
            return Ok(TierAction::RunInterp);
        };
        entry.call_count = entry.call_count.saturating_add(1);
        Ok(decide_promotion(self.config, entry, &mut self.stats, true))
    }

    /// Records `count` loop backedges executed inside `fn_id` at `loop_id` and returns the
    /// required [`TierAction`].
    ///
    /// A `count` of `0` performs no allocation for untracked functions and reports the current
    /// steady-state action.
    pub fn record_backedge(
        &mut self,
        fn_id: FnId,
        _loop_id: LoopId,
        count: u32,
    ) -> Result<TierAction, AllocFailure>
    using alloc: Alloc<'_>
    {
        if count == 0 {
            let Ok(idx) = self.entries.as_slice().binary_search_by_key(&fn_id, |e| e.fn_id) else {
                return Ok(TierAction::RunInterp);
            };
            let Some(entry) = self.entries.as_mut_slice().get_mut(idx) else {
                return Ok(TierAction::RunInterp);
            };
            return Ok(decide_promotion(self.config, entry, &mut self.stats, false));
        }

        let idx = self.ensure_entry(fn_id)?;
        let Some(entry) = self.entries.as_mut_slice().get_mut(idx) else {
            return Ok(TierAction::RunInterp);
        };
        entry.loop_backedges = entry.loop_backedges.saturating_add(count);
        Ok(decide_promotion(self.config, entry, &mut self.stats, false))
    }

    /// Marks `tier` as installed for `fn_id` (monotonic: never downgrades a higher active tier).
    ///
    /// Also used at warm startup when seeding a persisted Tier-2 `CodeRecord` from the store so
    /// run #2 starts immediately at Tier-2.
    pub fn mark_tier_installed(
        &mut self,
        fn_id: FnId,
        tier: ExecTier,
    ) -> Result<ExecTier, AllocFailure>
    using alloc: Alloc<'_>
    {
        let idx = self.ensure_entry(fn_id)?;
        let Some(entry) = self.entries.as_mut_slice().get_mut(idx) else {
            return Ok(tier);
        };
        if tier > entry.active_tier {
            entry.active_tier = tier;
        }
        match entry.active_tier {
            ExecTier::Tier0Interp => {}
            ExecTier::Tier1FastJit => {
                entry.tier1_requested = true;
                revoke_cold_avoided(entry, &mut self.stats);
            }
            ExecTier::Tier2OptJit => {
                entry.tier1_requested = true;
                entry.tier2_requested = true;
                revoke_cold_avoided(entry, &mut self.stats);
            }
        }
        Ok(entry.active_tier)
    }

    /// Completes a loop-safepoint OSR transition for `fn_id` at `loop_id` to `to_tier`.
    ///
    /// Returns `Some(TierAction::SwapOsr { from_tier, to_tier, loop_id })` iff `to_tier` is
    /// strictly higher than the function's current active tier.
    pub fn record_osr_swap(
        &mut self,
        fn_id: FnId,
        loop_id: LoopId,
        to_tier: ExecTier,
    ) -> Result<Option<TierAction>, AllocFailure>
    using alloc: Alloc<'_>
    {
        let idx = self.ensure_entry(fn_id)?;
        let Some(entry) = self.entries.as_mut_slice().get_mut(idx) else {
            return Ok(None);
        };
        let from_tier = entry.active_tier;
        if to_tier <= from_tier {
            return Ok(None);
        }
        entry.active_tier = to_tier;
        match to_tier {
            ExecTier::Tier0Interp => {}
            ExecTier::Tier1FastJit => {
                entry.tier1_requested = true;
            }
            ExecTier::Tier2OptJit => {
                entry.tier1_requested = true;
                entry.tier2_requested = true;
            }
        }
        revoke_cold_avoided(entry, &mut self.stats);
        self.stats.osr_swaps = self.stats.osr_swaps.saturating_add(1);
        Ok(Some(TierAction::SwapOsr { from_tier, to_tier, loop_id }))
    }

    /// Executes a verified Stage-B AIR/LIR function according to the 3-tier policy.
    ///
    /// - Cold functions (`TierAction::RunInterp`) execute immediately through
    ///   [`crate::interp::eval_stage_b_with_config`] bounded by
    ///   [`TierPolicyConfig::cold_fn_max_interp_ops`] with zero native codegen.
    /// - If a 1-shot function exhausts `cold_fn_max_interp_ops` (`EvalOutcome::OutOfFuel`), it is
    ///   promoted immediately to `TierAction::CompileTier1Sync` (revoking `cold_compiles_avoided`).
    /// - Already-compiled or promoting functions return [`DispatchOutcome::ActionRequired`].
    pub fn dispatch_stage_b<C: CalleeProvider>(
        &mut self,
        fn_id: FnId,
        view: View<'_>,
        args: &[SimVal],
        mem: &mut EvalMem,
        callees: &C,
    ) -> Result<DispatchOutcome, AllocFailure>
    using alloc: Alloc<'_>
    {
        let action = self.record_call(fn_id)?;
        match action {
            TierAction::RunInterp => {
                let interp_cfg = InterpConfig {
                    max_steps: u64::from(self.config.cold_fn_max_interp_ops),
                    ..InterpConfig::default()
                };
                let report = eval_stage_b_with_config(view, args, mem, callees, interp_cfg, alloc);
                if matches!(report.outcome, EvalOutcome::OutOfFuel) {
                    if let Ok(idx) =
                        self.entries.as_slice().binary_search_by_key(&fn_id, |e| e.fn_id)
                        && let Some(entry) = self.entries.as_mut_slice().get_mut(idx)
                        && !entry.tier1_requested
                    {
                        entry.tier1_requested = true;
                        revoke_cold_avoided(entry, &mut self.stats);
                        self.stats.tier1_promotions =
                            self.stats.tier1_promotions.saturating_add(1);
                    }
                    return Ok(DispatchOutcome::ActionRequired(TierAction::CompileTier1Sync));
                }
                Ok(DispatchOutcome::Interpreted(report))
            }
            other @ (TierAction::RunCompiled(_)
            | TierAction::CompileTier1Sync
            | TierAction::EnqueueTier2Async
            | TierAction::SwapOsr { .. }) => Ok(DispatchOutcome::ActionRequired(other)),
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::builder::{Builder, Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv};
    use blaze_lir::{Flags, IntCond, Op, Ty, VerifiedFunc};
    use blaze_own::testing::heap;
    use blaze_own::{Alloc, DropWith, LinearGuard};

    use crate::interp::{EvalMem, EvalOutcome, SimVal};
    use crate::opt::NoCallees;

    use super::{
        DispatchOutcome, ExecTier, FnId, LoopId, TierAction, TierController, TierPolicyConfig,
        TierPolicyError,
    };

    /// Builds a verified 1-shot Stage-B function `f(x) = x + addend`.
    fn build_cold_add_fn(addend: u32, alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
        let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k = b.iconst(Ty::I64, u128::from(addend));
        let sum = b.binary(Op::Add, Flags::NONE, x, k);
        b.ret(&[sum]);
        b.finish_verified().expect("valid cold Stage-B function")
    }

    /// Builds a verified Stage-B counting loop `f(limit)` returning `limit`.
    fn build_counting_loop_fn(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
        let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let limit = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));
        b.begin(header);
        let idx = b.param(Ty::I64);
        let more = b.icmp(IntCond::Ult, idx, limit);
        b.br(Flags::NONE, more, (body, &[]), (exit, &[]));
        b.begin(body);
        let one = b.iconst(Ty::I64, 1);
        let next = b.binary(Op::Add, Flags::NONE, idx, one);
        b.jump((header, &[next]));
        b.begin(exit);
        b.ret(&[idx]);
        b.finish_verified().expect("valid Stage-B loop function")
    }

    /// Rule 23 causal test: 100 one-shot cold functions execute directly in `blaze_air::interp`
    /// with `cold_compiles_avoided == 100` and `0` Tier-1 compiles; 1 hot function hitting 64
    /// loop backedges triggers `CompileTier1Sync` and at 4096 triggers `EnqueueTier2Async`.
    #[test]
    fn cold_one_shot_interp_and_hot_loop_tier_promotions() {
        let alloc = heap().alloc();
        let mut controller = LinearGuard::new(TierController::new(), |c: TierController| {
            c.drop_with(alloc);
        });
        let mut mem = LinearGuard::new(EvalMem::new(), |m: EvalMem| m.drop_with(alloc));

        // 100 distinct one-shot cold functions execute straight through `blaze_air::interp`.
        for i in 0u32..100 {
            let func = build_cold_add_fn(i, alloc);
            let outcome = with alloc = alloc {
                controller
                    .dispatch_stage_b(FnId(i), func.view(), &[SimVal::Scalar(10)], &mut mem, &NoCallees)
                    .expect("cold dispatch succeeds")
            };
            match outcome {
                DispatchOutcome::Interpreted(report) => {
                    assert_eq!(report.outcome, EvalOutcome::Returned([u128::from(10 + i), 0], 1));
                    assert!(report.steps_executed > 0, "Tier-0 interpreter must execute instructions");
                }
                DispatchOutcome::ActionRequired(other) => {
                    panic!("expected Tier-0 interp for cold fn {i}, got {other:?}");
                }
            }
        }

        let cold_stats = controller.stats();
        assert_eq!(cold_stats.cold_compiles_avoided, 100);
        assert_eq!(cold_stats.interp_executions, 100);
        assert_eq!(cold_stats.tier1_promotions, 0);
        assert_eq!(cold_stats.tier2_promotions, 0);

        // Zero backedge count on an untracked function does not allocate an entry.
        let tracked_before = controller.tracked_len();
        let zero_action = with alloc = alloc {
            controller.record_backedge(FnId(999), LoopId(0), 0).expect("zero backedge")
        };
        assert_eq!(zero_action, TierAction::RunInterp);
        assert_eq!(controller.tracked_len(), tracked_before);

        // 1 hot function hitting 64 loop backedges promotes synchronously to Tier-1,
        // and at 4096 backedges enqueues async Tier-2 compilation.
        let hot_fn = FnId(1000);
        let loop_id = LoopId(0);
        for step in 1u32..=63 {
            let action = with alloc = alloc {
                controller.record_backedge(hot_fn, loop_id, 1).expect("backedge")
            };
            assert_eq!(action, TierAction::RunInterp, "unexpected promotion at backedge {step}");
        }
        let at_64 = with alloc = alloc {
            controller.record_backedge(hot_fn, loop_id, 1).expect("backedge 64")
        };
        assert_eq!(at_64, TierAction::CompileTier1Sync);
        assert_eq!(controller.stats().tier1_promotions, 1);
        assert_eq!(controller.stats().tier2_promotions, 0);

        let installed = with alloc = alloc {
            controller
                .mark_tier_installed(hot_fn, ExecTier::Tier1FastJit)
                .expect("install tier1")
        };
        assert_eq!(installed, ExecTier::Tier1FastJit);

        // Remaining 4031 backedges stay in Tier-1 until exact backedge 4096.
        let at_4095 = with alloc = alloc {
            controller.record_backedge(hot_fn, loop_id, 4031).expect("backedge 4095")
        };
        assert_eq!(at_4095, TierAction::RunCompiled(ExecTier::Tier1FastJit));
        assert_eq!(controller.stats().tier2_promotions, 0);

        let at_4096 = with alloc = alloc {
            controller.record_backedge(hot_fn, loop_id, 1).expect("backedge 4096")
        };
        assert_eq!(at_4096, TierAction::EnqueueTier2Async);
        assert_eq!(controller.stats().tier2_promotions, 1);

        // OSR swap from Tier-1 to Tier-2 records causal swap and prevents redundant downgrade.
        let swap = with alloc = alloc {
            controller
                .record_osr_swap(hot_fn, loop_id, ExecTier::Tier2OptJit)
                .expect("osr swap")
        };
        assert_eq!(
            swap,
            Some(TierAction::SwapOsr {
                from_tier: ExecTier::Tier1FastJit,
                to_tier: ExecTier::Tier2OptJit,
                loop_id,
            })
        );
        assert_eq!(controller.stats().osr_swaps, 1);
        // The 100 cold functions remain causally counted as avoided compiles.
        assert_eq!(controller.stats().cold_compiles_avoided, 100);
    }

    #[test]
    fn long_one_shot_loop_exceeding_interp_op_cap_auto_promotes_to_tier1() {
        let alloc = heap().alloc();
        let cfg = TierPolicyConfig { cold_fn_max_interp_ops: 64, ..TierPolicyConfig::DEFAULT };
        let mut controller = LinearGuard::new(
            TierController::try_new(cfg).expect("valid config"),
            |c: TierController| c.drop_with(alloc),
        );
        let mut mem = LinearGuard::new(EvalMem::new(), |m: EvalMem| m.drop_with(alloc));
        let loop_fn = build_counting_loop_fn(alloc);

        // A 1-shot function with 500 iterations exceeds `cold_fn_max_interp_ops = 64` -> promotes!
        let outcome = with alloc = alloc {
            controller
                .dispatch_stage_b(FnId(7), loop_fn.view(), &[SimVal::Scalar(500)], &mut mem, &NoCallees)
                .expect("dispatch")
        };
        assert_eq!(outcome, DispatchOutcome::ActionRequired(TierAction::CompileTier1Sync));
        assert_eq!(controller.stats().tier1_promotions, 1);
        assert_eq!(controller.stats().cold_compiles_avoided, 0);
    }

    #[test]
    fn invalid_policy_thresholds_are_rejected_up_front() {
        let bad_zero = TierPolicyConfig { tier1_call_threshold: 0, ..TierPolicyConfig::DEFAULT };
        assert_eq!(
            TierController::try_new(bad_zero).unwrap_err(),
            TierPolicyError::ZeroThreshold("tier1_call_threshold")
        );

        let inverted = TierPolicyConfig {
            tier1_loop_backedges: 100,
            tier2_loop_backedges: 50,
            ..TierPolicyConfig::DEFAULT
        };
        assert_eq!(
            TierController::try_new(inverted).unwrap_err(),
            TierPolicyError::InvertedThresholds {
                lower_name: "tier1_loop_backedges",
                lower: 100,
                upper_name: "tier2_loop_backedges",
                upper: 50,
            }
        );
    }
}
