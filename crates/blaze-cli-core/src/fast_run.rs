//! Zero-fork in-process `blaze run` fast-path (`FastRunGate`) and in-place dirty-slot
//! `CodeRecord` patching (`patch_dirty_code_records` over `BLZSLT01` [`SlotTable`]).
//!
//! # Two latency taxes eliminated
//!
//! 1. **Zero-fork in-process Stage-B execution (`FastRunGate`):**
//!    Pure or sandboxed 1-shot dev scripts and small binaries (no C FFI, no `#[link]` native
//!    libraries, no custom `#[global_allocator]`, verified LIR complete, and a bounded
//!    reachable instruction count) execute directly in-process via
//!    [`blaze_lir::interp::eval_with_config`], skipping native codegen, `clonefile`,
//!    `execve`, and child JIT warmup.
//!    If `OutOfFuel` or an unsupported Stage-B operation is encountered, execution hands off
//!    deterministically to the native launcher with **zero committed host side effects** and
//!    **zero swallowed errors or traps**.
//!
//! 2. **In-place dirty-slot `CodeRecord` patching (`patch_dirty_code_records`):**
//!    When running via native launcher/binary mode after a small edit, reuses the baseline
//!    `BLZSLT01` [`SlotTable`] from `blaze-export` to verify per-symbol `abi_hash` invariants,
//!    filter unchanged records via `SlotMeta::record_digest`, plan minimal disjoint patch spans
//!    via [`blaze_export::plan_records_par_incremental_patch_checked`], and apply ONLY the dirty
//!    slot bytes in place via [`blaze_export::apply_patch_batch_to_slice`] — skipping `clonefile`
//!    and full relinking.

use core::fmt;

use blaze_code::record::Symbol;
use blaze_export::{
    DeltaRefusal, ExportError, IncrementalPatchResult, PatchCommitState, PatchEdit,
    SequentialExportRunner, SlotTable, apply_patch_batch_to_slice, compute_record_abi_hash,
    plan_records_par_incremental_patch_checked, raw_record_digest,
};
use blaze_hash::ByHash;
use blaze_ladder::run::make_one::{BuiltCallee, BuiltLir};
use blaze_lir::func::{RefId, RefKind, SigId};
use blaze_lir::interp::{
    CalleeProvider, EvalMem, EvalOutcome, EvalReport, InterpConfig, SimVal, UbKind, eval_with_config,
};
use blaze_lir::{Op, View};
use blaze_ladder::Covariant;
use blaze_own::cap::Box as CapBox;
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc};
use blaze_tier::record::RecordView;
use blaze_tool_rt::guarded::Scratch;
use bstd::env::Env;

use crate::env::{EnvError, env_var};

/// Environment override controlling in-process fast-run execution (`auto` | `1`/`inproc` | `0`/`native`).
pub const BLAZE_INPROC_ENV: &str = "BLAZE_INPROC";

#[derive(Clone, Copy)]
enum Ignore {
    EnvReadOptional,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::EnvReadOptional => {
                "fast-run-env-optional: BLAZE_INPROC is an optional tuning override and defaults to Auto when an Env grant narrows it out"
            }
        }
    }
}

/// Reads `BLAZE_INPROC` without aborting capability-narrowed runs that omit that env grant.
pub fn read_opt_inproc_env(env: Option<&Env>) -> Result<Option<&str>, EnvError> {
    match env_var(env, BLAZE_INPROC_ENV) {
        Ok(val) => Ok(val),
        Err(err @ EnvError::NotAllowed(_)) => {
            bstd::error::ignored(err, Ignore::EnvReadOptional);
            Ok(None)
        }
        Err(other) => Err(other),
    }
}
/// Default Stage-B interpreter step budget before seamlessly handing off hot runs to native code.
pub const DEFAULT_INPROC_MAX_STEPS: u64 = 250_000;
/// Bound speculative lowering independently of dynamic interpreter fuel.
const MAX_FUNCTIONS: usize = 32;
const MAX_INSTRUCTIONS: usize = 4096;
const MAX_FRAME_BYTES: usize = 16 * 1024;
// EvalMem retains allocation identities after a frame returns.
const MAX_SLOT_RECORDS: u64 = 128 * 1024;
/// Default call-stack depth bound for in-process Stage-B execution.
pub const DEFAULT_MAX_CALL_DEPTH: u32 = 32;

/// Requested execution routing mode for `blaze run`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FastRunMode {
    /// Automatically execute eligible small/1-shot Stage-B programs in-process and hand off
    /// ineligible or `OutOfFuel` runs to the native launcher.
    Auto,
    /// Require in-process Stage-B execution (`--inproc` / `BLAZE_INPROC=1`); refuse loudly if
    /// ineligible or if execution runs out of fuel.
    ForceInproc,
    /// Bypass in-process execution and route straight to the native launcher (`BLAZE_INPROC=0`).
    NativeOnly,
}

impl FastRunMode {
    /// Parses `FastRunMode` from an optional environment variable and explicit `--inproc` flag.
    pub fn from_env_and_flag(
        env_val: Option<&str>,
        inproc_flag: bool,
    ) -> Result<Self, FastRunError> {
        if inproc_flag {
            return Ok(Self::ForceInproc);
        }
        let Some(raw) = env_val else {
            return Ok(Self::Auto);
        };
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("auto") {
            Ok(Self::Auto)
        } else if trimmed == "1"
            || trimmed.eq_ignore_ascii_case("true")
            || trimmed.eq_ignore_ascii_case("inproc")
            || trimmed.eq_ignore_ascii_case("force")
        {
            Ok(Self::ForceInproc)
        } else if trimmed == "0"
            || trimmed.eq_ignore_ascii_case("false")
            || trimmed.eq_ignore_ascii_case("off")
            || trimmed.eq_ignore_ascii_case("native")
        {
            Ok(Self::NativeOnly)
        } else {
            Err(FastRunError::InvalidModeEnv)
        }
    }
}

/// Policy tuning the in-process fast-run classifier and interpreter fuel bounds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FastRunPolicy {
    pub mode: FastRunMode,
    pub max_steps: u64,
    pub max_call_depth: u32,
}

impl FastRunPolicy {
    /// Default automatic fast-run policy.
    pub const fn auto_default() -> Self {
        Self {
            mode: FastRunMode::Auto,
            max_steps: DEFAULT_INPROC_MAX_STEPS,
            max_call_depth: DEFAULT_MAX_CALL_DEPTH,
        }
    }

    /// Builds a policy with `mode` and the default fuel/loop thresholds.
    pub const fn with_mode(mode: FastRunMode) -> Self {
        Self { mode, ..Self::auto_default() }
    }
}

/// Checked launch and reachable program properties inspected by [`is_pure_or_sandboxed_inproc_eligible`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FastRunProgramFacts {
    /// True if the program links or calls any C FFI symbol (`native.send.is_some()` or extern C).
    pub has_native_ffi: bool,
    /// True if any crate in the closure declares `#[link(...)]` native libraries.
    pub has_link_native_libs: bool,
    /// True if the program defines a custom `#[global_allocator]`.
    pub has_custom_global_allocator: bool,
    /// True iff entry + reachable callees are verified LIR functions ready for `blaze_lir::interp`.
    pub stage_b_air_complete: bool,
    /// True if `--live` / `--hot` long-lived hot-reload mode is active.
    pub live_hot_reload: bool,
    /// True if the program requires ambient host I/O outside deterministic in-proc capture.
    pub has_unhandled_host_io: bool,
    pub functions: usize,
    pub instructions: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<FastRunProgramFacts>() == 24);

/// Explicit reason a program is ineligible for in-process Stage-B fast execution.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InprocIneligibleReason {
    NativeOnlyRequested,
    LiveHotReloadMode,
    HasNativeFfi,
    HasLinkedNativeLibs,
    HasCustomGlobalAllocator,
    StageBAirIncomplete,
    UnhandledHostIo,
    ProgramTooLarge,
}

impl fmt::Display for InprocIneligibleReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            InprocIneligibleReason::NativeOnlyRequested => {
                write!(f, "native-only execution requested via BLAZE_INPROC=0")
            }
            InprocIneligibleReason::LiveHotReloadMode => {
                write!(f, "--live / --hot mode requires a resident native launcher process")
            }
            InprocIneligibleReason::HasNativeFfi => {
                write!(f, "program invokes C/native FFI symbols")
            }
            InprocIneligibleReason::HasLinkedNativeLibs => {
                write!(f, "program links external #[link] native libraries")
            }
            InprocIneligibleReason::HasCustomGlobalAllocator => {
                write!(f, "program installs a custom #[global_allocator]")
            }
            InprocIneligibleReason::StageBAirIncomplete => {
                write!(f, "program does not have a complete verified LIR entry closure")
            }
            InprocIneligibleReason::UnhandledHostIo => {
                write!(f, "program requests host I/O grants outside deterministic in-proc sandbox")
            }
            InprocIneligibleReason::ProgramTooLarge => {
                write!(f, "reachable Stage-B program exceeds the in-process budget")
            }
        }
    }
}

/// Sound eligibility verdict returned by [`is_pure_or_sandboxed_inproc_eligible`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FastRunEligibility {
    Eligible,
    Ineligible(InprocIneligibleReason),
}

/// Sound classifier determining whether a 1-shot run may execute directly in-process on
/// `blaze_lir::interp` without native codegen, `clonefile`, or `execve`.
pub fn is_pure_or_sandboxed_inproc_eligible(
    facts: &FastRunProgramFacts,
    policy: &FastRunPolicy,
) -> FastRunEligibility {
    if policy.mode == FastRunMode::NativeOnly {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::NativeOnlyRequested);
    }
    if facts.live_hot_reload {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::LiveHotReloadMode);
    }
    if facts.has_native_ffi {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::HasNativeFfi);
    }
    if facts.has_link_native_libs {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::HasLinkedNativeLibs);
    }
    if facts.has_custom_global_allocator {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::HasCustomGlobalAllocator);
    }
    if facts.has_unhandled_host_io {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::UnhandledHostIo);
    }
    if facts.functions > MAX_FUNCTIONS || facts.instructions > MAX_INSTRUCTIONS {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::ProgramTooLarge);
    }
    if !facts.stage_b_air_complete {
        return FastRunEligibility::Ineligible(InprocIneligibleReason::StageBAirIncomplete);
    }
    FastRunEligibility::Eligible
}

/// Exact reason an execution was routed to the native launcher instead of completing in-process.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeHandoffReason {
    Ineligible(InprocIneligibleReason),
    OutOfFuel { steps_executed: u64, max_steps: u64 },
    UnsupportedStageBOp { detail: &'static str },
}

impl fmt::Display for NativeHandoffReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            NativeHandoffReason::Ineligible(reason) => write!(f, "ineligible for in-proc fast-run: {reason}"),
            NativeHandoffReason::OutOfFuel { steps_executed, max_steps } => {
                write!(
                    f,
                    "in-proc Stage-B interpreter exhausted fuel ({steps_executed}/{max_steps} steps); handing off to native launcher"
                )
            }
            NativeHandoffReason::UnsupportedStageBOp { detail } => {
                write!(f, "in-proc Stage-B interpreter met unsupported op ({detail}); handing off to native launcher")
            }
        }
    }
}

/// Hard error that must never be swallowed or silently downgraded to a fallback (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FastRunError {
    InvalidModeEnv,
    FunctionIndexOverflow,
    ForceInprocRejected(NativeHandoffReason),
    UndefinedBehavior(UbKind),
    OutOfBounds,
    DirtySlotPatch(DirtySlotPatchError),
}

impl FastRunError {
    /// Static diagnostic for the command-line driver.
    pub const fn summary(self) -> &'static str {
        match self {
            FastRunError::FunctionIndexOverflow => "Stage-B function index exceeds 32 bits",
            FastRunError::InvalidModeEnv => {
                "invalid BLAZE_INPROC value (expected `auto`, `1`/`inproc`, or `0`/`native`)"
            }
            FastRunError::ForceInprocRejected(NativeHandoffReason::Ineligible(_)) => {
                "forced `--inproc` / `BLAZE_INPROC=1` rejected: program is not eligible for in-process Stage-B execution"
            }
            FastRunError::ForceInprocRejected(NativeHandoffReason::OutOfFuel { .. }) => {
                "forced `--inproc` / `BLAZE_INPROC=1` exhausted interpreter fuel limit"
            }
            FastRunError::ForceInprocRejected(NativeHandoffReason::UnsupportedStageBOp { .. }) => {
                "forced `--inproc` / `BLAZE_INPROC=1` encountered an unsupported Stage-B operation"
            }
            FastRunError::UndefinedBehavior(_) => {
                "in-process Stage-B execution detected undefined behavior"
            }
            FastRunError::OutOfBounds => {
                "in-process Stage-B execution detected out-of-bounds memory access"
            }
            FastRunError::DirtySlotPatch(_) => {
                "in-place BLZSLT01 dirty-slot CodeRecord patch failed"
            }
        }
    }
}

impl fmt::Display for FastRunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FastRunError::InvalidModeEnv | FastRunError::FunctionIndexOverflow => f.write_str(self.summary()),
            FastRunError::ForceInprocRejected(reason) => {
                write!(f, "forced in-process fast-run refused: {reason}")
            }
            FastRunError::UndefinedBehavior(ub) => {
                write!(f, "in-process Stage-B execution detected undefined behavior: {ub:?}")
            }
            FastRunError::OutOfBounds => {
                write!(f, "in-process Stage-B execution detected out-of-bounds memory access")
            }
            FastRunError::DirtySlotPatch(err) => write!(f, "{err}"),
        }
    }
}

/// Explicit causal counters recorded by [`FastRunGate`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FastRunMetrics {
    /// Runs completed directly in-process via `blaze_lir::interp` (`clonefile` & `execve` skipped).
    pub inproc_hits: u64,
    /// Runs deterministically routed to the native launcher (ineligible, `OutOfFuel`, or unsupported op).
    pub native_handoffs: u64,
    /// Number of `clonefile` operations bypassed (either in-proc execution or in-place slot patch).
    pub clonefile_skipped: u64,
    /// Number of `execve` child spawns bypassed via in-process execution.
    pub execve_skipped: u64,
    /// Number of dirty function slots patched in place via `BLZSLT01` `SlotTable`.
    pub dirty_slots_patched: u64,
    /// Total Stage-B interpreter steps executed across in-proc attempts.
    pub interp_steps: u64,
    /// Last recorded handoff reason when `native_handoffs > 0`.
    pub last_handoff_reason: Option<NativeHandoffReason>,
}

/// Verified LIR entry closure ready for zero-fork in-process execution.
pub struct StageBEntry<'a, C: CalleeProvider> {
    pub view: View<'a>,
    pub args: &'a [SimVal],
    pub callees: &'a C,
}

type Shared = SharedAlloc<'static>;
type Instance = (blaze_typeck::ItemKey, blaze_own::Vec<u8, Shared>);

/// The root has index zero. Each discovered callee gets the next function index.
/// RefId stays local to each caller. Only the external place is relocated.
pub struct StageBProgram<'a> {
    functions: Scratch<'a, blaze_lir::Func<Shared>>,
}

impl<'a> StageBProgram<'a> {
    /// Preserve lowering errors while widening local failures into the caller's error type.
    pub fn collect<E: From<FastRunError>>(
        root: blaze_ladder::run::special::RootRow<'_>,
        facts: &mut FastRunProgramFacts,
        shared: Shared,
        alloc: Alloc<'a>,
        mut lower: impl FnMut(blaze_typeck::ItemKey, &[u8])
            -> Result<Option<(BuiltLir<Shared>, blaze_own::Vec<Instance, Shared>)>, E>,
    ) -> Result<Option<Self>, E> {
        facts.stage_b_air_complete = false;
        // Borrow the root name directly. Only discovered declarations need owned storage.
        let mut work: Scratch<'_, Instance> = with alloc = alloc { Scratch::new() };
        let mut indices: ByHash<[u8; 32], usize, _> = ByHash::new_in(alloc);
        indices.insert(root.symbol.0, 0);
        let mut program = Self { functions: with alloc = alloc { Scratch::new() } };
        facts.functions = 1;
        while program.functions.len() < facts.functions {
            let (item, name) = match program.functions.len().checked_sub(1) {
                None => (root.tabled, root.name),
                Some(at) => {
                    let Some((item, name)) = work.get(at) else { return Ok(None) };
                    (*item, name.as_slice())
                }
            };
            let Some((mut body, mut declared)) = lower(item, name)? else {
                return Ok(None);
            };
            let view = body.func.view();
            facts.instructions = facts.instructions.saturating_add(view.len());
            if facts.instructions > MAX_INSTRUCTIONS {
                return Ok(None);
            }
            if !body.c_text.is_empty() || !body.c_statics.is_empty()
                || body.funcs.iter().any(|target| matches!(target, BuiltCallee::C { .. }))
            {
                facts.has_native_ffi = true;
                return Ok(None);
            }
            // No host addresses, indirect dispatch, or externally visible memory.
            let signature = view.sig(SigId(view.head.sig));
            if program.functions.is_empty() && (!signature.params.is_empty() || !signature.rets.is_empty()) {
                return Ok(None);
            }
            if !body.statics.is_empty() || !body.tls.is_empty() || !body.vtables.is_empty()
                || !view.data_relocs.is_empty()
                || view.slots.len() > 64
                || view.slots.iter().fold(0usize, |n, s| n.saturating_add(bstd::int::idx(s.size))) > MAX_FRAME_BYTES
                || !blaze_lir::interp::supports_body(view)
            {
                return Ok(None);
            }
            // Hash each declared name once, even when many references share the same callee.
            let mut declarations: ByHash<[u8; 32], usize, _> = ByHash::new_in(alloc);
            for (index, (_, bytes)) in declared.iter().enumerate() {
                let symbol = blaze_ladder::symbols::fn_symbol_of_name(bytes.as_slice());
                declarations.entry(symbol.0).or_insert(index);
            }
            for reference in body.func.refs.iter_mut() {
                if RefKind::from_word(reference.kind) != Some(RefKind::Func) {
                    return Ok(None);
                }
                let Some(&BuiltCallee::Symbol(symbol)) = body.funcs.get(bstd::int::idx(reference.place)) else {
                    return Ok(None);
                };
                let index = match indices.get(&symbol.0).copied() {
                    Some(index) => index,
                    None => {
                        let index = facts.functions;
                        facts.functions += 1;
                        if facts.functions > MAX_FUNCTIONS {
                            return Ok(None);
                        }
                        let Some(&decl) = declarations.get(&symbol.0) else {
                            return Ok(None);
                        };
                        // Later references use indices, so only the first takes the name.
                        let Some((key, bytes)) = declared.get_mut(decl) else { return Ok(None) };
                        let name = core::mem::replace(bytes, blaze_own::Vec::new_in(shared));
                        with alloc = alloc { work.push((*key, name)); }
                        indices.insert(symbol.0, index);
                        index
                    }
                };
                reference.place = u32::try_from(index)
                    .map_err(|_| FastRunError::FunctionIndexOverflow)?;
            }
            with alloc = alloc { program.functions.push(body.func); }
        }
        facts.stage_b_air_complete = program.closed();
        Ok(facts.stage_b_air_complete.then_some(program))
    }

    /// Local verification cannot check signatures across instance boundaries.
    fn closed(&self) -> bool {
        self.functions.iter().all(|function| {
            let view = function.view();
            (0..view.len()).filter(|&i| matches!(view.op(i), Op::Call | Op::TailCall)).all(|i| {
                let mut args = view.operands(i);
                let Some(target) = self.lookup_callee_from(view, args.reference()) else {
                    return false;
                };
                view.sig(args.sig()) == target.sig(SigId(target.head.sig))
            })
        })
    }

    pub fn entry(&self) -> StageBEntry<'_, Self> {
        StageBEntry { view: self.functions[0].view(), args: &[], callees: self }
    }

    pub fn bound_fuel(&self, policy: &mut FastRunPolicy) {
        // Every frame except the entry consumes at least one call instruction.
        let slots = self.functions.iter().map(|f| f.slots.len()).max().unwrap_or(0);
        if slots != 0 {
            policy.max_steps = policy.max_steps.min(MAX_SLOT_RECORDS / bstd::int::Cast::<usize, u64>::widen(slots) - 1);
        }
    }
}

impl CalleeProvider for StageBProgram<'_> {
    fn lookup_callee_from(&self, caller: View<'_>, id: RefId) -> Option<View<'_>> {
        let reference = caller.refs.get(id.index())?;
        if RefKind::from_word(reference.kind) != Some(RefKind::Func) {
            return None;
        }
        let view = self.functions.get(bstd::int::idx(reference.place))?.view();
        Some(view)
    }
}

/// Outcome of attempting to execute a program through [`FastRunGate`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FastRunExecution {
    /// Program completed cleanly inside the current process with zero `clonefile` and zero `execve`.
    CompletedInproc {
        exit_code: u8,
        return_values: [u128; 2],
        return_count: usize,
        report: EvalReport,
    },
    /// Program hit an explicit runtime trap inside the in-process interpreter; error is propagated,
    /// never silently re-executed or swallowed.
    TrappedInproc {
        trap_code: u32,
        report: EvalReport,
    },
    /// Deterministic handoff to native launcher; `had_side_effects` is always `false` because
    /// `EvalMem` is isolated and commits zero host mutations before returning.
    HandoffToNative {
        reason: NativeHandoffReason,
        had_side_effects: bool,
    },
}

/// Decision gate + in-process Stage-B runner with causal telemetry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FastRunGate {
    policy: FastRunPolicy,
    metrics: FastRunMetrics,
}

impl FastRunGate {
    /// Creates a new fast-run gate with `policy`.
    pub const fn new(policy: FastRunPolicy) -> Self {
        Self { policy, metrics: FastRunMetrics {
            inproc_hits: 0,
            native_handoffs: 0,
            clonefile_skipped: 0,
            execve_skipped: 0,
            dirty_slots_patched: 0,
            interp_steps: 0,
            last_handoff_reason: None,
        } }
    }

    /// Borrowed snapshot of causal counters.
    #[inline]
    pub const fn metrics(&self) -> FastRunMetrics {
        self.metrics
    }

    /// Mutable access to causal counters (used by native dirty-slot patcher).
    #[inline]
    pub fn metrics_mut(&mut self) -> &mut FastRunMetrics {
        &mut self.metrics
    }

    /// Evaluates eligibility and, when eligible with a verified `StageBEntry`, executes the entry
    /// directly via `blaze_lir::interp::eval_with_config`.
    pub fn run_or_handoff<C: CalleeProvider>(
        &mut self,
        facts: &FastRunProgramFacts,
        entry: Option<&StageBEntry<'_, C>>,
        alloc: Alloc<'_>,
    ) -> Result<FastRunExecution, FastRunError> {
        match is_pure_or_sandboxed_inproc_eligible(facts, &self.policy) {
            FastRunEligibility::Ineligible(reason) => {
                let handoff = NativeHandoffReason::Ineligible(reason);
                self.record_handoff(handoff);
                if self.policy.mode == FastRunMode::ForceInproc {
                    return Err(FastRunError::ForceInprocRejected(handoff));
                }
                return Ok(FastRunExecution::HandoffToNative {
                    reason: handoff,
                    had_side_effects: false,
                });
            }
            FastRunEligibility::Eligible => {}
        }

        let Some(stage_b) = entry else {
            let handoff = NativeHandoffReason::Ineligible(InprocIneligibleReason::StageBAirIncomplete);
            self.record_handoff(handoff);
            if self.policy.mode == FastRunMode::ForceInproc {
                return Err(FastRunError::ForceInprocRejected(handoff));
            }
            return Ok(FastRunExecution::HandoffToNative {
                reason: handoff,
                had_side_effects: false,
            });
        };

        self.execute_stage_b_inproc(stage_b, alloc)
    }

    /// Runs a verified Stage-B entry function directly on `blaze_lir::interp` under `self.policy`.
    pub fn execute_stage_b_inproc<C: CalleeProvider>(
        &mut self,
        entry: &StageBEntry<'_, C>,
        alloc: Alloc<'_>,
    ) -> Result<FastRunExecution, FastRunError> {
        let mut mem = LinearGuard::new(EvalMem::new(), |m: EvalMem| m.drop_with(alloc));
        let config = InterpConfig {
            max_steps: self.policy.max_steps,
            max_call_depth: self.policy.max_call_depth,
            strict_overflow_traps: false,
            check_slice_aliasing: true,
        };
        let report = eval_with_config(
            entry.view,
            entry.args,
            &mut mem,
            entry.callees,
            config,
            alloc,
        );
        self.metrics.interp_steps = self.metrics.interp_steps.saturating_add(report.steps_executed);

        match report.outcome {
            EvalOutcome::Returned(values, count) => {
                self.metrics.inproc_hits = self.metrics.inproc_hits.saturating_add(1);
                self.metrics.clonefile_skipped = self.metrics.clonefile_skipped.saturating_add(1);
                self.metrics.execve_skipped = self.metrics.execve_skipped.saturating_add(1);
                let exit_code = if count == 0 {
                    0
                } else {
                    u8::try_from(values[0]).unwrap_or(1)
                };
                Ok(FastRunExecution::CompletedInproc {
                    exit_code,
                    return_values: values,
                    return_count: count,
                    report,
                })
            }
            EvalOutcome::ReturnedValues(values, count) => {
                let mut scalar_bits = [0u128; 2];
                let checked_count = count.min(values.len()).min(scalar_bits.len());
                for (slot, value) in scalar_bits.iter_mut().zip(values.iter()).take(checked_count) {
                    match value {
                        SimVal::Scalar(bits) => *slot = *bits,
                        SimVal::Poison(ub) => return Err(FastRunError::UndefinedBehavior(*ub)),
                        SimVal::Uninit => {
                            return Err(FastRunError::UndefinedBehavior(UbKind::Uninitialized));
                        }
                        SimVal::Ptr { .. } | SimVal::Vec { .. } => {
                            let handoff = NativeHandoffReason::UnsupportedStageBOp {
                                detail: "non-scalar entry return value",
                            };
                            self.record_handoff(handoff);
                            if self.policy.mode == FastRunMode::ForceInproc {
                                return Err(FastRunError::ForceInprocRejected(handoff));
                            }
                            return Ok(FastRunExecution::HandoffToNative {
                                reason: handoff,
                                had_side_effects: false,
                            });
                        }
                    }
                }
                self.metrics.inproc_hits = self.metrics.inproc_hits.saturating_add(1);
                self.metrics.clonefile_skipped = self.metrics.clonefile_skipped.saturating_add(1);
                self.metrics.execve_skipped = self.metrics.execve_skipped.saturating_add(1);
                let exit_code = if checked_count == 0 {
                    0
                } else {
                    u8::try_from(scalar_bits[0]).unwrap_or(1)
                };
                Ok(FastRunExecution::CompletedInproc {
                    exit_code,
                    return_values: scalar_bits,
                    return_count: checked_count,
                    report,
                })
            }
            EvalOutcome::Trapped(code) => {
                self.metrics.inproc_hits = self.metrics.inproc_hits.saturating_add(1);
                self.metrics.clonefile_skipped = self.metrics.clonefile_skipped.saturating_add(1);
                self.metrics.execve_skipped = self.metrics.execve_skipped.saturating_add(1);
                Ok(FastRunExecution::TrappedInproc { trap_code: code, report })
            }
            EvalOutcome::ArithTrap => {
                self.metrics.inproc_hits = self.metrics.inproc_hits.saturating_add(1);
                self.metrics.clonefile_skipped = self.metrics.clonefile_skipped.saturating_add(1);
                self.metrics.execve_skipped = self.metrics.execve_skipped.saturating_add(1);
                Ok(FastRunExecution::TrappedInproc { trap_code: 101, report })
            }
            EvalOutcome::UndefinedBehavior(ub) => Err(FastRunError::UndefinedBehavior(ub)),
            EvalOutcome::OutOfBounds => Err(FastRunError::OutOfBounds),
            EvalOutcome::OutOfFuel => {
                let handoff = NativeHandoffReason::OutOfFuel {
                    steps_executed: report.steps_executed,
                    max_steps: self.policy.max_steps,
                };
                self.record_handoff(handoff);
                if self.policy.mode == FastRunMode::ForceInproc {
                    return Err(FastRunError::ForceInprocRejected(handoff));
                }
                Ok(FastRunExecution::HandoffToNative {
                    reason: handoff,
                    had_side_effects: false,
                })
            }
            EvalOutcome::EvalFailed(detail) => {
                let handoff = NativeHandoffReason::UnsupportedStageBOp { detail };
                self.record_handoff(handoff);
                if self.policy.mode == FastRunMode::ForceInproc {
                    return Err(FastRunError::ForceInprocRejected(handoff));
                }
                Ok(FastRunExecution::HandoffToNative {
                    reason: handoff,
                    had_side_effects: false,
                })
            }
        }
    }

    fn record_handoff(&mut self, reason: NativeHandoffReason) {
        self.metrics.native_handoffs = self.metrics.native_handoffs.saturating_add(1);
        self.metrics.last_handoff_reason = Some(reason);
    }
}

// ---------------------------------------------------------------------------
// In-Place Dirty-Slot CodeRecord Patching (`BLZSLT01` SlotTable)
// ---------------------------------------------------------------------------

/// Typed hard failure during in-place `BLZSLT01` dirty-slot patching (Rule 3).
/// Normal structural/ABI/slot-capacity mismatches return `DirtySlotPatchOutcome::RequiresFullLink`
/// rather than aborting the run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirtySlotPatchError {
    Export(ExportError),
}

impl fmt::Display for DirtySlotPatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DirtySlotPatchError::Export(err) => write!(f, "BLZSLT01 dirty-slot patch failed: {err}"),
        }
    }
}

/// Request carrying a baseline binary image buffer, its decoded `BLZSLT01` [`SlotTable`], and the
/// candidate updated `CodeRecord`s to patch in place without `clonefile`.
pub struct DirtySlotPatchRequest<'img, 'rec> {
    pub image: &'img mut [u8],
    pub slots: &'rec SlotTable<'rec>,
    pub records: &'rec [(Symbol, RecordView<'rec>)],
}

/// Result of [`patch_dirty_code_records`].
pub enum DirtySlotPatchOutcome<'a> {
    /// Zero dirty slots differed from the baseline `BLZSLT01` metadata (and image identity passed).
    AlreadyUpToDate,
    /// Patched ONLY the dirty function slot spans in place with zero `clonefile`.
    PatchedInPlace {
        patched_slots: usize,
        bytes_written: usize,
        skipped_clonefile: bool,
        updated_slots: Covariant<'a, CapBox<SlotTable<'a>>>,
    },
    /// Structural/ABI/capacity change requires a full link (never corrupts `image`).
    RequiresFullLink {
        reason: DeltaRefusal,
    },
}

/// Status returned by [`try_patch_dirty_code_records`] at the `blaze run` native handoff seam.
pub enum DirtySlotPatchStatus<'a> {
    NoBaselineSlots,
    Outcome(DirtySlotPatchOutcome<'a>),
}

/// Patches ONLY dirty `CodeRecord` slots inside `image` using a `BLZSLT01` [`SlotTable`]
/// (skipping `clonefile` and full relinking on 1-function edits).
pub fn patch_dirty_code_records<'a>(
    image: &mut [u8],
    slots: &SlotTable<'_>,
    records: &[(Symbol, RecordView<'_>)],
    metrics: &mut FastRunMetrics,
    alloc: Alloc<'a>,
) -> Result<DirtySlotPatchOutcome<'a>, DirtySlotPatchError> {
    if slots.commit_state() == PatchCommitState::InProgress {
        return Ok(DirtySlotPatchOutcome::RequiresFullLink {
            reason: DeltaRefusal::PatchInProgress,
        });
    }

    // Reject duplicate symbols BEFORE filtering unchanged records so duplicates cannot hide.
    let mut seen_symbols = with alloc = alloc { Scratch::with_capacity(records.len()) };
    for &(symbol, _) in records {
        with alloc = alloc { seen_symbols.push(symbol); }
    }
    seen_symbols.sort_unstable();
    if let Some(dup) = seen_symbols.windows(2).find(|w| w[0] == w[1]) {
        return Ok(DirtySlotPatchOutcome::RequiresFullLink {
            reason: DeltaRefusal::RelocLayoutChanged { symbol: dup[0] },
        });
    }
    drop(seen_symbols);

    let has_meta = slots.has_full_meta();
    let mut edits = with alloc = alloc { Scratch::with_capacity(records.len()) };
    for &(symbol, record) in records {
        let Ok(slot_idx) = slots.slots().binary_search_by_key(&symbol, |s| s.symbol) else {
            return Ok(DirtySlotPatchOutcome::RequiresFullLink {
                reason: DeltaRefusal::FunctionNotInSlots { symbol },
            });
        };
        let slot = &slots.slots()[slot_idx];
        if has_meta && slots.slot_meta(slot_idx).map_or(false, |meta| raw_record_digest(record.bytes()) == meta.record_digest) {
            continue;
        }
        let abi_hash = compute_record_abi_hash(symbol, record, None);
        if abi_hash != slot.abi_hash {
            return Ok(DirtySlotPatchOutcome::RequiresFullLink {
                reason: DeltaRefusal::AbiMismatch {
                    symbol,
                    expected: slot.abi_hash,
                    actual: abi_hash,
                },
            });
        }
        with alloc = alloc { edits.push(PatchEdit { symbol, record, abi_hash }); }
    }

    // Always validate baseline image length and Mach-O/ELF UUID even when `edits` is empty.
    let planned = plan_records_par_incremental_patch_checked(
        image,
        slots,
        edits.as_slice(),
        alloc,
        &SequentialExportRunner,
    )
    .map_err(DirtySlotPatchError::Export)?;

    match planned {
        IncrementalPatchResult::Patched(batch) => {
            if edits.is_empty() {
                metrics.clonefile_skipped = metrics.clonefile_skipped.saturating_add(1);
                return Ok(DirtySlotPatchOutcome::AlreadyUpToDate);
            }
            apply_patch_batch_to_slice(image, &batch).map_err(DirtySlotPatchError::Export)?;
            let patched_slots = batch.patched_atoms;
            let bytes_written = batch.bytes().len();
            metrics.dirty_slots_patched = metrics
                .dirty_slots_patched
                .saturating_add(u64::try_from(patched_slots).unwrap_or(u64::MAX));
            metrics.clonefile_skipped = metrics.clonefile_skipped.saturating_add(1);
            Ok(DirtySlotPatchOutcome::PatchedInPlace {
                patched_slots,
                bytes_written,
                skipped_clonefile: true,
                updated_slots: with alloc = alloc { Covariant::new(CapBox::new(batch.updated_slots), alloc) },
            })
        }
        IncrementalPatchResult::RequiresFullLink(reason) => {
            Ok(DirtySlotPatchOutcome::RequiresFullLink { reason })
        }
    }
}

/// Optional live entry point invoked at the native launcher handoff seam inside `engine_start.rs`.
pub fn try_patch_dirty_code_records<'a>(
    request: Option<DirtySlotPatchRequest<'_, '_>>,
    metrics: &mut FastRunMetrics,
    alloc: Alloc<'a>,
) -> Result<DirtySlotPatchStatus<'a>, FastRunError> {
    let Some(req) = request else {
        return Ok(DirtySlotPatchStatus::NoBaselineSlots);
    };
    patch_dirty_code_records(req.image, req.slots, req.records, metrics, alloc)
        .map(DirtySlotPatchStatus::Outcome)
        .map_err(FastRunError::DirtySlotPatch)
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BuiltCallee, BuiltLir, DeltaRefusal, DirtySlotPatchOutcome, FastRunError,
        FastRunExecution, FastRunGate, FastRunMetrics, FastRunMode, FastRunPolicy,
        FastRunProgramFacts, InprocIneligibleReason, NativeHandoffReason, Op, RefKind,
        Shared, SimVal, SlotTable, StageBEntry, StageBProgram, Symbol, patch_dirty_code_records,
    };
    use blaze_lir::interp::NoCallees;
    use blaze_export::{
        Entry, Panic, Platform, RecordFunction, RecordsProgramIn, Tier, TierEmitted,
        encode_record, export_records_with_slots, read_record, seal_record,
    };
    use blaze_lir::builder::{Builder, Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv};
    use blaze_lir::{Flags, IntCond, Ty};
    use blaze_own::testing::heap;

    /// Builds a verified Stage-B LIR function returning `a + b` (1-shot eligible fast-path case).
    fn build_stage_b_add(alloc: Alloc<'_>) -> blaze_lir::VerifiedFunc<Alloc<'_>> {
        let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        let sum = b.binary(Op::Add, Flags::NONE, a, c);
        b.ret(&[sum]);
        b.finish_verified().unwrap_or_else(|err| panic!("verified Stage-B add: {err:?}"))
    }

    /// Builds a verified Stage-B LIR countdown loop (`for i in 0..limit`) to test `OutOfFuel` handoff.
    fn build_stage_b_loop(alloc: Alloc<'_>) -> blaze_lir::VerifiedFunc<Alloc<'_>> {
        let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let loop_bb = b.create_block(BlockKind::Normal);
        let exit_bb = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let limit = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((loop_bb, &[zero]));

        b.begin(loop_bb);
        let i = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let next = b.binary(Op::Add, Flags::NONE, i, one);
        let cont = b.icmp(IntCond::Ult, next, limit);
        b.br(Flags::NONE, cont, (loop_bb, &[next]), (exit_bb, &[next]));

        b.begin(exit_bb);
        let final_i = b.param(Ty::I64);
        b.ret(&[final_i]);
        b.finish_verified().unwrap_or_else(|err| panic!("verified Stage-B loop: {err:?}"))
    }

    fn eligible_facts() -> FastRunProgramFacts {
        FastRunProgramFacts {
            has_native_ffi: false,
            has_link_native_libs: false,
            has_custom_global_allocator: false,
            stage_b_air_complete: true,
            live_hot_reload: false,
            has_unhandled_host_io: false,
            functions: 1,
            instructions: 16,
        }
    }

    fn verified_body(
        b: Builder<Shared>, funcs: blaze_own::Vec<BuiltCallee, Shared>, shared: Shared,
    ) -> BuiltLir<Shared> {
        use blaze_own::Vec;

        BuiltLir {
            func: b.finish_verified().unwrap_or_else(|err| panic!("verified function: {err:?}")).into_func(),
            funcs,
            statics: Vec::new_in(shared),
            c_statics: Vec::new_in(shared),
            vtables: Vec::new_in(shared),
            vtable_data: Vec::new_in(shared),
            tls: Vec::new_in(shared),
            traps: Vec::new_in(shared),
            c_text: Vec::new_in(shared),
        }
    }

    #[test]
    fn incomplete_shapes_never_admit_a_verified_unit_entry() -> Result<(), FastRunError> {
        use blaze_ladder::run::special::RootRow;
        use blaze_ladder::symbols::fn_symbol_of_name;
        use blaze_lir::ty::Scalar;
        use blaze_own::Vec;
        use blaze_typeck::ItemKey;

        let shared = heap().shared();
        let alloc = heap().alloc();
        for ty in [
            Ty::F16,
            Ty::vector(Scalar::I32, 16).unwrap_or_else(|| panic!("512 bits")),
            Ty::vector(Scalar::I1, 8).unwrap_or_else(|| panic!("packed predicates")),
        ] {
            let root = RootRow { tabled: ItemKey(1), name: b"main", symbol: fn_symbol_of_name(b"main") };
            let mut facts = FastRunProgramFacts { stage_b_air_complete: true, ..Default::default() };
            let program = StageBProgram::collect::<FastRunError>(root, &mut facts, shared, alloc, |_, _| {
                let mut b = Builder::new_in(64, shared);
                let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                if ty == Ty::F16 {
                    let x = b.fconst(ty, 0);
                    let _ = b.binary(Op::Fadd, Flags::NONE, x, x);
                } else {
                    let mut v = b.uninit(ty);
                    let one = b.iconst(ty.lane(), 1);
                    for i in 0..ty.lanes() {
                        v = b.insert(v, one, i);
                    }
                    let _ = b.extract(v, 0);
                }
                b.ret(&[]);
                Ok(Some((verified_body(b, Vec::new_in(shared), shared), Vec::new_in(shared))))
            })?;
            assert!(program.is_none(), "{ty:?}");
            assert!(!facts.stage_b_air_complete, "{ty:?}");
        }
        Ok(())
    }

    #[test]
    fn checked_unit_entry_resolves_reachable_air_and_runs_without_native() -> Result<(), FastRunError> {
        use blaze_ladder::run::special::RootRow;
        use blaze_ladder::symbols::fn_symbol_of_name;
        use blaze_own::Vec;
        use blaze_typeck::ItemKey;

        let shared = heap().shared();
        let alloc = heap().alloc();
        let root = RootRow { tabled: ItemKey(1), name: b"main", symbol: fn_symbol_of_name(b"main") };
        let mut facts = FastRunProgramFacts::default();
        let mut visited = 0;
        let Some(program) = StageBProgram::collect::<FastRunError>(root, &mut facts, shared, alloc, |item, name| {
            visited += 1;
            let mut b: Builder<Shared> = Builder::new_in(64, shared);
            let mut funcs = Vec::new_in(shared);
            let mut declared = Vec::new_in(shared);
            let helper = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            let entry = b.create_block(BlockKind::Normal);
            if item == ItemKey(1) {
                assert_eq!(name, b"main");
                let main = b.sig(Conv::C, Variadic::No, &[], &[]);
                b.set_signature(main);
                b.begin(entry);
                let target = b.reference(RefKind::Func, 0);
                let result = b.call(Flags::NONE, target, helper, &[]);
                let expected = b.iconst(Ty::I64, 42);
                let equal = b.icmp(IntCond::Eq, result, expected);
                b.assume(equal);
                b.ret(&[]);
                funcs.push(BuiltCallee::Symbol(fn_symbol_of_name(b"answer")));
                let mut bytes = Vec::new_in(shared);
                bytes.extend_from_slice(b"answer");
                declared.push((ItemKey(2), bytes));
            } else {
                assert_eq!(item, ItemKey(2));
                assert_eq!(name, b"answer");
                b.set_signature(helper);
                b.begin(entry);
                let value = b.iconst(Ty::I64, 42);
                b.ret(&[value]);
            }
            Ok(Some((verified_body(b, funcs, shared), declared)))
        })? else { panic!("expected complete AIR") };
        assert_eq!(visited, 2);
        assert!(facts.stage_b_air_complete);
        assert_eq!(facts.functions, 2);
        assert_eq!(facts.instructions, 7);
        let mut gate = FastRunGate::new(FastRunPolicy::auto_default());
        let result = gate.run_or_handoff(&facts, Some(&program.entry()), alloc)?;
        assert!(matches!(result, FastRunExecution::CompletedInproc { exit_code: 0, return_count: 0, .. }));
        assert_eq!(gate.metrics().inproc_hits, 1);
        assert_eq!(gate.metrics().native_handoffs, 0);
        Ok(())
    }

    /// Rule-23 causal test:
    /// 1. Eligible 1-shot Stage-B program executes via in-process fast-path (`inproc_hits == 1`,
    ///    `clonefile_skipped == 1`, `execve_skipped == 1`, zero `native_handoffs`).
    /// 2. Native-FFI program deterministically routes to native launcher (`inproc_hits == 0`,
    ///    exact `Ineligible(HasNativeFfi)` reason recorded).
    /// 3. `OutOfFuel` program deterministically hands off to native launcher (`inproc_hits == 0`,
    ///    `had_side_effects == false`, exact `OutOfFuel` reason recorded).
    #[test]
    fn fast_run_gate_inproc_hit_vs_ffi_and_out_of_fuel_handoffs() -> Result<(), FastRunError> {
        let alloc = heap().alloc();

        // 1. Eligible 1-shot Stage-B program executes in-process with zero clonefile / execve.
        let add_fn = build_stage_b_add(alloc);
        let add_args = [SimVal::Scalar(19), SimVal::Scalar(23)];
        let entry = StageBEntry {
            view: add_fn.view(),
            args: &add_args,
            callees: &NoCallees,
        };
        let mut gate = FastRunGate::new(FastRunPolicy::auto_default());
        let exec = gate
            .run_or_handoff(&eligible_facts(), Some(&entry), alloc)?;
        match exec {
            FastRunExecution::CompletedInproc { exit_code, return_values, return_count, report } => {
                assert_eq!(exit_code, 42);
                assert_eq!(return_count, 1);
                assert_eq!(return_values[0], 42);
                assert!(report.steps_executed > 0);
            }
            other => panic!("expected CompletedInproc, got {other:?}"),
        }
        let metrics = gate.metrics();
        assert_eq!(metrics.inproc_hits, 1, "causal: eligible run must hit in-proc fast path");
        assert_eq!(metrics.clonefile_skipped, 1, "causal: in-proc fast path skips clonefile");
        assert_eq!(metrics.execve_skipped, 1, "causal: in-proc fast path skips execve");
        assert_eq!(metrics.native_handoffs, 0);
        assert_eq!(metrics.last_handoff_reason, None);

        // 2. Native-FFI program deterministically routes to native launcher with exact reason.
        let mut ffi_facts = eligible_facts();
        ffi_facts.has_native_ffi = true;
        let mut ffi_gate = FastRunGate::new(FastRunPolicy::auto_default());
        let ffi_exec = ffi_gate
            .run_or_handoff(&ffi_facts, Some(&entry), alloc)?;
        assert_eq!(
            ffi_exec,
            FastRunExecution::HandoffToNative {
                reason: NativeHandoffReason::Ineligible(InprocIneligibleReason::HasNativeFfi),
                had_side_effects: false,
            }
        );
        assert_eq!(ffi_gate.metrics().inproc_hits, 0, "causal: FFI run must never execute in-proc");
        assert_eq!(ffi_gate.metrics().native_handoffs, 1);
        assert_eq!(
            ffi_gate.metrics().last_handoff_reason,
            Some(NativeHandoffReason::Ineligible(InprocIneligibleReason::HasNativeFfi))
        );

        // 3. Tight-fuel loop hits OutOfFuel and deterministically hands off with zero side effects.
        let loop_fn = build_stage_b_loop(alloc);
        let loop_args = [SimVal::Scalar(1_000)];
        let loop_entry = StageBEntry {
            view: loop_fn.view(),
            args: &loop_args,
            callees: &NoCallees,
        };
        let tight_policy = FastRunPolicy {
            mode: FastRunMode::Auto,
            max_steps: 40,
            max_call_depth: 16,
        };
        let mut fuel_gate = FastRunGate::new(tight_policy);
        let fuel_exec = fuel_gate
            .run_or_handoff(&eligible_facts(), Some(&loop_entry), alloc)?;
        match fuel_exec {
            FastRunExecution::HandoffToNative {
                reason: NativeHandoffReason::OutOfFuel { steps_executed, max_steps },
                had_side_effects,
            } => {
                assert_eq!(max_steps, 40);
                assert!(steps_executed >= 40);
                assert!(!had_side_effects);
            }
            other => panic!("expected HandoffToNative(OutOfFuel), got {other:?}"),
        }
        assert_eq!(fuel_gate.metrics().inproc_hits, 0, "causal: OutOfFuel must not count as inproc hit");
        assert_eq!(fuel_gate.metrics().native_handoffs, 1);

        // 4. ForceInproc refuses ineligible or OutOfFuel runs loudly (Rule 3).
        let mut forced_gate = FastRunGate::new(FastRunPolicy::with_mode(FastRunMode::ForceInproc));
        assert_eq!(
            forced_gate.run_or_handoff(&ffi_facts, Some(&entry), alloc),
            Err(FastRunError::ForceInprocRejected(NativeHandoffReason::Ineligible(
                InprocIneligibleReason::HasNativeFfi
            )))
        );
        Ok(())
    }

    /// Causal test for in-place dirty-slot `CodeRecord` patching over `BLZSLT01` `SlotTable`:
    /// 1-function edit patches ONLY that 1 dirty slot in place (`patched_slots == 1`,
    /// `skipped_clonefile == true`) and leaves an unchanged re-run as `AlreadyUpToDate`.
    #[test]
    fn patch_dirty_code_records_updates_single_slot_in_place_without_clonefile() {
        let alloc = heap().alloc();
        let main_sym = Symbol::of_name("fast_run_patch_main");
        let helper_sym = Symbol::of_name("fast_run_patch_helper");

        let make_a64_leaf_record = |imm: u16| with alloc = alloc {
            // `mov w0, #imm; ret` (8 bytes of AArch64 machine code, zero external relocs).
            let mut emitted = TierEmitted::new_in(alloc);
            let mov_w0 = 0x5280_0000u32 | (u32::from(imm) << 5);
            let ret_ins = 0xD65F_03C0u32;
            emitted.code.extend_from_slice(&mov_w0.to_le_bytes());
            emitted.code.extend_from_slice(&ret_ins.to_le_bytes());
            let sealed = seal_record(emitted).unwrap_or_else(|err| panic!("seal AArch64 leaf record: {err:?}"));
            encode_record(&sealed, alloc)
        };
        let main_rec_bytes = make_a64_leaf_record(0);
        let helper_v1_bytes = make_a64_leaf_record(7);
        let helper_v2_bytes = make_a64_leaf_record(99);

        let main_view = read_record(main_rec_bytes.as_slice()).unwrap_or_else(|err| panic!("read main record: {err:?}"));
        let helper_v1_view = read_record(helper_v1_bytes.as_slice()).unwrap_or_else(|err| panic!("read helper v1 record: {err:?}"));
        let helper_v2_view = read_record(helper_v2_bytes.as_slice()).unwrap_or_else(|err| panic!("read helper v2 record: {err:?}"));

        let fns = [
            RecordFunction { symbol: main_sym, record: main_view, tier: Tier::Fast },
            RecordFunction { symbol: helper_sym, record: helper_v1_view, tier: Tier::Fast },
        ];
        let prog = RecordsProgramIn {
            name: "fast-run-slot-patch",
            functions: &fns,
            data: &[],
            entry: Entry::CMain { main: main_sym },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };

        let mut image = with alloc = alloc { blaze_tool_rt::guarded::Scratch::new() };
        let (_, maybe_slots) = with alloc = alloc {
            export_records_with_slots(&prog, Platform::MacosArm64, &mut image)
        }.unwrap_or_else(|err| panic!("baseline Mach-O export with BLZSLT01 slots: {err:?}"));
        let Some(baseline_slots) = maybe_slots else { panic!("expected a baseline SlotTable") };
        let encoded_slots = with alloc = alloc { baseline_slots.encode() }.unwrap_or_else(|err| panic!("encode BLZSLT01: {err:?}"));
        let encoded_slots = blaze_ladder::Covariant::new(encoded_slots, alloc);
        let decoded_slots = SlotTable::decode(encoded_slots.as_slice(), alloc).unwrap_or_else(|err| panic!("decode BLZSLT01: {err:?}"));

        // Patch 1 dirty function (`helper_sym` v1 -> v2) while passing unchanged `main_sym` too.
        let mut metrics = FastRunMetrics::default();
        let outcome = patch_dirty_code_records(
            image.as_mut_slice(),
            &decoded_slots,
            &[(main_sym, main_view), (helper_sym, helper_v2_view)],
            &mut metrics,
            alloc,
        )
        .unwrap_or_else(|err| panic!("in-place dirty-slot patch: {err:?}"));

        let updated_slots = match outcome {
            DirtySlotPatchOutcome::PatchedInPlace {
                patched_slots,
                bytes_written,
                skipped_clonefile,
                updated_slots,
            } => {
                assert_eq!(patched_slots, 1, "causal: only the 1 dirty function slot must be patched");
                assert!(bytes_written > 0 && bytes_written < image.len());
                assert!(skipped_clonefile, "causal: in-place slot patch must skip clonefile");
                updated_slots
            }
            DirtySlotPatchOutcome::AlreadyUpToDate => panic!("expected PatchedInPlace, got AlreadyUpToDate"),
            DirtySlotPatchOutcome::RequiresFullLink { reason } => {
                panic!("unexpected RequiresFullLink for same-size 1-fn edit: {reason}")
            }
        };
        assert_eq!(metrics.dirty_slots_patched, 1);
        assert_eq!(metrics.clonefile_skipped, 1);

        // Re-applying identical records against `updated_slots` is a zero-write `AlreadyUpToDate`.
        let second = patch_dirty_code_records(
            image.as_mut_slice(),
            &updated_slots,
            &[(main_sym, main_view), (helper_sym, helper_v2_view)],
            &mut metrics,
            alloc,
        )
        .unwrap_or_else(|err| panic!("idempotent dirty-slot check: {err:?}"));
        assert!(matches!(second, DirtySlotPatchOutcome::AlreadyUpToDate));
        assert_eq!(metrics.dirty_slots_patched, 1);

        // Corrupted/truncated image must NEVER falsely report `AlreadyUpToDate`.
        let mut empty_image: [u8; 0] = [];
        let mismatched = patch_dirty_code_records(
            &mut empty_image,
            &updated_slots,
            &[(main_sym, main_view), (helper_sym, helper_v2_view)],
            &mut metrics,
            alloc,
        )
        .unwrap_or_else(|err| panic!("image mismatch degrades cleanly to RequiresFullLink: {err:?}"));
        assert!(matches!(
            mismatched,
            DirtySlotPatchOutcome::RequiresFullLink { reason: DeltaRefusal::ImageMismatch }
        ));
    }
}
