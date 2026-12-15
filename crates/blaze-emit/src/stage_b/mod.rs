//! Stage B CPU release optimization pipeline on verified AIR/LIR (`-O2` / `-O3`).
//!
//! Strictly bounded `#![no_std]` and `#![blaze::sans_io]` passes wired directly
//! into the release export path through [`optimize_stage_b_pipeline`]:
//!
//! 1. [`pgo_inline_outline`]: PGO-guided hot inlining (consuming normalized `BPG3` counts with
//!    static loop-depth + cold/panic heuristics) and cold/panic basic-block outlining.
//! 2. [`egraph_bce`]: Strictly bounded linear-time acyclic E-Graph algebraic simplifier +
//!    bit-exact known-bits (`ones`/`zeros`), integer interval, and SCEV loop-trip bounds-check
//!    elimination (`bce_hoist` / `bce_eliminated`).
//! 3. [`cpu_autovec`]: Inner-loop (`NEON` 128-bit & `AVX2` 256-bit) and straight-line SLP CPU
//!    auto-vectorizer using [`cpu_autovec::PresburgerDependenceOracle`].
//! Rust heap and stack optimization runs after hot inlining.
#![blaze::sans_io]

use core::fmt;

use blaze_lir::func::{BlockKind, RefId, SigId, SlotId};
use blaze_lir::op::{Field, Layout, Target};
use blaze_lir::{
    Block, Flags, FloatCond, Func, IntCond, Op, Scalar, Ty, Value, VerifyError, View, verify_in,
};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_tier::Arch;

pub mod cpu_autovec;
pub mod egraph_bce;
pub mod interp;
#[cfg(test)]
mod progen;
mod rule_data;
mod verified_rules;
pub mod pgo_inline_outline;
pub mod rust_mem_opt;

#[cfg(test)]
mod dst_tests;

pub use cpu_autovec::{
    AffineAccess, AutovecFuel, AutovecStats, DependenceVerdict, LoopDependenceOracle,
    PresburgerDependenceOracle, TargetSimdWidth,
};
pub use egraph_bce::{EgraphBceFuel, EgraphBceStats};
pub use pgo_inline_outline::{
    BlockWeight, BranchWeight, CallSiteWeight, CalleeInfo, CalleeProvider, NoCallees,
    OutlinedHelper, OutlinedKind, PgoInlineOutlineConfig, PgoProfileView,
    SliceCalleeProvider, drop_outlined_helpers,
};
pub use rust_mem_opt::{RustMemOptConfig, RustMemOptOutput, RustMemOptStats};

/// Sentinel value for unset indices in pass-local tables.
pub(crate) const NONE_U32: u32 = u32::MAX;

/// Optimization tier for Stage B CPU codegen.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum OptLevel {
    /// No Stage B optimization passes.
    O0,
    /// Bounded E-Graph algebraic simplification + known-bits BCE only.
    O1,
    /// Full release pipeline: PGO hot-inline + E-Graph/BCE + NEON/AVX2 auto-vec/SLP + cold outline.
    O2,
    /// Aggressive release pipeline with wider E-Graph/inlining budgets and SLP + loop vectorization.
    O3,
}

/// Configuration for the Stage B CPU optimization pipeline.
pub struct StageBOptConfig<'a, D: LoopDependenceOracle = PresburgerDependenceOracle, C: CalleeProvider = NoCallees> {
    pub opt_level: OptLevel,
    pub simd_width: TargetSimdWidth,
    pub egraph_fuel: EgraphBceFuel,
    pub autovec_fuel: AutovecFuel,
    pub pgo_config: PgoInlineOutlineConfig,
    pub rust_mem_config: RustMemOptConfig,
    pub pgo_profile: PgoProfileView<'a>,
    pub dependence_oracle: D,
    pub callees: C,
}

impl Default for StageBOptConfig<'static, PresburgerDependenceOracle, NoCallees> {
    fn default() -> Self {
        Self::for_arch(Arch::Arm64, OptLevel::O3)
    }
}

impl StageBOptConfig<'static, PresburgerDependenceOracle, NoCallees> {
    /// Builds the default `-O2`/`-O3` pipeline config for target `arch`.
    pub fn for_arch(arch: Arch, opt_level: OptLevel) -> Self {
        let simd_width = TargetSimdWidth::for_arch(arch);
        let egraph_fuel = match opt_level {
            OptLevel::O3 => EgraphBceFuel::aggressive(),
            OptLevel::O0 | OptLevel::O1 | OptLevel::O2 => EgraphBceFuel::default(),
        };
        let pgo_config = match opt_level {
            OptLevel::O3 => PgoInlineOutlineConfig::aggressive(),
            OptLevel::O0 | OptLevel::O1 | OptLevel::O2 => PgoInlineOutlineConfig::default(),
        };
        Self {
            opt_level,
            simd_width,
            egraph_fuel,
            autovec_fuel: AutovecFuel::default(),
            pgo_config,
            rust_mem_config: RustMemOptConfig::default(),
            pgo_profile: PgoProfileView::default(),
            dependence_oracle: PresburgerDependenceOracle,
            callees: NoCallees,
        }
    }
}

/// Aggregate counters across all Stage B CPU optimization passes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageBOptStats {
    pub egraph_rewrites_applied: u32,
    pub verified_rules_applied: u32,
    pub bce_checks_eliminated: u32,
    pub colored_branch_facts_used: u32,
    pub treewidth_dp_extractions: u32,
    pub treewidth_dp_cost_saved: u32,
    pub treewidth_dp_fallbacks: u32,
    pub autovec_loops_vectorized: u32,
    pub autovec_slp_packs: u32,
    pub pgo_hot_inlines: u32,
    pub cold_blocks_outlined: u32,
    pub heap2stack_eliminated: u32,
    pub heapfwd_eliminated: u32,
    pub stackcolor_slots_merged: u32,
    pub stackcolor_bytes_saved: u32,
    pub tagphi_promoted: u32,
    pub bump_rewrites: u32,
    pub slicecmp_inlined: u32,
    pub switch_lut_emitted: u32,
    pub fastpath_splits: u32,
    pub sese_cold_outlined: u32,
}

/// Result of running the Stage B CPU optimization pipeline.
pub struct StageBOptOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: StageBOptStats,
    /// First block index in `func` belonging to the outlined `.text.unlikely` cold tail, if any.
    pub cold_tail_start: Option<u32>,
    /// Helper bodies for the synthesized references in `func`.
    pub outlined_helpers: Vec<OutlinedHelper<'a>>,
}

impl<'a> StageBOptOutput<'a> {
    /// Releases the helper bodies when the caller will handle their references separately.
    pub fn drop_helpers_with(self, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
        drop_outlined_helpers(self.outlined_helpers, alloc);
        self.func
    }
}

/// Typed error returned if a Stage B pass produces unverifiable IR or exceeds a structural bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageBOptError {
    Verify { pass: &'static str, error: VerifyError },
    Malformed { pass: &'static str, detail: &'static str },
}

impl fmt::Display for StageBOptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Verify { pass, error } => {
                write!(f, "Stage B pass `{pass}` broke LIR verification: {error}")
            }
            Self::Malformed { pass, detail } => {
                write!(f, "Stage B pass `{pass}` encountered malformed IR: {detail}")
            }
        }
    }
}

impl core::error::Error for StageBOptError {}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageBPassToggles {
    pub verify_each_pass: bool,
    pub disable_pgo_inline: bool,
    pub disable_rust_mem: bool,
    pub disable_egraph_bce: bool,
    pub disable_autovec: bool,
    pub disable_cold_outline: bool,
}

impl StageBPassToggles {
    /// Decode caller-supplied environment values. Pass names are comma or whitespace separated.
    pub fn from_env_values(verify_each_pass: Option<&str>, opt_disable: Option<&str>) -> Self {
        let mut toggles = Self {
            verify_each_pass: verify_each_pass.is_some_and(|value| {
                let value = value.trim();
                ["1", "true", "yes", "on"].iter().any(|enabled| value.eq_ignore_ascii_case(enabled))
            }),
            ..Self::default()
        };
        for name in opt_disable.unwrap_or_default().split(|c: char| c == ',' || c.is_ascii_whitespace()) {
            toggles.disable_pgo_inline |= matches!(name, "pgo_inline" | "pgo-inline");
            toggles.disable_rust_mem |= matches!(name, "rust_mem" | "rust-mem" | "rust_mem_opt" | "rust-mem-opt");
            toggles.disable_egraph_bce |= matches!(name, "egraph_bce" | "egraph-bce");
            toggles.disable_autovec |= matches!(name, "autovec" | "cpu_autovec" | "cpu-autovec");
            toggles.disable_cold_outline |= matches!(name, "cold_outline" | "cold-outline");
        }
        toggles
    }
}

/// Run the pipeline with caller-controlled pass selection and verification.
pub fn optimize_stage_b_pipeline_with_toggles<'a, D: LoopDependenceOracle, C: CalleeProvider>(
    view: View<'_>,
    config: &StageBOptConfig<'_, D, C>,
    toggles: StageBPassToggles,
    alloc: Alloc<'a>,
) -> Result<StageBOptOutput<'a>, StageBOptError> {
    optimize_stage_b_observed(view, config, toggles, alloc, |_, _, _| Ok(()))
}

/// Runs the full Stage B CPU optimization pipeline (`-O0`..`-O3`) on verified LIR `view`.
///
/// Order at `-O2`/`-O3`:
/// 1. PGO-guided hot inlining (exposes small/medium hot callees inside hot loops while refusing
///    `#[cold]` and panic callees).
/// 2. Rust heap temporary elimination and stack-slot coloring.
/// 3. Bounded E-Graph algebraic simplification + known-bits/interval/SCEV bounds-check elimination.
/// 4. Inner-loop (`NEON` 128-bit / `AVX2` 256-bit) & straight-line SLP CPU auto-vectorization.
/// 5. Cold helper extraction and trailing `BlockKind::Cold` layout.
pub fn optimize_stage_b_pipeline<'a, D: LoopDependenceOracle, C: CalleeProvider>(
    view: View<'_>,
    config: &StageBOptConfig<'_, D, C>,
    alloc: Alloc<'a>,
) -> Result<StageBOptOutput<'a>, StageBOptError> {
    optimize_stage_b_pipeline_with_toggles(view, config, StageBPassToggles::default(), alloc)
}

/// A missing replacement keeps the input borrowed. Only an owned API boundary
/// needs to materialize unchanged columns.
type PassResult<'a, S> = Result<(Option<Func<Alloc<'a>>>, S), StageBOptError>;

pub(crate) fn optimize_stage_b_observed<'a, D, C, E>(
    view: View<'_>,
    config: &StageBOptConfig<'_, D, C>,
    toggles: StageBPassToggles,
    alloc: Alloc<'a>,
    mut observe: impl for<'v> FnMut(&'static str, View<'v>, &'v [OutlinedHelper<'a>]) -> Result<(), E>,
) -> Result<StageBOptOutput<'a>, E>
where
    D: LoopDependenceOracle,
    C: CalleeProvider,
    E: From<StageBOptError>,
{
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "stage_b_pipeline_entry",
        error,
    })?;

    if config.opt_level == OptLevel::O0 {
        return Ok(StageBOptOutput {
            func: view.to_func_in(alloc),
            stats: StageBOptStats::default(),
            cold_tail_start: None,
            outlined_helpers: with alloc = alloc { Vec::new() },
        });
    }

    let mut stats = StageBOptStats::default();
    let mut current: Option<Func<Alloc<'a>>> = None;
    let mut checkpoint =
        |pass: &'static str, view: View<'_>, helpers: &[OutlinedHelper<'a>]| -> Result<(), E> {
            if toggles.verify_each_pass {
                verify_in(view, alloc).map_err(|error| StageBOptError::Verify { pass, error })?;
                observe(pass, view, helpers)?;
            }
            Ok(())
        };

    // Pass 1: PGO-guided hot inlining at -O2 / -O3.
    if config.opt_level >= OptLevel::O2 && !toggles.disable_pgo_inline {
        let (replacement, hot_inlines) = pgo_inline_outline::inline_changes(
            current.as_ref().map_or(view, Func::view),
            config.pgo_profile,
            &config.callees,
            config.pgo_config,
            alloc,
        )?;
        stats.pgo_hot_inlines = hot_inlines;
        current = replacement.or(current);
        checkpoint("pgo_inline", current.as_ref().map_or(view, Func::view), &[])?;
    }

    // Pass 2: Rust heap temporary elimination and stack-slot coloring at -O2 / -O3.
    if config.opt_level >= OptLevel::O2 && !toggles.disable_rust_mem {
        let (replacement, rm) = rust_mem_opt::rust_mem_changes::<rust_mem_opt::NoRustMemPlant, C>(
            current.as_ref().map_or(view, Func::view), &config.callees, config.rust_mem_config, alloc,
        )?;
        stats.heap2stack_eliminated = rm.heap2stack_eliminated;
        stats.heapfwd_eliminated = rm.heapfwd_eliminated;
        stats.stackcolor_slots_merged = rm.stackcolor_slots_merged;
        stats.stackcolor_bytes_saved = rm.stackcolor_bytes_saved;
        current = replacement.or(current);
        checkpoint("rust_mem_opt", current.as_ref().map_or(view, Func::view), &[])?;
    }

    // Pass 3: Bounded E-Graph algebraic simplification and bounds-check elimination.
    if !toggles.disable_egraph_bce {
        let (replacement, eg) = egraph_bce::egraph_changes::<egraph_bce::NoBcePlant>(
            current.as_ref().map_or(view, Func::view), config.egraph_fuel, alloc,
        )?;
        stats.egraph_rewrites_applied = eg.egraph_rewrites_applied;
        stats.verified_rules_applied = eg.verified_rules_applied;
        stats.bce_checks_eliminated = eg.bce_checks_eliminated;
        stats.colored_branch_facts_used = eg.colored_branch_facts_used;
        stats.treewidth_dp_extractions = eg.treewidth_dp_extractions;
        stats.treewidth_dp_cost_saved = eg.treewidth_dp_cost_saved;
        stats.treewidth_dp_fallbacks = eg.treewidth_dp_fallbacks;
        stats.tagphi_promoted = eg.tagphi_promoted;
        stats.bump_rewrites = eg.bump_rewrites;
        stats.slicecmp_inlined = eg.slicecmp_inlined;
        stats.switch_lut_emitted = eg.switch_lut_emitted;
        current = replacement.or(current);
        checkpoint("egraph_bce", current.as_ref().map_or(view, Func::view), &[])?;
    }

    // Pass 4: Inner-loop & straight-line SLP CPU auto-vectorizer at -O2 / -O3.
    if config.opt_level >= OptLevel::O2 && !toggles.disable_autovec {
        let (replacement, vec_out) = cpu_autovec::vectorize_changes::<D, cpu_autovec::NoAutovecPlant>(
            current.as_ref().map_or(view, Func::view),
            config.simd_width,
            &config.dependence_oracle,
            config.autovec_fuel,
            alloc,
        )?;
        stats.autovec_loops_vectorized = vec_out.autovec_loops_vectorized;
        stats.autovec_slp_packs = vec_out.autovec_slp_packs;
        current = replacement.or(current);
        checkpoint("autovec", current.as_ref().map_or(view, Func::view), &[])?;
    }

    // Pass 5: Cold/panic basic-block outlining for hot-path L1i density.
    // Avoid querying stale block/branch profile indices after earlier CFG rewrites.
    let mut cold_tail_start = None;
    let outlined_helpers = if config.opt_level >= OptLevel::O2 && !toggles.disable_cold_outline {
        let outline_profile = if current.is_some() {
            PgoProfileView::default()
        } else {
            config.pgo_profile
        };
        let outlined = pgo_inline_outline::outline_changes(
            current.as_ref().map_or(view, Func::view),
            outline_profile,
            &config.callees,
            config.pgo_config,
            alloc,
        )?;
        stats.cold_blocks_outlined = outlined.cold_blocks_outlined;
        stats.fastpath_splits = outlined.fastpath_splits;
        stats.sese_cold_outlined = outlined.sese_cold_outlined;
        cold_tail_start = outlined.cold_tail_start;
        current = outlined.func.or(current);
        outlined.outlined_helpers
    } else {
        with alloc = alloc { Vec::new() }
    };
    let outlined_helpers = LinearGuard::new(
        outlined_helpers,
        |helpers| drop_outlined_helpers(helpers, alloc),
    );
    if config.opt_level >= OptLevel::O2 && !toggles.disable_cold_outline {
        checkpoint("cold_outline", current.as_ref().map_or(view, Func::view), outlined_helpers.as_slice())?;
    }

    verify_in(current.as_ref().map_or(view, Func::view), alloc).map_err(|error| StageBOptError::Verify {
        pass: "stage_b_pipeline",
        error,
    })?;

    Ok(StageBOptOutput {
        func: current.unwrap_or_else(|| view.to_func_in(alloc)),
        stats,
        cold_tail_start,
        outlined_helpers: LinearGuard::dismiss(outlined_helpers),
    })
}

// ---------------------------------------------------------------------------
// Shared Stage B LIR helpers (one canonical home for all 3 passes, Rule 30)
// ---------------------------------------------------------------------------

/// Low `width` bits set (`1..=128`).
#[inline]
pub(crate) const fn width_mask(width: u32) -> u128 {
    match width {
        0 => 0,
        1..=127 => (1u128 << width) - 1,
        128.. => u128::MAX,
    }
}

/// Sign-extends the low `width` bits of `bits` to `i128`.
#[inline]
pub(crate) const fn sign_extend(bits: u128, width: u32) -> i128 {
    if width == 0 {
        return 0;
    }
    if width >= 128 {
        return bits as i128;
    }
    let shift = 128 - width;
    ((bits << shift) as i128) >> shift
}

/// Only the explicit arguments on ordinary control-flow edges carry these values.
fn for_each_plain_target<'v>(view: View<'v>, inst: usize, mut visit: impl FnMut(Target<'v>)) {
    let mut operands = view.operands(inst);
    let op = view.op(inst);
    if op == Op::Jump {
        visit(operands.target());
    } else if op == Op::Br {
        let _condition = operands.value();
        visit(operands.target());
        visit(operands.target());
    } else if op == Op::Switch {
        let scrutinee = operands.value();
        visit(operands.target());
        for (_, target) in operands.cases(scrutinee) {
            visit(target);
        }
    }
}

fn wide_constant_bits(view: View<'_>, inst: usize) -> u128 {
    let mut operands = view.operands(inst);
    let mut bits = 0u128;
    for &word in operands.constant().iter().rev() {
        bits = (bits << 32) | u128::from(word);
    }
    bits
}

/// Reads the constant integer bits of `Op::Iconst` or `Op::IconstWide` at `inst`, masked to `ty`.
pub(crate) fn const_int_of(view: View<'_>, inst: usize) -> Option<(u128, u32)> {
    let ty = view.ty(Value(inst as u32));
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    let mask = width_mask(width);
    let op = view.op(inst);
    let raw = if op == Op::Iconst {
        let imm = view.data[inst];
        if width <= 32 { u128::from(imm) } else { i128::from(imm as i32) as u128 }
    } else if op == Op::IconstWide {
        wide_constant_bits(view, inst)
    } else {
        return None;
    };
    Some((raw & mask, width))
}

/// Reads constant float bits of `Op::Fconst` or `Op::FconstWide` at `inst`.
pub(crate) fn const_float_of(view: View<'_>, inst: usize) -> Option<(u128, Ty)> {
    let ty = view.ty(Value(inst as u32));
    let op = view.op(inst);
    if op == Op::Fconst {
        Some((u128::from(view.data[inst]), ty))
    } else if op == Op::FconstWide {
        Some((wide_constant_bits(view, inst), ty))
    } else {
        None
    }
}

/// Maps `BlockKind` to its byte encoding in `Func::block_kinds`.
#[inline]
pub(crate) const fn block_kind_byte(kind: BlockKind) -> u8 {
    kind as u8
}

/// Clones only the metadata tables of `view` into a fresh `Func` with empty op/block columns.
pub(crate) fn func_with_tables_from<'a>(view: View<'_>, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    view.tables()
        .with_ops(&[], &[], &[], &[], &[], &[], &[], &[], &[])
        .to_func_in(alloc)
}

/// Shared low-level columnar writer for Stage B `Func<Alloc<'a>>` passes.
///
/// Supports deferred block-target patching and exact `Iconst`/`IconstWide` encoding so every
/// pass produces canonical, `verify_in`-valid LIR without duplicating column logic.
pub(crate) struct FuncWriter<'a> {
    pub(crate) func: Func<Alloc<'a>>,
    alloc: Alloc<'a>,
}

impl<'a> FuncWriter<'a> {
    pub(crate) fn from_tables(view: View<'_>, alloc: Alloc<'a>) -> Self {
        Self { func: func_with_tables_from(view, alloc), alloc }
    }

    #[inline]
    pub(crate) fn ptr_bits(&self) -> u32 {
        self.func.head.ptr_bits
    }

    #[inline]
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Starts a new basic block in layout order and returns its `Block` index.
    #[inline]
    pub(crate) fn begin_block(&mut self, kind: BlockKind) -> Block {
        let idx = self.func.block_starts.len() as u32;
        self.func.block_starts.push(self.func.ops.len() as u32);
        self.func.block_kinds.push(block_kind_byte(kind));
        Block(idx)
    }

    #[inline]
    pub(crate) fn push_raw(
        &mut self,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        attrs: u32,
        loc: u32,
    ) -> Value {
        let v = Value(self.func.ops.len() as u32);
        self.func.ops.push(op.to_byte());
        self.func.flags.push(flags.0);
        self.func.tys.push(ty.0);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(loc);
        v
    }

    #[inline]
    pub(crate) fn param(&mut self, ty: Ty, loc: u32) -> Value {
        self.push_raw(Op::Param, Flags::NONE, ty, 0, 0, loc)
    }

    /// Emits a canonical `Op::Iconst` or `Op::IconstWide` obeying `verify.rs` width rules.
    pub(crate) fn iconst(&mut self, ty: Ty, value: u128, loc: u32) -> Value {
        let width = ty.bits(self.func.head.ptr_bits);
        let masked = value & width_mask(width);
        if width <= 32 {
            return self.push_raw(Op::Iconst, Flags::NONE, ty, masked as u32, 0, loc);
        }
        let signed = sign_extend(masked, width);
        if let Ok(imm) = i32::try_from(signed) {
            self.push_raw(Op::Iconst, Flags::NONE, ty, imm as u32, 0, loc)
        } else {
            let start = self.func.extra.len() as u32;
            let words = ty.const_words();
            for i in 0..words {
                self.func.extra.push((masked >> (i * 32)) as u32);
            }
            self.push_raw(Op::IconstWide, Flags::NONE, ty, start, 0, loc)
        }
    }

    pub(crate) fn fconst(&mut self, ty: Ty, bits: u128, loc: u32) -> Value {
        if ty == Ty::F16 || ty == Ty::F32 {
            self.push_raw(Op::Fconst, Flags::NONE, ty, bits as u32, 0, loc)
        } else {
            let start = self.func.extra.len() as u32;
            let words = ty.const_words();
            for i in 0..words {
                self.func.extra.push((bits >> (i * 32)) as u32);
            }
            self.push_raw(Op::FconstWide, Flags::NONE, ty, start, 0, loc)
        }
    }

    #[inline]
    pub(crate) fn uninit(&mut self, ty: Ty, loc: u32) -> Value {
        self.push_raw(Op::Uninit, Flags::NONE, ty, 0, 0, loc)
    }

    #[inline]
    pub(crate) fn unary(&mut self, op: Op, flags: Flags, ty: Ty, a: Value, loc: u32) -> Value {
        self.push_raw(op, flags, ty, a.0, 0, loc)
    }

    #[inline]
    pub(crate) fn binary(
        &mut self,
        op: Op,
        flags: Flags,
        ty: Ty,
        a: Value,
        b: Value,
        loc: u32,
    ) -> Value {
        let start = self.func.extra.len() as u32;
        self.func.extra.push(a.0);
        self.func.extra.push(b.0);
        self.push_raw(op, flags, ty, start, 0, loc)
    }

    #[inline]
    pub(crate) fn icmp(&mut self, cond: IntCond, a: Value, b: Value, loc: u32) -> Value {
        let a_ty = Ty(self.func.tys[a.index()]);
        let res_ty = a_ty.with_elem(Scalar::I1);
        let start = self.func.extra.len() as u32;
        self.func.extra.push(cond as u32);
        self.func.extra.push(a.0);
        self.func.extra.push(b.0);
        self.push_raw(Op::Icmp, Flags::NONE, res_ty, start, 0, loc)
    }

    #[inline]
    pub(crate) fn select(
        &mut self,
        flags: Flags,
        cond: Value,
        a: Value,
        b: Value,
        loc: u32,
    ) -> Value {
        let ty = Ty(self.func.tys[a.index()]);
        let start = self.func.extra.len() as u32;
        self.func.extra.push(cond.0);
        self.func.extra.push(a.0);
        self.func.extra.push(b.0);
        self.push_raw(Op::Select, flags, ty, start, 0, loc)
    }

    #[inline]
    pub(crate) fn ptr_add(&mut self, flags: Flags, ptr: Value, offset: Value, loc: u32) -> Value {
        let ty = Ty(self.func.tys[ptr.index()]);
        self.binary(Op::PtrAdd, flags, ty, ptr, offset, loc)
    }

    #[inline]
    pub(crate) fn ptr_addr(&mut self, ptr: Value, loc: u32) -> Value {
        let ptr_int = Ty::int(self.func.head.ptr_bits).unwrap_or(Ty::I64);
        self.push_raw(Op::PtrAddr, Flags::NONE, ptr_int, ptr.0, 0, loc)
    }

    #[inline]
    pub(crate) fn load(
        &mut self,
        ty: Ty,
        flags: Flags,
        ptr: Value,
        offset: i32,
        attrs: u32,
        loc: u32,
    ) -> Value {
        let start = self.func.extra.len() as u32;
        self.func.extra.push(ptr.0);
        self.func.extra.push(offset as u32);
        self.push_raw(Op::Load, flags, ty, start, attrs, loc)
    }

    #[inline]
    pub(crate) fn store(
        &mut self,
        flags: Flags,
        val: Value,
        ptr: Value,
        offset: i32,
        attrs: u32,
        loc: u32,
    ) -> Value {
        let start = self.func.extra.len() as u32;
        self.func.extra.push(val.0);
        self.func.extra.push(ptr.0);
        self.func.extra.push(offset as u32);
        self.push_raw(Op::Store, flags, Ty::NONE, start, attrs, loc)
    }

    #[inline]
    pub(crate) fn splat(&mut self, vec_ty: Ty, scalar: Value, loc: u32) -> Value {
        self.push_raw(Op::Splat, Flags::NONE, vec_ty, scalar.0, 0, loc)
    }

    #[inline]
    pub(crate) fn insert(&mut self, vec_val: Value, lane_val: Value, lane: u32, loc: u32) -> Value {
        let vec_ty = Ty(self.func.tys[vec_val.index()]);
        let start = self.func.extra.len() as u32;
        self.func.extra.push(vec_val.0);
        self.func.extra.push(lane_val.0);
        self.func.extra.push(lane);
        self.push_raw(Op::Insert, Flags::NONE, vec_ty, start, 0, loc)
    }

    #[inline]
    pub(crate) fn extract(&mut self, vec_val: Value, lane: u32, loc: u32) -> Value {
        let lane_ty = Ty(self.func.tys[vec_val.index()]).lane();
        let start = self.func.extra.len() as u32;
        self.func.extra.push(vec_val.0);
        self.func.extra.push(lane);
        self.push_raw(Op::Extract, Flags::NONE, lane_ty, start, 0, loc)
    }

    #[inline]
    pub(crate) fn reduce_int(&mut self, op: Op, vec_val: Value, loc: u32) -> Value {
        let lane_ty = Ty(self.func.tys[vec_val.index()]).lane();
        self.push_raw(op, Flags::NONE, lane_ty, vec_val.0, 0, loc)
    }

    #[inline]
    pub(crate) fn reduce_float(
        &mut self,
        op: Op,
        flags: Flags,
        start_val: Value,
        vec_val: Value,
        loc: u32,
    ) -> Value {
        let lane_ty = Ty(self.func.tys[start_val.index()]);
        self.binary(op, flags, lane_ty, start_val, vec_val, loc)
    }

    /// Emits `Op::Jump` and returns the index in `func.extra` of the target block word.
    pub(crate) fn jump(&mut self, target: Block, args: &[Value], loc: u32) -> usize {
        let start = self.func.extra.len();
        self.func.extra.push(target.0);
        self.func.extra.push(args.len() as u32);
        for &arg in args {
            self.func.extra.push(arg.0);
        }
        self.push_raw(Op::Jump, Flags::NONE, Ty::NONE, start as u32, 0, loc);
        start
    }

    /// Emits `Op::Br` and returns `(then_block_extra_idx, else_block_extra_idx)`.
    pub(crate) fn br(
        &mut self,
        flags: Flags,
        cond: Value,
        then_target: Block,
        then_args: &[Value],
        else_target: Block,
        else_args: &[Value],
        loc: u32,
    ) -> (usize, usize) {
        let start = self.func.extra.len();
        self.func.extra.push(cond.0);
        let then_at = self.func.extra.len();
        self.func.extra.push(then_target.0);
        self.func.extra.push(then_args.len() as u32);
        for &arg in then_args {
            self.func.extra.push(arg.0);
        }
        let else_at = self.func.extra.len();
        self.func.extra.push(else_target.0);
        self.func.extra.push(else_args.len() as u32);
        for &arg in else_args {
            self.func.extra.push(arg.0);
        }
        self.push_raw(Op::Br, flags, Ty::NONE, start as u32, 0, loc);
        (then_at, else_at)
    }

    pub(crate) fn ret(&mut self, vals: &[Value], loc: u32) {
        let start = self.func.extra.len() as u32;
        self.func.extra.push(vals.len() as u32);
        for &v in vals {
            self.func.extra.push(v.0);
        }
        self.push_raw(Op::Return, Flags::NONE, Ty::NONE, start, 0, loc);
    }

    pub(crate) fn trap(&mut self, code: u32, loc: u32) {
        self.push_raw(Op::Trap, Flags::NONE, Ty::NONE, code, 0, loc);
    }

    pub(crate) fn slot_addr(&mut self, slot: SlotId, ty: Ty, loc: u32) -> Value {
        self.push_raw(Op::SlotAddr, Flags::NONE, ty, slot.0, 0, loc)
    }

    pub(crate) fn call(
        &mut self,
        flags: Flags,
        ty: Ty,
        callee: RefId,
        sig: SigId,
        args: &[Value],
        loc: u32,
    ) -> Value {
        let start = self.func.extra.len() as u32;
        self.func.extra.push(callee.0);
        self.func.extra.push(sig.0);
        self.func.extra.push(args.len() as u32);
        for &a in args {
            self.func.extra.push(a.0);
        }
        self.push_raw(Op::Call, flags, ty, start, 0, loc)
    }

    /// Copies one verified instruction from `src` at `inst`, remapping value IDs, block IDs,
    /// slot IDs, and ref IDs through caller callbacks.
    ///
    /// For any forward value/block reference that has not yet been mapped (returning `NONE_U32`),
    /// invokes `on_val_fixup` / `on_block_fixup` with the exact patch location in `self.func`.
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical single-home instruction copier shared by all Stage B passes"
    )]
    pub(crate) fn copy_inst_remapped(
        &mut self,
        src: View<'_>,
        inst: usize,
        flags_override: Option<Flags>,
        mut map_val: impl FnMut(u32) -> u32,
        mut map_block: impl FnMut(u32) -> u32,
        mut map_slot: impl FnMut(u32) -> u32,
        mut map_ref: impl FnMut(u32) -> u32,
        mut map_sig: impl FnMut(u32) -> u32,
        mut map_attrs: impl FnMut(u32) -> u32,
        mut on_val_fixup: impl FnMut(FixupSite, u32),
        mut on_block_fixup: impl FnMut(FixupSite, u32),
    ) -> Value {
        let op = src.op(inst);
        let flags = flags_override.unwrap_or_else(|| src.flags(inst));
        let ty = src.ty(Value(inst as u32));
        let attrs = map_attrs(src.attrs[inst]);
        let loc = src.locs[inst];
        let out_inst = self.func.ops.len();

        match op.info().layout {
            Layout::None => self.push_raw(op, flags, ty, 0, attrs, loc),
            Layout::Data(field) => {
                let raw = src.data[inst];
                let mapped = match field {
                    Field::Value => {
                        let m = map_val(raw);
                        if m == NONE_U32 {
                            on_val_fixup(FixupSite::Data(out_inst), raw);
                        }
                        m
                    }
                    Field::Block => {
                        let m = map_block(raw);
                        if m == NONE_U32 {
                            on_block_fixup(FixupSite::Data(out_inst), raw);
                        }
                        m
                    }
                    Field::Slot => map_slot(raw),
                    Field::Ref => map_ref(raw),
                    Field::Sig => map_sig(raw),
                    Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
                    | Field::Intrinsic | Field::Asm | Field::Target | Field::Values | Field::Blocks
                    | Field::Mask | Field::Const | Field::Cases => raw,
                };
                self.push_raw(op, flags, ty, mapped, attrs, loc)
            }
            Layout::Extra(fields) => {
                let start = self.func.extra.len() as u32;
                let words = src.extra;
                let mut at = src.data[inst] as usize;
                let mut scrutinee_ty = Ty::NONE;

                for &field in fields {
                    match field {
                        Field::Value => {
                            let old_v = words[at];
                            scrutinee_ty = src.ty(Value(old_v));
                            let pos = self.func.extra.len();
                            let m = map_val(old_v);
                            if m == NONE_U32 {
                                on_val_fixup(FixupSite::Extra(pos), old_v);
                            }
                            self.func.extra.push(m);
                            at += 1;
                        }
                        Field::Block => {
                            let old_b = words[at];
                            let pos = self.func.extra.len();
                            let m = map_block(old_b);
                            if m == NONE_U32 {
                                on_block_fixup(FixupSite::Extra(pos), old_b);
                            }
                            self.func.extra.push(m);
                            at += 1;
                        }
                        Field::Slot => {
                            self.func.extra.push(map_slot(words[at]));
                            at += 1;
                        }
                        Field::Ref => {
                            self.func.extra.push(map_ref(words[at]));
                            at += 1;
                        }
                        Field::Sig => {
                            self.func.extra.push(map_sig(words[at]));
                            at += 1;
                        }
                        Field::Target => {
                            let old_b = words[at];
                            let n = words[at + 1] as usize;
                            let b_pos = self.func.extra.len();
                            let mb = map_block(old_b);
                            if mb == NONE_U32 {
                                on_block_fixup(FixupSite::Extra(b_pos), old_b);
                            }
                            self.func.extra.push(mb);
                            self.func.extra.push(n as u32);
                            for k in 0..n {
                                let old_v = words[at + 2 + k];
                                let v_pos = self.func.extra.len();
                                let mv = map_val(old_v);
                                if mv == NONE_U32 {
                                    on_val_fixup(FixupSite::Extra(v_pos), old_v);
                                }
                                self.func.extra.push(mv);
                            }
                            at += 2 + n;
                        }
                        Field::Values => {
                            let n = words[at] as usize;
                            self.func.extra.push(n as u32);
                            for k in 0..n {
                                let old_v = words[at + 1 + k];
                                let v_pos = self.func.extra.len();
                                let mv = map_val(old_v);
                                if mv == NONE_U32 {
                                    on_val_fixup(FixupSite::Extra(v_pos), old_v);
                                }
                                self.func.extra.push(mv);
                            }
                            at += 1 + n;
                        }
                        Field::Blocks => {
                            let n = words[at] as usize;
                            self.func.extra.push(n as u32);
                            for k in 0..n {
                                let old_b = words[at + 1 + k];
                                let b_pos = self.func.extra.len();
                                let mb = map_block(old_b);
                                if mb == NONE_U32 {
                                    on_block_fixup(FixupSite::Extra(b_pos), old_b);
                                }
                                self.func.extra.push(mb);
                            }
                            at += 1 + n;
                        }
                        Field::Mask => {
                            let n = words[at] as usize;
                            self.func.extra.extend_from_slice(&words[at..at + 1 + n]);
                            at += 1 + n;
                        }
                        Field::Const => {
                            let w = ty.const_words() as usize;
                            self.func.extra.extend_from_slice(&words[at..at + w]);
                            at += w;
                        }
                        Field::Cases => {
                            let cw = scrutinee_ty.const_words() as usize;
                            let n = words[at] as usize;
                            self.func.extra.push(n as u32);
                            at += 1;
                            for _ in 0..n {
                                self.func.extra.extend_from_slice(&words[at..at + cw]);
                                at += cw;
                                let old_b = words[at];
                                let argc = words[at + 1] as usize;
                                let b_pos = self.func.extra.len();
                                let mb = map_block(old_b);
                                if mb == NONE_U32 {
                                    on_block_fixup(FixupSite::Extra(b_pos), old_b);
                                }
                                self.func.extra.push(mb);
                                self.func.extra.push(argc as u32);
                                for k in 0..argc {
                                    let old_v = words[at + 2 + k];
                                    let v_pos = self.func.extra.len();
                                    let mv = map_val(old_v);
                                    if mv == NONE_U32 {
                                        on_val_fixup(FixupSite::Extra(v_pos), old_v);
                                    }
                                    self.func.extra.push(mv);
                                }
                                at += 2 + argc;
                            }
                        }
                        Field::Imm
                        | Field::Offset
                        | Field::IntCond
                        | Field::FloatCond
                        | Field::Rmw
                        | Field::Intrinsic
                        | Field::Asm => {
                            self.func.extra.push(words[at]);
                            at += 1;
                        }
                    }
                }
                self.push_raw(op, flags, ty, start, attrs, loc)
            }
        }
    }

    #[inline]
    pub(crate) fn patch(&mut self, site: FixupSite, value: u32) {
        match site {
            FixupSite::Data(idx) => self.func.data[idx] = value,
            FixupSite::Extra(idx) => self.func.extra[idx] = value,
        }
    }

    pub(crate) fn finish_verified(
        self,
        pass: &'static str,
    ) -> Result<Func<Alloc<'a>>, StageBOptError> {
        verify_in(self.func.view(), self.alloc)
            .map_err(|error| StageBOptError::Verify { pass, error })?;
        Ok(self.func)
    }
}

/// Patch location for forward-referenced SSA values or blocks during layout-order rewriting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FixupSite {
    Data(usize),
    Extra(usize),
}

/// Evaluates an integer comparison `cond` on `width`-bit operands `lhs` and `rhs`.
#[inline]
pub(crate) fn eval_icmp(cond: IntCond, lhs: u128, rhs: u128, width: u32) -> bool {
    let m = width_mask(width);
    let lu = lhs & m;
    let ru = rhs & m;
    let ls = sign_extend(lu, width);
    let rs = sign_extend(ru, width);
    match cond {
        IntCond::Eq => lu == ru,
        IntCond::Ne => lu != ru,
        IntCond::Ult => lu < ru,
        IntCond::Ule => lu <= ru,
        IntCond::Ugt => lu > ru,
        IntCond::Uge => lu >= ru,
        IntCond::Slt => ls < rs,
        IntCond::Sle => ls <= rs,
        IntCond::Sgt => ls > rs,
        IntCond::Sge => ls >= rs,
    }
}

/// Logical negation of an integer comparison condition.
#[inline]
pub(crate) const fn invert_icmp(cond: IntCond) -> IntCond {
    match cond {
        IntCond::Eq => IntCond::Ne,
        IntCond::Ne => IntCond::Eq,
        IntCond::Ult => IntCond::Uge,
        IntCond::Ule => IntCond::Ugt,
        IntCond::Ugt => IntCond::Ule,
        IntCond::Uge => IntCond::Ult,
        IntCond::Slt => IntCond::Sge,
        IntCond::Sle => IntCond::Sgt,
        IntCond::Sgt => IntCond::Sle,
        IntCond::Sge => IntCond::Slt,
    }
}

/// Swaps the operands of an integer comparison condition (`a cond b` <=> `b swap(cond) a`).
#[inline]
pub(crate) const fn swap_icmp(cond: IntCond) -> IntCond {
    match cond {
        IntCond::Eq => IntCond::Eq,
        IntCond::Ne => IntCond::Ne,
        IntCond::Ult => IntCond::Ugt,
        IntCond::Ule => IntCond::Uge,
        IntCond::Ugt => IntCond::Ult,
        IntCond::Uge => IntCond::Ule,
        IntCond::Slt => IntCond::Sgt,
        IntCond::Sle => IntCond::Sge,
        IntCond::Sgt => IntCond::Slt,
        IntCond::Sge => IntCond::Sle,
    }
}

/// Evaluates a float comparison on `f32` or `f64`.
#[inline]
pub(crate) fn eval_fcmp_f64(cond: FloatCond, a: f64, b: f64) -> bool {
    let unordered = a.is_nan() || b.is_nan();
    match cond {
        FloatCond::False => false,
        FloatCond::True => true,
        FloatCond::Ord => !unordered,
        FloatCond::Uno => unordered,
        FloatCond::Oeq => !unordered && a == b,
        FloatCond::Ogt => !unordered && a > b,
        FloatCond::Oge => !unordered && a >= b,
        FloatCond::Olt => !unordered && a < b,
        FloatCond::Ole => !unordered && a <= b,
        FloatCond::One => !unordered && a != b,
        FloatCond::Ueq => unordered || a == b,
        FloatCond::Ugt => unordered || a > b,
        FloatCond::Uge => unordered || a >= b,
        FloatCond::Ult => unordered || a < b,
        FloatCond::Ule => unordered || a <= b,
        FloatCond::Une => unordered || a != b,
    }
}

/// Guard helper for scratch `blaze_own::cap::Vec` allocations inside passes.
#[inline]
pub(crate) fn guard_vec<'a, T>(
    v: Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + use<'a, T>> {
    LinearGuard::new(v, move |v| v.drop_with(alloc))
}
