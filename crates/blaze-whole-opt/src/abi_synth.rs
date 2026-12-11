//! Custom Internal Register-ABI Synthesizer.
//!
//! For closed internal call clusters ([`AbiBoundary::Internal`]), analyzes caller/callee live
//! register sets and weighted hot [`CallEdge`]s via weighted conflict/affinity graph coloring to
//! synthesize custom register-only calling conventions ([`CustomAbiPlan`]) that eliminate
//! redundant caller-save spills, callee-save prologue/epilogue saves, and argument/return shuffles.
//!
//! Strictly preserves standard platform calling conventions (AAPCS64, System V AMD64, Windows x64)
//! at every [`AbiBoundary::ExternC`] boundary.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

/// Maximum number of functions synthesized in one call-graph cluster.
pub const MAX_FUNCS: usize = 64;
/// Maximum number of scalar register parameters or return values tracked per function.
pub const MAX_ABI_REGS: usize = 8;
/// Total bit width of [`RegMask`] (registers `0..=31`).
pub const MAX_REG_COUNT: usize = 32;

/// Bitmask over up to 32 architectural general-purpose registers (`0..=31`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegMask(pub u32);

impl RegMask {
    /// Empty register set.
    pub const EMPTY: Self = Self(0);

    /// Wraps a raw 32-bit register bitmask.
    #[inline]
    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    /// Returns the raw 32-bit register bitmask.
    #[inline]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Singleton mask containing only register `reg`, or `None` if `reg >= 32`.
    #[inline]
    pub const fn singleton(reg: u8) -> Option<Self> {
        if reg < 32 {
            Some(Self(1u32 << reg))
        } else {
            None
        }
    }

    /// Builds a register mask from a slice of register indices (ignoring indices `>= 32`).
    #[inline]
    pub const fn from_slice(regs: &[u8]) -> Self {
        let mut bits = 0u32;
        let mut i = 0usize;
        while i < regs.len() {
            let r = regs[i];
            if r < 32 {
                bits |= 1u32 << r;
            }
            i += 1;
        }
        Self(bits)
    }

    /// True if `reg` is present in the mask.
    #[inline]
    pub const fn contains(self, reg: u8) -> bool {
        reg < 32 && (self.0 & (1u32 << reg)) != 0
    }

    /// Set union `self ∪ other`.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Set intersection `self ∩ other`.
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Set difference `self \ other`.
    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Number of registers in the set.
    #[inline]
    pub const fn count(self) -> u32 {
        self.0.count_ones()
    }

    /// True if no registers are set.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// True if `self` and `other` share no registers.
    #[inline]
    pub const fn is_disjoint(self, other: Self) -> bool {
        (self.0 & other.0) == 0
    }
}

/// Linkage boundary determining whether a function may receive a synthesized custom register ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiBoundary {
    /// Closed internal cluster; compiler controls all callers and callees.
    Internal,
    /// External FFI boundary; must strictly preserve target platform standard ABI.
    ExternC,
}

/// Target platform ABI specification enforced at [`AbiBoundary::ExternC`] boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetAbi {
    /// ARM64 / AArch64 AAPCS64 (`x0..=x7` args/rets, `x0..=x17` caller-saved, `x19..=x28` callee-saved).
    Aapcs64,
    /// x86_64 System V AMD64 (`rdi, rsi, rdx, rcx, r8, r9` args; `rax, rdx` rets; `rbx, r12..=r15` callee-saved).
    SysV64,
    /// x86_64 Windows x64 (`rcx, rdx, r8, r9` args; `rax` ret; `rbx, rsi, rdi, r12..=r15` callee-saved).
    Win64,
}

impl TargetAbi {
    /// All general-purpose registers allocatable for custom internal ABIs on this target.
    #[inline]
    pub const fn allocatable_mask(self) -> RegMask {
        match self {
            // AArch64: x0..=x15 and x19..=x28 (excluding x16/x17 IP, x18 platform, x29 FP, x30 LR, x31 SP).
            Self::Aapcs64 => RegMask(0x1FF8_FFFF),
            // x86_64: r0..=r15 excluding r4 (rsp) and r5 (rbp).
            Self::SysV64 | Self::Win64 => RegMask(0xFFCF),
        }
    }

    /// Standard caller-saved (volatile / clobbered by `extern "C"`) register mask.
    #[inline]
    pub const fn std_caller_saved(self) -> RegMask {
        match self {
            // x0..=x17 (includes IP0/IP1 intra-procedure-call scratch registers clobbered across C/veneer calls)
            Self::Aapcs64 => RegMask(0x0003_FFFF),
            // rax(0), rcx(1), rdx(2), rsi(6), rdi(7), r8..=r11(8..=11)
            Self::SysV64 => RegMask(0x0FC7),
            // rax(0), rcx(1), rdx(2), r8..=r11(8..=11)
            Self::Win64 => RegMask(0x0F07),
        }
    }

    /// Standard callee-saved (non-volatile) register mask.
    #[inline]
    pub const fn std_callee_saved(self) -> RegMask {
        match self {
            // x19..=x28
            Self::Aapcs64 => RegMask(0x1FF8_0000),
            // rbx(3), r12..=r15(12..=15)
            Self::SysV64 => RegMask(0xF008),
            // rbx(3), rsi(6), rdi(7), r12..=r15(12..=15)
            Self::Win64 => RegMask(0xF0C8),
        }
    }

    /// Standard ordered parameter registers and count of register-passed arguments.
    #[inline]
    pub const fn std_param_regs(self) -> ([u8; MAX_ABI_REGS], u8) {
        match self {
            Self::Aapcs64 => ([0, 1, 2, 3, 4, 5, 6, 7], 8),
            Self::SysV64 => ([7, 6, 2, 1, 8, 9, 0, 0], 6),
            Self::Win64 => ([1, 2, 8, 9, 0, 0, 0, 0], 4),
        }
    }

    /// Standard ordered return-value registers and count of register-returned values.
    #[inline]
    pub const fn std_ret_regs(self) -> ([u8; MAX_ABI_REGS], u8) {
        match self {
            Self::Aapcs64 => ([0, 1, 2, 3, 4, 5, 6, 7], 8),
            Self::SysV64 => ([0, 2, 0, 0, 0, 0, 0, 0], 2),
            Self::Win64 => ([0, 0, 0, 0, 0, 0, 0, 0], 1),
        }
    }

    /// Canonical name for diagnostics and `blaze-tab` reports.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Aapcs64 => "aapcs64",
            Self::SysV64 => "sysv64",
            Self::Win64 => "win64",
        }
    }
}

/// Per-function register liveness and boundary declaration for ABI synthesis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuncAbiSpec<'a> {
    pub func_id: u32,
    pub name: &'a str,
    pub boundary: AbiBoundary,
    /// Number of scalar register parameters (`0..=MAX_ABI_REGS`).
    pub param_count: u8,
    /// Number of scalar register return values (`0..=MAX_ABI_REGS`).
    pub ret_count: u8,
    /// Registers live across outgoing calls made by this function.
    pub live_across_calls: RegMask,
    /// Registers written by this function's own body under baseline standard ABI.
    pub body_clobbers: RegMask,
    /// Number of internal scratch registers needed by this function's body.
    pub scratch_regs_needed: u8,
}

/// Weighted directed call-graph edge with caller register affinities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallEdge {
    pub caller: u32,
    pub callee: u32,
    pub weight: u64,
    /// Registers already holding argument values at the caller immediately before the call.
    pub arg_regs: RegMask,
    /// Registers where the caller prefers return values to arrive to avoid post-call moves.
    pub ret_regs: RegMask,
}

/// Synthesized calling-convention plan for one function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CustomAbiPlan {
    pub func_id: u32,
    pub boundary: AbiBoundary,
    /// True when standard target ABI was preserved verbatim (always true for `ExternC`).
    pub preserved_standard_abi: bool,
    pub param_regs: [u8; MAX_ABI_REGS],
    pub param_count: u8,
    pub ret_regs: [u8; MAX_ABI_REGS],
    pub ret_count: u8,
    /// Exact set of registers clobbered by calling this function (including transitive callees).
    pub clobber_mask: RegMask,
    /// Weighted average baseline spills per incoming call under the standard target ABI.
    pub baseline_spills_per_call: u32,
    /// Weighted average spills per incoming call under the synthesized ABI.
    pub custom_spills_per_call: u32,
    /// Total PGO-weighted spills eliminated across all incoming edges.
    pub estimated_spills_saved: u64,
    /// Total PGO-weighted register shuffle moves eliminated across all incoming edges.
    pub estimated_moves_saved: u64,
}

impl CustomAbiPlan {
    const EMPTY: Self = Self {
        func_id: 0,
        boundary: AbiBoundary::Internal,
        preserved_standard_abi: true,
        param_regs: [0u8; MAX_ABI_REGS],
        param_count: 0,
        ret_regs: [0u8; MAX_ABI_REGS],
        ret_count: 0,
        clobber_mask: RegMask::EMPTY,
        baseline_spills_per_call: 0,
        custom_spills_per_call: 0,
        estimated_spills_saved: 0,
        estimated_moves_saved: 0,
    };

    /// Active parameter register assignments.
    #[inline]
    pub fn param_slice(&self) -> &[u8] {
        &self.param_regs[..usize::from(self.param_count)]
    }

    /// Active return-value register assignments.
    #[inline]
    pub fn ret_slice(&self) -> &[u8] {
        &self.ret_regs[..usize::from(self.ret_count)]
    }
}

/// Complete register-ABI synthesis output for a call-graph cluster.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbiSynthesisResult {
    pub target: TargetAbi,
    pub plans: [CustomAbiPlan; MAX_FUNCS],
    pub plan_count: usize,
    pub total_spills_saved: u64,
    pub total_moves_saved: u64,
    pub internal_customized_count: usize,
    pub extern_c_preserved_count: usize,
}

impl AbiSynthesisResult {
    /// Active synthesized plans slice (aligned with input `funcs` order).
    #[inline]
    pub fn plans_slice(&self) -> &[CustomAbiPlan] {
        &self.plans[..self.plan_count]
    }

    /// Looks up the synthesized ABI plan for `func_id`.
    #[inline]
    pub fn plan_for(&self, func_id: u32) -> Option<&CustomAbiPlan> {
        let mut i = 0usize;
        while i < self.plan_count {
            if self.plans[i].func_id == func_id {
                return Some(&self.plans[i]);
            }
            i += 1;
        }
        None
    }
}

/// Validation and capacity errors returned by [`synthesize_custom_abis`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiError {
    /// Function count exceeds [`MAX_FUNCS`].
    TooManyFuncs { count: usize, max: usize },
    /// Two functions declared the same `func_id`.
    DuplicateFuncId { func_id: u32 },
    /// Parameter or return register count exceeds [`MAX_ABI_REGS`].
    TooManyAbiRegs { func_id: u32, count: u8, max: usize },
    /// Function requires more scratch registers than the target has allocatable GPRs.
    InsufficientRegisters { func_id: u32, requested: u8, available: u32 },
    /// Call edge references a `func_id` not present in `funcs`.
    UnknownFuncId { func_id: u32 },
}

/// Synthesizes conflict-free custom register ABIs for [`AbiBoundary::Internal`] call clusters
/// while strictly preserving the target standard ABI at every [`AbiBoundary::ExternC`] edge.
pub fn synthesize_custom_abis(
    target: TargetAbi,
    funcs: &[FuncAbiSpec<'_>],
    edges: &[CallEdge],
) -> Result<AbiSynthesisResult, AbiError> {
    let n = funcs.len();
    if n > MAX_FUNCS {
        return Err(AbiError::TooManyFuncs { count: n, max: MAX_FUNCS });
    }

    let allocatable = target.allocatable_mask();
    let allocatable_count = allocatable.count();
    let std_caller_saved = target.std_caller_saved();
    let std_callee_saved = target.std_callee_saved();
    let (std_params, std_param_max) = target.std_param_regs();
    let (std_rets, std_ret_max) = target.std_ret_regs();

    // 1. Validate function declarations and check uniqueness of func_id.
    let mut i = 0usize;
    while i < n {
        let f = funcs[i];
        if usize::from(f.param_count) > MAX_ABI_REGS {
            return Err(AbiError::TooManyAbiRegs {
                func_id: f.func_id,
                count: f.param_count,
                max: MAX_ABI_REGS,
            });
        }
        if usize::from(f.ret_count) > MAX_ABI_REGS {
            return Err(AbiError::TooManyAbiRegs {
                func_id: f.func_id,
                count: f.ret_count,
                max: MAX_ABI_REGS,
            });
        }
        if u32::from(f.scratch_regs_needed) > allocatable_count {
            return Err(AbiError::InsufficientRegisters {
                func_id: f.func_id,
                requested: f.scratch_regs_needed,
                available: allocatable_count,
            });
        }
        let mut j = 0usize;
        while j < i {
            if funcs[j].func_id == f.func_id {
                return Err(AbiError::DuplicateFuncId { func_id: f.func_id });
            }
            j += 1;
        }
        i += 1;
    }

    // 2. Validate call edges and accumulate direct conflict/affinity weights per function.
    let mut conflict_weight = [[0u64; MAX_REG_COUNT]; MAX_FUNCS];
    let mut arg_affinity = [[0u64; MAX_REG_COUNT]; MAX_FUNCS];
    let mut ret_affinity = [[0u64; MAX_REG_COUNT]; MAX_FUNCS];

    for edge in edges {
        let caller_idx = find_func_index(funcs, edge.caller)
            .ok_or(AbiError::UnknownFuncId { func_id: edge.caller })?;
        let callee_idx = find_func_index(funcs, edge.callee)
            .ok_or(AbiError::UnknownFuncId { func_id: edge.callee })?;

        // If an ExternC function calls an Internal callee, clobbering standard callee-saved
        // registers forces prologue/epilogue saves in the ExternC caller.
        let caller_live = match funcs[caller_idx].boundary {
            AbiBoundary::Internal => funcs[caller_idx].live_across_calls,
            AbiBoundary::ExternC => funcs[caller_idx].live_across_calls.union(std_callee_saved),
        };

        let mut r = 0u8;
        while usize::from(r) < MAX_REG_COUNT {
            let ri = usize::from(r);
            if caller_live.contains(r) {
                conflict_weight[callee_idx][ri] =
                    conflict_weight[callee_idx][ri].saturating_add(edge.weight);
            }
            if edge.arg_regs.contains(r) {
                arg_affinity[callee_idx][ri] =
                    arg_affinity[callee_idx][ri].saturating_add(edge.weight);
            }
            if edge.ret_regs.contains(r) {
                ret_affinity[callee_idx][ri] =
                    ret_affinity[callee_idx][ri].saturating_add(edge.weight);
            }
            r += 1;
        }
    }

    // 3. Propagate ancestor caller-live conflict pressure transitively down internal call chains
    //    (bounded fixed-point: at most `n` passes, handles recursion/cycles cleanly).
    let mut pass = 0usize;
    while pass < n {
        let mut changed = false;
        for edge in edges {
            let caller_idx = match find_func_index(funcs, edge.caller) {
                Some(idx) => idx,
                None => continue,
            };
            let callee_idx = match find_func_index(funcs, edge.callee) {
                Some(idx) => idx,
                None => continue,
            };
            if funcs[callee_idx].boundary == AbiBoundary::ExternC {
                continue;
            }
            let mut ri = 0usize;
            while ri < MAX_REG_COUNT {
                let inherited = conflict_weight[caller_idx][ri].min(edge.weight);
                if inherited > conflict_weight[callee_idx][ri] {
                    conflict_weight[callee_idx][ri] = inherited;
                    changed = true;
                }
                ri += 1;
            }
        }
        if !changed {
            break;
        }
        pass += 1;
    }

    // 4. Color each function's own registers (ExternC strictly untouched; Internal colored by
    //    weighted conflict/affinity).
    let mut plans = [CustomAbiPlan::EMPTY; MAX_FUNCS];
    let mut internal_customized_count = 0usize;
    let mut extern_c_preserved_count = 0usize;

    let mut fi = 0usize;
    while fi < n {
        let f = funcs[fi];
        match f.boundary {
            AbiBoundary::ExternC => {
                let p_cnt = f.param_count.min(std_param_max);
                let r_cnt = f.ret_count.min(std_ret_max);
                let mut p_regs = [0u8; MAX_ABI_REGS];
                let mut r_regs = [0u8; MAX_ABI_REGS];
                let mut k = 0usize;
                while k < usize::from(p_cnt) {
                    p_regs[k] = std_params[k];
                    k += 1;
                }
                let mut m = 0usize;
                while m < usize::from(r_cnt) {
                    r_regs[m] = std_rets[m];
                    m += 1;
                }
                plans[fi] = CustomAbiPlan {
                    func_id: f.func_id,
                    boundary: AbiBoundary::ExternC,
                    preserved_standard_abi: true,
                    param_regs: p_regs,
                    param_count: p_cnt,
                    ret_regs: r_regs,
                    ret_count: r_cnt,
                    clobber_mask: std_caller_saved,
                    baseline_spills_per_call: 0,
                    custom_spills_per_call: 0,
                    estimated_spills_saved: 0,
                    estimated_moves_saved: 0,
                };
                extern_c_preserved_count += 1;
            }
            AbiBoundary::Internal => {
                // Select parameter registers: maximize arg_affinity, minimize conflict on non-arg regs.
                let mut param_regs = [0u8; MAX_ABI_REGS];
                let mut param_used = RegMask::EMPTY;
                let mut pi = 0usize;
                while pi < usize::from(f.param_count) {
                    let chosen = pick_best_param_reg(
                        allocatable.difference(param_used),
                        &arg_affinity[fi],
                        &conflict_weight[fi],
                        &std_params,
                        std_param_max,
                    );
                    param_regs[pi] = chosen;
                    if let Some(bit) = RegMask::singleton(chosen) {
                        param_used = param_used.union(bit);
                    }
                    pi += 1;
                }

                // Select return registers: minimize conflict with caller-live registers first,
                // maximizing ret_affinity among minimal-conflict candidates so return writes never
                // force caller-save spills when a conflict-free register is available.
                let mut ret_regs = [0u8; MAX_ABI_REGS];
                let mut ret_used = RegMask::EMPTY;
                let mut ri_idx = 0usize;
                while ri_idx < usize::from(f.ret_count) {
                    let chosen = pick_best_write_reg(
                        allocatable.difference(ret_used),
                        &conflict_weight[fi],
                        &ret_affinity[fi],
                    );
                    ret_regs[ri_idx] = chosen;
                    if let Some(bit) = RegMask::singleton(chosen) {
                        ret_used = ret_used.union(bit);
                    }
                    ri_idx += 1;
                }

                // Select scratch registers for the function body strictly by minimum caller-live
                // conflict weight, avoiding already-chosen return registers first.
                let mut scratch_used = RegMask::EMPTY;
                let mut si = 0usize;
                while si < usize::from(f.scratch_regs_needed) {
                    let preferred_pool = allocatable.difference(scratch_used.union(ret_used));
                    let pool = if preferred_pool.is_empty() {
                        allocatable.difference(scratch_used)
                    } else {
                        preferred_pool
                    };
                    let zero_aff = [0u64; MAX_REG_COUNT];
                    let chosen = pick_best_write_reg(pool, &conflict_weight[fi], &zero_aff);
                    if let Some(bit) = RegMask::singleton(chosen) {
                        scratch_used = scratch_used.union(bit);
                    }
                    si += 1;
                }

                let local_clobbers = ret_used.union(scratch_used);
                plans[fi] = CustomAbiPlan {
                    func_id: f.func_id,
                    boundary: AbiBoundary::Internal,
                    preserved_standard_abi: false,
                    param_regs,
                    param_count: f.param_count,
                    ret_regs,
                    ret_count: f.ret_count,
                    clobber_mask: local_clobbers,
                    baseline_spills_per_call: 0,
                    custom_spills_per_call: 0,
                    estimated_spills_saved: 0,
                    estimated_moves_saved: 0,
                };
                internal_customized_count += 1;
            }
        }
        fi += 1;
    }

    // 5. Propagate transitive clobbers bottom-up through the call graph (fixed-point, bounded by `n`).
    //    ExternC plans keep `std_caller_saved` verbatim.
    let mut clob_pass = 0usize;
    while clob_pass < n {
        let mut changed = false;
        for edge in edges {
            let caller_idx = match find_func_index(funcs, edge.caller) {
                Some(idx) => idx,
                None => continue,
            };
            let callee_idx = match find_func_index(funcs, edge.callee) {
                Some(idx) => idx,
                None => continue,
            };
            if funcs[caller_idx].boundary == AbiBoundary::ExternC {
                continue;
            }
            let merged = plans[caller_idx].clobber_mask.union(plans[callee_idx].clobber_mask);
            if merged != plans[caller_idx].clobber_mask {
                plans[caller_idx].clobber_mask = merged;
                changed = true;
            }
        }
        if !changed {
            break;
        }
        clob_pass += 1;
    }

    // 6. Compute exact baseline vs synthesized spills and shuffle moves across all call edges.
    let mut total_spills_saved = 0u64;
    let mut total_moves_saved = 0u64;

    let mut target_idx = 0usize;
    while target_idx < n {
        let f = funcs[target_idx];
        let plan = &mut plans[target_idx];

        let std_p_cnt = f.param_count.min(std_param_max);
        let std_r_cnt = f.ret_count.min(std_ret_max);
        let std_param_mask = RegMask::from_slice(&std_params[..usize::from(std_p_cnt)]);
        let std_ret_mask = RegMask::from_slice(&std_rets[..usize::from(std_r_cnt)]);
        let custom_param_mask = RegMask::from_slice(plan.param_slice());
        let custom_ret_mask = RegMask::from_slice(plan.ret_slice());

        let baseline_callee_saves = f.body_clobbers.intersect(std_callee_saved).count();

        let mut weighted_base_spills = 0u128;
        let mut weighted_custom_spills = 0u128;
        let mut edge_weight_sum = 0u128;
        let mut spills_saved_sum = 0u64;
        let mut moves_saved_sum = 0u64;

        for edge in edges {
            if edge.callee != f.func_id {
                continue;
            }
            let caller_idx = match find_func_index(funcs, edge.caller) {
                Some(idx) => idx,
                None => continue,
            };
            let caller = funcs[caller_idx];

            let base_caller_spills = caller.live_across_calls.intersect(std_caller_saved).count();
            let base_edge_spills = base_caller_spills.saturating_add(baseline_callee_saves);

            let custom_edge_spills = match f.boundary {
                AbiBoundary::ExternC => base_edge_spills,
                AbiBoundary::Internal => {
                    let caller_spills = caller.live_across_calls.intersect(plan.clobber_mask).count();
                    let extern_preserve_spills = match caller.boundary {
                        AbiBoundary::ExternC => {
                            plan.clobber_mask.intersect(std_callee_saved).count()
                        }
                        AbiBoundary::Internal => 0,
                    };
                    caller_spills.saturating_add(extern_preserve_spills)
                }
            };

            let w128 = u128::from(edge.weight);
            weighted_base_spills =
                weighted_base_spills.saturating_add(w128.saturating_mul(u128::from(base_edge_spills)));
            weighted_custom_spills = weighted_custom_spills
                .saturating_add(w128.saturating_mul(u128::from(custom_edge_spills)));
            edge_weight_sum = edge_weight_sum.saturating_add(w128);

            if f.boundary == AbiBoundary::Internal {
                let saved_here = base_edge_spills.saturating_sub(custom_edge_spills);
                spills_saved_sum =
                    spills_saved_sum.saturating_add(edge.weight.saturating_mul(u64::from(saved_here)));

                let base_arg_moves = edge.arg_regs.difference(std_param_mask).count();
                let base_ret_moves = edge.ret_regs.difference(std_ret_mask).count();
                let base_moves = base_arg_moves.saturating_add(base_ret_moves);

                let custom_arg_moves = edge.arg_regs.difference(custom_param_mask).count();
                let custom_ret_moves = edge.ret_regs.difference(custom_ret_mask).count();
                let custom_moves = custom_arg_moves.saturating_add(custom_ret_moves);

                let moves_saved_here = base_moves.saturating_sub(custom_moves);
                moves_saved_sum = moves_saved_sum
                    .saturating_add(edge.weight.saturating_mul(u64::from(moves_saved_here)));
            }
        }

        if edge_weight_sum > 0 {
            plan.baseline_spills_per_call =
                u32::try_from(weighted_base_spills.div_ceil(edge_weight_sum)).unwrap_or(u32::MAX);
            plan.custom_spills_per_call =
                u32::try_from(weighted_custom_spills.div_ceil(edge_weight_sum)).unwrap_or(u32::MAX);
        }
        plan.estimated_spills_saved = spills_saved_sum;
        plan.estimated_moves_saved = moves_saved_sum;

        total_spills_saved = total_spills_saved.saturating_add(spills_saved_sum);
        total_moves_saved = total_moves_saved.saturating_add(moves_saved_sum);
        target_idx += 1;
    }

    Ok(AbiSynthesisResult {
        target,
        plans,
        plan_count: n,
        total_spills_saved,
        total_moves_saved,
        internal_customized_count,
        extern_c_preserved_count,
    })
}

fn find_func_index(funcs: &[FuncAbiSpec<'_>], func_id: u32) -> Option<usize> {
    let mut i = 0usize;
    while i < funcs.len() {
        if funcs[i].func_id == func_id {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Selects the best parameter register from `pool`, maximizing caller `arg_affinity`, then
/// preferring standard parameter order for determinism.
fn pick_best_param_reg(
    pool: RegMask,
    arg_affinity: &[u64; MAX_REG_COUNT],
    conflict_weight: &[u64; MAX_REG_COUNT],
    std_params: &[u8; MAX_ABI_REGS],
    std_param_max: u8,
) -> u8 {
    let mut best_reg = 0u8;
    let mut found = false;
    let mut best_aff = 0u64;
    let mut best_conflict = u64::MAX;
    let mut best_std_rank = usize::MAX;

    let mut r = 0u8;
    while usize::from(r) < MAX_REG_COUNT {
        if pool.contains(r) {
            let ri = usize::from(r);
            let aff = arg_affinity[ri];
            let conf = conflict_weight[ri];
            let rank = std_param_rank(r, std_params, std_param_max);
            let better = !found
                || aff > best_aff
                || (aff == best_aff && conf < best_conflict)
                || (aff == best_aff && conf == best_conflict && rank < best_std_rank);
            if better {
                found = true;
                best_reg = r;
                best_aff = aff;
                best_conflict = conf;
                best_std_rank = rank;
            }
        }
        r += 1;
    }
    best_reg
}

fn std_param_rank(reg: u8, std_params: &[u8; MAX_ABI_REGS], std_param_max: u8) -> usize {
    let mut i = 0usize;
    while i < usize::from(std_param_max) {
        if std_params[i] == reg {
            return i;
        }
        i += 1;
    }
    MAX_ABI_REGS.saturating_add(usize::from(reg))
}

/// Selects a write/clobber register (return or scratch) from `pool`, strictly minimizing caller
/// conflict weight first, then maximizing affinity, then lowest register number.
fn pick_best_write_reg(
    pool: RegMask,
    conflict_weight: &[u64; MAX_REG_COUNT],
    affinity: &[u64; MAX_REG_COUNT],
) -> u8 {
    let mut best_reg = 0u8;
    let mut found = false;
    let mut best_conflict = u64::MAX;
    let mut best_aff = 0u64;

    let mut r = 0u8;
    while usize::from(r) < MAX_REG_COUNT {
        if pool.contains(r) {
            let ri = usize::from(r);
            let conf = conflict_weight[ri];
            let aff = affinity[ri];
            let better = !found
                || conf < best_conflict
                || (conf == best_conflict && aff > best_aff)
                || (conf == best_conflict && aff == best_aff && r < best_reg);
            if better {
                found = true;
                best_reg = r;
                best_conflict = conf;
                best_aff = aff;
            }
        }
        r += 1;
    }
    best_reg
}
