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
    pub const fn from_slice(mut regs: &[u8]) -> Self {
        let mut bits = 0u32;
        while let [r, rest @ ..] = regs {
            if let Some(mask) = Self::singleton(*r) {
                bits |= mask.bits();
            }
            regs = rest;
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
    /// ARM64 / AArch64 AAPCS64 (`x0..=x7` args, `x0/x1` results, `x0..=x17` caller-saved, `x19..=x28` callee-saved).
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
            Self::Aapcs64 => ([0, 1, 0, 0, 0, 0, 0, 0], 2),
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
    /// Registers potentially overwritten from argument setup through return, including
    /// transitive callees. Save intersecting live values before setup, even on cold edges.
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

    /// Active parameter register assignments, empty for a malformed count.
    #[inline]
    pub fn param_slice(&self) -> &[u8] {
        crate::active_prefix(&self.param_regs, usize::from(self.param_count))
    }

    /// Active return-value register assignments, empty for a malformed count.
    #[inline]
    pub fn ret_slice(&self) -> &[u8] {
        crate::active_prefix(&self.ret_regs, usize::from(self.ret_count))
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
    /// Active plans in input order, empty for a malformed count.
    #[inline]
    pub fn plans_slice(&self) -> &[CustomAbiPlan] {
        crate::active_prefix(&self.plans, self.plan_count)
    }

    /// Looks up the synthesized ABI plan for `func_id`.
    #[inline]
    pub fn plan_for(&self, func_id: u32) -> Option<&CustomAbiPlan> {
        self.plans_slice().iter().find(|plan| plan.func_id == func_id)
    }
}

/// Validation and capacity errors returned by [`synthesize_custom_abis`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiError {
    /// Function count exceeds [`MAX_FUNCS`].
    TooManyFuncs { count: usize, max: usize },
    /// Two functions declared the same `func_id`.
    DuplicateFuncId { func_id: u32 },
    /// Parameter or return count exceeds the register limit for this boundary.
    TooManyAbiRegs { func_id: u32, count: u8, max: usize },
    /// Simultaneously reserved parameter, return and scratch registers exceed capacity.
    InsufficientRegisters { func_id: u32, requested: u8, available: u32 },
    /// Call edge references a `func_id` not present in `funcs`.
    UnknownFuncId { func_id: u32 },
}

/// Synthesizes conflict-free custom register ABIs for [`AbiBoundary::Internal`] call clusters
/// while strictly preserving the target standard ABI at every [`AbiBoundary::ExternC`] edge.
/// Include every possible target. Exported and address-taken functions with unknown
/// callers require ExternC. Spill caller-live intersections before argument setup.
/// ExternC wrappers must restore nonvolatile registers overwritten by their own
/// bodies or any descendant, including calls using a custom ABI.
pub fn synthesize_custom_abis(
    target: TargetAbi,
    funcs: &[FuncAbiSpec<'_>],
    edges: &[CallEdge],
) -> Result<AbiSynthesisResult, AbiError> {
    let n = funcs.len();
    let capacity_error = AbiError::TooManyFuncs { count: n, max: MAX_FUNCS };
    let function_bit = |idx: usize| {
        let shift = u32::try_from(idx).map_err(|_| capacity_error)?;
        1u64.checked_shl(shift).ok_or(capacity_error)
    };

    let allocatable = target.allocatable_mask();
    let allocatable_count = allocatable.count();
    let std_caller_saved = target.std_caller_saved();
    let std_callee_saved = target.std_callee_saved();
    let (std_params, std_param_max) = target.std_param_regs();
    let (std_rets, std_ret_max) = target.std_ret_regs();

    // Resolve arbitrary IDs once into a bounded, sorted directory.
    let mut directory = [(0u32, 0usize); MAX_FUNCS];
    let index = directory.get_mut(..n).ok_or(capacity_error)?;
    for (i, (entry, f)) in index.iter_mut().zip(funcs).enumerate() {
        *entry = (f.func_id, i);
    }
    index.sort_unstable_by_key(|entry| entry.0);
    for pair in index.windows(2) {
        if let [first, second] = pair {
            if first.0 == second.0 {
                return Err(AbiError::DuplicateFuncId { func_id: first.0 });
            }
        }
    }
    let resolve = |id: u32| {
        let slot = index.binary_search_by_key(&id, |entry| entry.0)
            .map_err(|_| AbiError::UnknownFuncId { func_id: id })?;
        index.get(slot).map(|entry| entry.1).ok_or(capacity_error)
    };

    // Register-only plans cannot describe omitted stack arguments or indirect returns.
    let demand = |f: &FuncAbiSpec<'_>| {
        f.param_count.saturating_add(f.ret_count).saturating_add(f.scratch_regs_needed)
    };
    for f in funcs {
        let (param_limit, ret_limit) = match f.boundary {
            AbiBoundary::ExternC => (usize::from(std_param_max), usize::from(std_ret_max)),
            AbiBoundary::Internal => (MAX_ABI_REGS, MAX_ABI_REGS),
        };
        if usize::from(f.param_count) > param_limit {
            return Err(AbiError::TooManyAbiRegs {
                func_id: f.func_id,
                count: f.param_count,
                max: param_limit,
            });
        }
        if usize::from(f.ret_count) > ret_limit {
            return Err(AbiError::TooManyAbiRegs {
                func_id: f.func_id,
                count: f.ret_count,
                max: ret_limit,
            });
        }
        if u32::from(f.scratch_regs_needed) > allocatable_count {
            return Err(AbiError::InsufficientRegisters {
                func_id: f.func_id,
                requested: f.scratch_regs_needed,
                available: allocatable_count,
            });
        }
        // No lifetime proof permits reuse inside an internal plan. The three
        // counts are bounded above by 8, 8 and 32 respectively at this point.
        if f.boundary == AbiBoundary::Internal {
            let requested = demand(f);
            if u32::from(requested) > allocatable_count {
                return Err(AbiError::InsufficientRegisters {
                    func_id: f.func_id,
                    requested,
                    available: allocatable_count,
                });
            }
        }
    }

    // 2. Validate call edges and accumulate direct conflict/affinity weights per function.
    let mut conflict_weight = [[0u64; MAX_REG_COUNT]; MAX_FUNCS];
    let mut arg_affinity = [[0u64; MAX_REG_COUNT]; MAX_FUNCS];
    let mut ret_affinity = [[0u64; MAX_REG_COUNT]; MAX_FUNCS];
    let mut callers = [0u64; MAX_FUNCS];
    let mut callees = [0u64; MAX_FUNCS];
    let mut capacity = [[0u64; MAX_FUNCS]; MAX_FUNCS];

    for edge in edges {
        let caller_idx = resolve(edge.caller)?;
        let callee_idx = resolve(edge.callee)?;
        *callers.get_mut(callee_idx).ok_or(capacity_error)? |= function_bit(caller_idx)?;
        *callees.get_mut(caller_idx).ok_or(capacity_error)? |= function_bit(callee_idx)?;
        let weight = edge.weight.max(1);
        let cap = capacity.get_mut(caller_idx)
            .and_then(|row| row.get_mut(callee_idx)).ok_or(capacity_error)?;
        *cap = (*cap).max(weight);

        // ExternC callers must also preserve nonvolatile registers.
        let caller = funcs.get(caller_idx).ok_or(capacity_error)?;
        let caller_live = match caller.boundary {
            AbiBoundary::Internal => caller.live_across_calls,
            AbiBoundary::ExternC => caller.live_across_calls.union(std_callee_saved),
        };

        let conflicts = conflict_weight.get_mut(callee_idx).ok_or(capacity_error)?;
        let args = arg_affinity.get_mut(callee_idx).ok_or(capacity_error)?;
        let rets = ret_affinity.get_mut(callee_idx).ok_or(capacity_error)?;
        for (r, ((conflict, arg), ret)) in (0u8..32).zip(conflicts.iter_mut().zip(args).zip(rets)) {
            if caller_live.contains(r) {
                *conflict = conflict.saturating_add(weight);
            }
            if edge.arg_regs.contains(r) {
                *arg = arg.saturating_add(edge.weight);
            }
            if edge.ret_regs.contains(r) {
                *ret = ret.saturating_add(edge.weight);
            }
        }
    }

    // 3. Each increase selects a larger direct weight or edge capacity, a finite
    // set even in recursive components. Only revisit changed sources.
    let mut pending = 0u64;
    for i in 0..n {
        pending |= function_bit(i)?;
    }
    let all = pending;
    while let Some(caller_idx) = pop_index(&mut pending) {
        let mut outgoing = *callees.get(caller_idx).ok_or(capacity_error)?;
        let source = *conflict_weight.get(caller_idx).ok_or(capacity_error)?;
        let caps = capacity.get(caller_idx).ok_or(capacity_error)?;
        while let Some(callee_idx) = pop_index(&mut outgoing) {
            if funcs.get(callee_idx).ok_or(capacity_error)?.boundary == AbiBoundary::ExternC {
                continue;
            }
            let cap = *caps.get(callee_idx).ok_or(capacity_error)?;
            let dest = conflict_weight.get_mut(callee_idx).ok_or(capacity_error)?;
            for (&direct, weight) in source.iter().zip(dest) {
                let inherited = direct.min(cap);
                if inherited > *weight {
                    *weight = inherited;
                    pending |= function_bit(callee_idx)?;
                }
            }
        }
    }

    // 4. Color each function's own registers (ExternC strictly untouched; Internal colored by
    //    weighted conflict/affinity).
    let mut plans = [CustomAbiPlan::EMPTY; MAX_FUNCS];
    let mut internal_customized_count = 0usize;
    let mut extern_c_preserved_count = 0usize;

    for (fi, (plan, f)) in plans.iter_mut().zip(funcs).enumerate() {
        match f.boundary {
            AbiBoundary::ExternC => {
                let p_cnt = f.param_count;
                let r_cnt = f.ret_count;
                let mut p_regs = [0u8; MAX_ABI_REGS];
                let mut r_regs = [0u8; MAX_ABI_REGS];
                for (dst, src) in p_regs.iter_mut().zip(std_params).take(usize::from(p_cnt)) {
                    *dst = src;
                }
                for (dst, src) in r_regs.iter_mut().zip(std_rets).take(usize::from(r_cnt)) {
                    *dst = src;
                }
                *plan = CustomAbiPlan {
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
                extern_c_preserved_count = extern_c_preserved_count.saturating_add(1);
            }
            AbiBoundary::Internal => {
                let conflicts = conflict_weight.get(fi).ok_or(capacity_error)?;
                let args = arg_affinity.get(fi).ok_or(capacity_error)?;
                let rets = ret_affinity.get(fi).ok_or(capacity_error)?;
                let exhausted = AbiError::InsufficientRegisters {
                    func_id: f.func_id,
                    requested: demand(f),
                    available: allocatable_count,
                };
                // Each selection removes exactly one register from the common pool.
                let mut pool = allocatable;
                let mut param_regs = [0u8; MAX_ABI_REGS];
                let mut ret_regs = [0u8; MAX_ABI_REGS];
                for reg in param_regs.iter_mut().take(usize::from(f.param_count)) {
                    *reg = pick_reg(&mut pool, conflicts, args, |r| {
                        std_params.iter().take(usize::from(std_param_max))
                            .position(|&param| param == r)
                            .unwrap_or(MAX_ABI_REGS.saturating_add(usize::from(r)))
                    }).ok_or(exhausted)?;
                }
                for reg in ret_regs.iter_mut().take(usize::from(f.ret_count)) {
                    *reg = pick_reg(&mut pool, conflicts, rets, usize::from).ok_or(exhausted)?;
                }
                for _ in 0..f.scratch_regs_needed {
                    pick_reg(&mut pool, conflicts, &[0u64; MAX_REG_COUNT], usize::from)
                        .ok_or(exhausted)?;
                }
                let used = allocatable.difference(pool);

                // A linker veneer can overwrite IP0/IP1 even for an internal call.
                let veneer = std_caller_saved.difference(allocatable);
                let local_clobbers = f.body_clobbers.union(used).union(veneer);
                *plan = CustomAbiPlan {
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
                internal_customized_count = internal_customized_count.saturating_add(1);
            }
        }
    }

    // 5. Each changed caller gains at least one clobber bit before requeue.
    //    ExternC plans keep `std_caller_saved` verbatim.
    pending = all;
    while let Some(callee_idx) = pop_index(&mut pending) {
        let mut incoming = *callers.get(callee_idx).ok_or(capacity_error)?;
        let clobbers = plans.get(callee_idx).ok_or(capacity_error)?.clobber_mask;
        while let Some(caller_idx) = pop_index(&mut incoming) {
            let caller = plans.get_mut(caller_idx).ok_or(capacity_error)?;
            if caller.boundary == AbiBoundary::ExternC {
                continue;
            }
            let merged = caller.clobber_mask.union(clobbers);
            if merged != caller.clobber_mask {
                caller.clobber_mask = merged;
                pending |= function_bit(caller_idx)?;
            }
        }
    }

    // 6. Accumulate per-callee estimates in one pass over call sites.
    let mut total_spills_saved = 0u64;
    let mut total_moves_saved = 0u64;

    let mut totals = [(0u128, 0u128, 0u128); MAX_FUNCS];
    let mut move_totals = [(0u128, 0u128); MAX_FUNCS];
    for edge in edges {
        let target_idx = resolve(edge.callee)?;
        let caller = funcs.get(resolve(edge.caller)?).ok_or(capacity_error)?;
        let f = funcs.get(target_idx).ok_or(capacity_error)?;
        let plan = plans.get(target_idx).ok_or(capacity_error)?;

        let std_p_cnt = f.param_count.min(std_param_max);
        let std_r_cnt = f.ret_count.min(std_ret_max);
        let std_param_mask =
            RegMask::from_slice(crate::active_prefix(&std_params, usize::from(std_p_cnt)));
        let std_ret_mask =
            RegMask::from_slice(crate::active_prefix(&std_rets, usize::from(std_r_cnt)));
        let custom_param_mask = RegMask::from_slice(plan.param_slice());
        let custom_ret_mask = RegMask::from_slice(plan.ret_slice());

        let baseline_callee_saves = f.body_clobbers.intersect(std_callee_saved).count();

        let base = caller.live_across_calls.intersect(std_caller_saved).count()
            .saturating_add(baseline_callee_saves);
        let custom = match f.boundary {
            AbiBoundary::ExternC => base,
            AbiBoundary::Internal => {
                let preserve = match caller.boundary {
                    AbiBoundary::ExternC => plan.clobber_mask.intersect(std_callee_saved).count(),
                    AbiBoundary::Internal => 0,
                };
                // The caller's live temporary and its incoming nonvolatile value
                // may be distinct even when they occupy the same register.
                caller.live_across_calls.intersect(plan.clobber_mask).count()
                    .saturating_add(preserve)
            }
        };
        let weight = u128::from(edge.weight);
        let (baseline, synthesized, weights) = totals.get_mut(target_idx).ok_or(capacity_error)?;
        *baseline = baseline.saturating_add(weight.saturating_mul(u128::from(base)));
        *synthesized = synthesized.saturating_add(weight.saturating_mul(u128::from(custom)));
        *weights = weights.saturating_add(weight);
        if f.boundary == AbiBoundary::Internal {
            let base_moves = edge.arg_regs.difference(std_param_mask).count()
                .saturating_add(edge.ret_regs.difference(std_ret_mask).count());
            let custom_moves = edge.arg_regs.difference(custom_param_mask).count()
                .saturating_add(edge.ret_regs.difference(custom_ret_mask).count());
            // A shuffle saved at one site can introduce a shuffle at another.
            let (before, after) = move_totals.get_mut(target_idx).ok_or(capacity_error)?;
            *before = before.saturating_add(weight.saturating_mul(u128::from(base_moves)));
            *after = after.saturating_add(weight.saturating_mul(u128::from(custom_moves)));
        }
    }

    for ((plan, &spills), &(base_moves, custom_moves)) in
        plans.iter_mut().take(n).zip(&totals).zip(&move_totals)
    {
        let (weighted_base_spills, weighted_custom_spills, edge_weight_sum) = spills;
        plan.estimated_moves_saved =
            u64::try_from(base_moves.saturating_sub(custom_moves)).unwrap_or(u64::MAX);
        if edge_weight_sum > 0 {
            plan.baseline_spills_per_call =
                u32::try_from(crate::ceil_ratio(weighted_base_spills, edge_weight_sum))
                    .unwrap_or(u32::MAX);
            plan.custom_spills_per_call =
                u32::try_from(crate::ceil_ratio(weighted_custom_spills, edge_weight_sum))
                    .unwrap_or(u32::MAX);
        }
        plan.estimated_spills_saved =
            u64::try_from(weighted_base_spills.saturating_sub(weighted_custom_spills))
                .unwrap_or(u64::MAX);
        total_spills_saved = total_spills_saved.saturating_add(plan.estimated_spills_saved);
        total_moves_saved = total_moves_saved.saturating_add(plan.estimated_moves_saved);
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

fn pop_index(bits: &mut u64) -> Option<usize> {
    let lower = bits.checked_sub(1)?;
    // A set bit's index is in 0..64 on every supported pointer width.
    let idx = usize::try_from(bits.trailing_zeros()).unwrap_or(usize::MAX);
    *bits &= lower;
    Some(idx)
}

/// Remove the minimum-conflict register, preferring strong affinity, then ABI order.
fn pick_reg(
    pool: &mut RegMask,
    conflicts: &[u64; MAX_REG_COUNT],
    affinity: &[u64; MAX_REG_COUNT],
    rank: impl Fn(u8) -> usize,
) -> Option<u8> {
    let (reg, _) = (0u8..32)
        .zip(conflicts.iter().zip(affinity))
        .filter(|&(r, _)| pool.contains(r))
        .min_by_key(|&(r, (&conflict, &score))| (conflict, core::cmp::Reverse(score), rank(r)))?;
    *pool = pool.difference(RegMask::singleton(reg)?);
    Some(reg)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FUNC: FuncAbiSpec<'static> = FuncAbiSpec {
        func_id: 1,
        name: "f",
        boundary: AbiBoundary::Internal,
        param_count: 1,
        ret_count: 1,
        live_across_calls: RegMask::EMPTY,
        body_clobbers: RegMask::EMPTY,
        scratch_regs_needed: 1,
    };

    #[test]
    fn full_cluster_propagates_the_highest_function_bit() {
        let mut funcs = [FUNC; MAX_FUNCS];
        for (id, f) in (0u32..).zip(&mut funcs) {
            f.func_id = id;
        }
        funcs[63].body_clobbers = RegMask::from_slice(&[28]);
        let edge = CallEdge {
            caller: 0,
            callee: 63,
            weight: u64::MAX,
            arg_regs: RegMask::EMPTY,
            ret_regs: RegMask::EMPTY,
        };
        let plan = synthesize_custom_abis(TargetAbi::Aapcs64, &funcs, &[edge])
            .expect("full cluster");
        assert!(plan.plan_for(0).expect("caller").clobber_mask.contains(28));
        assert_eq!(plan.plan_for(63).expect("callee").baseline_spills_per_call, 1);
    }

    #[test]
    fn register_only_ffi_rejects_stack_arguments_and_indirect_results() {
        for (target, params, results, limit) in [
            (TargetAbi::Win64, 5, 1, 4),
            (TargetAbi::SysV64, 7, 1, 6),
            (TargetAbi::Aapcs64, 1, 3, 2),
        ] {
            let f = FuncAbiSpec {
                boundary: AbiBoundary::ExternC,
                param_count: params,
                ret_count: results,
                ..FUNC
            };
            assert_eq!(
                synthesize_custom_abis(target, &[f], &[]),
                Err(AbiError::TooManyAbiRegs { func_id: 1, count: params.max(results), max: limit })
            );
        }
    }

    #[test]
    fn overlapping_affinities_cannot_alias_arguments_results_or_scratch() {
        let f = FuncAbiSpec { scratch_regs_needed: 13, ..FUNC };
        assert_eq!(
            synthesize_custom_abis(TargetAbi::Win64, &[f], &[]),
            Err(AbiError::InsufficientRegisters { func_id: 1, requested: 15, available: 14 })
        );
        let affinity = RegMask::from_slice(&[3]);
        let edge = CallEdge { caller: 1, callee: 1, weight: 1, arg_regs: affinity, ret_regs: affinity };
        let result = synthesize_custom_abis(TargetAbi::Win64, &[FUNC], &[edge]).expect("self edge");
        let plan = result.plans[0];
        assert_eq!(plan.param_slice(), &[3]);
        assert_ne!(plan.param_slice(), plan.ret_slice());
        assert!(plan.clobber_mask.contains(3));
        assert_eq!(plan.clobber_mask.count(), 3);
    }

    #[test]
    fn shuffle_savings_charge_sites_that_lose_the_standard_register() {
        let hot = CallEdge {
            caller: 1,
            callee: 1,
            weight: 2,
            arg_regs: RegMask::from_slice(&[3]),
            ret_regs: RegMask::EMPTY,
        };
        let cold = CallEdge { weight: 1, arg_regs: RegMask::from_slice(&[1]), ..hot };
        let result = synthesize_custom_abis(TargetAbi::Win64, &[FUNC], &[hot, cold])
            .expect("two sites calling the same function");
        assert_eq!(result.total_moves_saved, 1);
    }

    #[test]
    fn recursive_clobbers_include_cold_edges_and_stop_at_ffi() {
        let first = FuncAbiSpec { live_across_calls: RegMask::from_slice(&[0]), ..FUNC };
        let second = FuncAbiSpec { func_id: 2, body_clobbers: RegMask::from_slice(&[21]), ..FUNC };
        let ffi = FuncAbiSpec { func_id: 3, boundary: AbiBoundary::ExternC, ..FUNC };
        let edge = CallEdge {
            caller: 1,
            callee: 2,
            weight: 0,
            arg_regs: RegMask::EMPTY,
            ret_regs: RegMask::EMPTY,
        };
        let edges = [edge, CallEdge { caller: 2, callee: 1, ..edge }, CallEdge { caller: 3, ..edge }];
        let result = synthesize_custom_abis(TargetAbi::Aapcs64, &[first, second, ffi], &edges)
            .expect("recursive cluster");
        for plan in &result.plans[..2] {
            assert!(plan.clobber_mask.contains(21));
            assert!(plan.clobber_mask.contains(16));
            assert!(plan.clobber_mask.contains(17));
            assert!(!plan.clobber_mask.contains(0));
        }
        assert_eq!(result.plans[2].clobber_mask, TargetAbi::Aapcs64.std_caller_saved());
    }
}
