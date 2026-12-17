//! Cross-Boundary Constant, Range & Capability Specializer + `blaze-tab` Report Emitter.
//!
//! Runs a deterministic whole-program priority worklist propagating constant arguments,
//! [`ValidRange`] bounds, and static capability witnesses (`using alloc = BumpAlloc`, etc.) across
//! same-module, cross-module, and cross-RPC boundaries (`CallSite -> SpecializedClone`).
//!
//! Eliminates provably redundant runtime bounds checks and dead capability dispatch branches while
//! strictly enforcing a configurable whole-program code-size growth budget
//! (`max_code_growth_bps`), and emits zero-allocation structured `blaze-tab` reports summarizing
//! layout cache-line savings, ABI spills eliminated, and specialized clones created.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::abi_synth::{AbiBoundary, AbiSynthesisResult, FuncAbiSpec};
use crate::layout_synth::{LayoutPlan, ValidRange};

/// Maximum number of functions modeled in one specialization pass.
pub const MAX_SPEC_FUNCS: usize = 64;
/// Maximum number of parameters tracked per function in the specializer.
pub const MAX_SPEC_PARAMS: usize = 8;
/// Maximum number of specialized clones synthesized in one whole-program pass.
pub const MAX_CLONES: usize = 64;
/// Maximum number of call sites modeled in one specialization pass.
pub const MAX_CALL_SITES: usize = 128;
/// Maximum specialization propagation hop depth (prevents unbounded recursive cloning).
pub const MAX_PROPAGATION_HOPS: u8 = 16;
/// Sentinel `caller_func_id` marking a top-level / entry call site.
pub const ENTRY_CALLER_ID: u32 = u32::MAX;

/// Static capability witness passed through Blaze `using` capability bindings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapabilityWitness {
    /// `using alloc = BumpAlloc` (zero-drop bump arena; deletes free/drop branches).
    BumpAlloc,
    /// `using alloc = FixedSlabAlloc` (fixed-size slab allocator).
    FixedSlabAlloc,
    /// `using io = SansIoNoop` (pure sans-IO witness; deletes ambient IO guards).
    SansIoNoop,
    /// `using clock = DeterministicClock` (virtual DST clock witness).
    DeterministicClock,
    /// Arbitrary static capability witness token identified by a deterministic ID.
    StaticToken(u32),
}

impl CapabilityWitness {
    /// Short stable label for reports and diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BumpAlloc => "BumpAlloc",
            Self::FixedSlabAlloc => "FixedSlabAlloc",
            Self::SansIoNoop => "SansIoNoop",
            Self::DeterministicClock => "DeterministicClock",
            Self::StaticToken(_) => "StaticToken",
        }
    }
}

/// Abstract lattice fact known about one function argument across call boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgFact {
    /// Top element: no static specialization fact known.
    Unknown,
    /// Exact compile-time integer constant.
    ConstInt(i64),
    /// Exact compile-time boolean constant.
    ConstBool(bool),
    /// Proven inclusive integer domain `[min, max]`.
    Range(ValidRange),
    /// Proven static `using` capability witness.
    Capability(CapabilityWitness),
}

impl ArgFact {
    /// True if this fact carries actionable static specialization knowledge.
    #[inline]
    pub const fn is_known(self) -> bool {
        match self {
            Self::Unknown => false,
            Self::Range(r) => r.is_valid(),
            Self::ConstInt(_) | Self::ConstBool(_) | Self::Capability(_) => true,
        }
    }

    /// Sound lattice join `self ⊔ other` over specialization facts.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if !self.is_known() || !other.is_known() {
            return Self::Unknown;
        }
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::ConstInt(a), Self::ConstInt(b)) => {
                if a == b {
                    Self::ConstInt(a)
                } else {
                    let lo = if a < b { a } else { b };
                    let hi = if a > b { a } else { b };
                    Self::Range(ValidRange { min: lo, max: hi })
                }
            }
            (Self::ConstInt(a), Self::Range(r)) | (Self::Range(r), Self::ConstInt(a)) => {
                let lo = if a < r.min { a } else { r.min };
                let hi = if a > r.max { a } else { r.max };
                Self::Range(ValidRange { min: lo, max: hi })
            }
            (Self::Range(a), Self::Range(b)) => Self::Range(a.union(b)),
            (Self::ConstBool(a), Self::ConstBool(b)) => {
                if a == b {
                    Self::ConstBool(a)
                } else {
                    Self::Unknown
                }
            }
            (Self::Capability(a), Self::Capability(b)) => {
                if capability_eq(a, b) {
                    Self::Capability(a)
                } else {
                    Self::Unknown
                }
            }
            (Self::ConstInt(_), Self::ConstBool(_) | Self::Capability(_))
            | (Self::ConstBool(_), Self::ConstInt(_) | Self::Range(_) | Self::Capability(_))
            | (Self::Range(_), Self::ConstBool(_) | Self::Capability(_))
            | (Self::Capability(_), Self::ConstInt(_) | Self::ConstBool(_) | Self::Range(_)) => {
                Self::Unknown
            }
        }
    }
}

const fn capability_eq(a: CapabilityWitness, b: CapabilityWitness) -> bool {
    match (a, b) {
        (CapabilityWitness::BumpAlloc, CapabilityWitness::BumpAlloc)
        | (CapabilityWitness::FixedSlabAlloc, CapabilityWitness::FixedSlabAlloc)
        | (CapabilityWitness::SansIoNoop, CapabilityWitness::SansIoNoop)
        | (CapabilityWitness::DeterministicClock, CapabilityWitness::DeterministicClock) => true,
        (CapabilityWitness::StaticToken(x), CapabilityWitness::StaticToken(y)) => x == y,
        (
            CapabilityWitness::BumpAlloc,
            CapabilityWitness::FixedSlabAlloc
            | CapabilityWitness::SansIoNoop
            | CapabilityWitness::DeterministicClock
            | CapabilityWitness::StaticToken(_),
        )
        | (
            CapabilityWitness::FixedSlabAlloc,
            CapabilityWitness::BumpAlloc
            | CapabilityWitness::SansIoNoop
            | CapabilityWitness::DeterministicClock
            | CapabilityWitness::StaticToken(_),
        )
        | (
            CapabilityWitness::SansIoNoop,
            CapabilityWitness::BumpAlloc
            | CapabilityWitness::FixedSlabAlloc
            | CapabilityWitness::DeterministicClock
            | CapabilityWitness::StaticToken(_),
        )
        | (
            CapabilityWitness::DeterministicClock,
            CapabilityWitness::BumpAlloc
            | CapabilityWitness::FixedSlabAlloc
            | CapabilityWitness::SansIoNoop
            | CapabilityWitness::StaticToken(_),
        )
        | (
            CapabilityWitness::StaticToken(_),
            CapabilityWitness::BumpAlloc
            | CapabilityWitness::FixedSlabAlloc
            | CapabilityWitness::SansIoNoop
            | CapabilityWitness::DeterministicClock,
        ) => false,
    }
}

/// Transfer expression describing how a call site constructs one argument to its callee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallArgExpr {
    /// Direct literal specialization fact supplied at the call site.
    Literal(ArgFact),
    /// Forwards caller's parameter `param_idx` unchanged.
    ForwardParam(u8),
    /// Forwards caller's parameter `param_idx` shifted by constant `delta` (propagates constants & ranges).
    ForwardParamAdd { param_idx: u8, delta: i64 },
    /// Forwards caller's parameter `param_idx` intersected with inclusive `clamp` bounds.
    ForwardParamClamp { param_idx: u8, clamp: ValidRange },
}

/// Architectural boundary crossed by a call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallBoundary {
    SameModule,
    CrossModule,
    CrossRpc,
}

impl CallBoundary {
    /// Canonical lowercase label for `blaze-tab` reports.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SameModule => "same_module",
            Self::CrossModule => "cross_module",
            Self::CrossRpc => "cross_rpc",
        }
    }
}

/// Runtime check or capability dispatch branch inside a function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardKind {
    /// Runtime bounds check `param_idx ∈ required`; eliminated when proven `fact ⊆ required`.
    BoundsCheck { param_idx: u8, required: ValidRange },
    /// Capability dispatch branch; dead fallback eliminated when static capability witness is known.
    CapabilityBranch { param_idx: u8, witness: CapabilityWitness },
    /// Constant equality branch `param_idx == expected`; folded when statically decided.
    ConstBranch { param_idx: u8, expected: i64 },
}

/// Specification of one eliminable runtime check or dead branch inside a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardSpec {
    pub kind: GuardKind,
    /// Machine-code bytes removed from the specialized clone when this guard is eliminated.
    pub dead_branch_bytes: u32,
    /// Estimated CPU cycles saved per invocation when eliminated.
    pub cycles_saved_per_call: u32,
}

/// Function declaration analyzed by the whole-program specializer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuncSpecDecl<'a> {
    pub func_id: u32,
    pub name: &'a str,
    pub module_path: &'a str,
    /// Baseline machine-code size of the unspecialized function in bytes.
    pub base_code_bytes: u32,
    pub param_count: u8,
    /// Byte savings must describe disjoint regions of the original body.
    pub guards: &'a [GuardSpec],
}

/// Weighted call site connecting a caller (or [`ENTRY_CALLER_ID`]) to a callee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallSite {
    pub site_id: u32,
    pub caller_func_id: u32,
    pub callee_func_id: u32,
    pub boundary: CallBoundary,
    pub weight: u64,
    pub args: [CallArgExpr; MAX_SPEC_PARAMS],
    pub arg_count: u8,
}

impl CallSite {
    /// Convenience constructor populating `args` from a slice of up to [`MAX_SPEC_PARAMS`] items.
    pub fn new(
        site_id: u32,
        caller_func_id: u32,
        callee_func_id: u32,
        boundary: CallBoundary,
        weight: u64,
        arg_slice: &[CallArgExpr],
    ) -> Result<Self, SpecializeError> {
        if arg_slice.len() > MAX_SPEC_PARAMS {
            return Err(SpecializeError::TooManyParams {
                func_id: callee_func_id,
                count: arg_slice.len(),
                max: MAX_SPEC_PARAMS,
            });
        }
        let mut args = [CallArgExpr::Literal(ArgFact::Unknown); MAX_SPEC_PARAMS];
        for (slot, &arg) in args.iter_mut().zip(arg_slice) {
            *slot = arg;
        }
        let arg_count = u8::try_from(arg_slice.len()).map_err(SpecializeError::IntegerConversion)?;
        Ok(Self { site_id, caller_func_id, callee_func_id, boundary, weight, args, arg_count })
    }
}

/// Policy configuration enforcing strict whole-program code-size growth limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecializeConfig {
    /// Maximum allowed total code-size growth in basis points (`10_000` = 100%, `1_500` = 15%).
    pub max_code_growth_bps: u32,
    /// Maximum number of distinct specialized clones permitted per original function.
    pub max_clones_per_func: u8,
    /// Minimum call-site PGO weight required to consider specialization.
    pub min_call_weight: u64,
}

impl SpecializeConfig {
    /// Default balanced specialization budget (20% max growth, up to 4 clones per function).
    pub const fn standard() -> Self {
        Self { max_code_growth_bps: 2_000, max_clones_per_func: 4, min_call_weight: 1 }
    }
}

impl Default for SpecializeConfig {
    fn default() -> Self {
        Self::standard()
    }
}

/// Synthesized specialized clone produced for a `(callee, arg_facts)` combination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecializedClone {
    pub clone_id: u32,
    pub orig_func_id: u32,
    pub boundary: CallBoundary,
    /// Propagation hop count from the root fact source (`1` = direct call, `3` = 3-hop chain).
    pub hop_depth: u8,
    pub arg_facts: [ArgFact; MAX_SPEC_PARAMS],
    pub arg_count: u8,
    pub checks_eliminated: u32,
    pub dead_branches_deleted: u32,
    pub dead_branch_bytes_saved: u32,
    pub cycles_saved_per_call: u32,
    pub clone_code_bytes: u32,
    pub call_weight: u64,
}

impl SpecializedClone {
    const EMPTY: Self = Self {
        clone_id: 0,
        orig_func_id: 0,
        boundary: CallBoundary::SameModule,
        hop_depth: 0,
        arg_facts: [ArgFact::Unknown; MAX_SPEC_PARAMS],
        arg_count: 0,
        checks_eliminated: 0,
        dead_branches_deleted: 0,
        dead_branch_bytes_saved: 0,
        cycles_saved_per_call: 0,
        clone_code_bytes: 0,
        call_weight: 0,
    };

    /// Active facts, or an empty slice for an invalid public count.
    #[inline]
    pub fn facts_slice(&self) -> &[ArgFact] {
        crate::active_prefix(&self.arg_facts, usize::from(self.arg_count))
    }
}

/// Binding redirecting a call site to a synthesized [`SpecializedClone`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SiteBinding {
    pub site_id: u32,
    pub clone_id: u32,
}

impl SiteBinding {
    const EMPTY: Self = Self { site_id: 0, clone_id: 0 };
}

/// Complete output of [`specialize_whole_program`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecializeResult {
    pub clones: [SpecializedClone; MAX_CLONES],
    pub clone_count: usize,
    pub bindings: [SiteBinding; MAX_CALL_SITES],
    pub binding_count: usize,
    pub total_base_bytes: u32,
    pub max_allowed_added_bytes: u32,
    pub total_added_bytes: u32,
    pub code_growth_bps: u32,
    pub total_checks_eliminated: u32,
    pub total_dead_branches_deleted: u32,
    pub total_dead_branch_bytes_saved: u32,
    pub total_weighted_cycles_saved: u64,
    pub budget_rejected_count: u32,
}

impl SpecializeResult {
    /// Active clones, or an empty slice for an invalid public count.
    #[inline]
    pub fn clones_slice(&self) -> &[SpecializedClone] {
        crate::active_prefix(&self.clones, self.clone_count)
    }

    /// Active bindings, or an empty slice for an invalid public count.
    #[inline]
    pub fn bindings_slice(&self) -> &[SiteBinding] {
        crate::active_prefix(&self.bindings, self.binding_count)
    }

    /// Looks up the specialized clone bound to `site_id`, if any.
    #[inline]
    pub fn clone_for_site(&self, site_id: u32) -> Option<&SpecializedClone> {
        let binding = self.bindings_slice().iter().find(|b| b.site_id == site_id)?;
        self.clones_slice().iter().find(|c| c.clone_id == binding.clone_id)
    }

    /// Counts how many specialized clones were created for `orig_func_id`.
    #[inline]
    pub fn clones_for_func(&self, orig_func_id: u32) -> usize {
        self.clones_slice().iter().filter(|c| c.orig_func_id == orig_func_id).count()
    }
}

/// Validation and capacity errors returned by [`specialize_whole_program`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecializeError {
    TooManyFuncs { count: usize, max: usize },
    TooManyCallSites { count: usize, max: usize },
    DuplicateFuncId { func_id: u32 },
    DuplicateSiteId { site_id: u32 },
    TooManyParams { func_id: u32, count: usize, max: usize },
    IntegerConversion(core::num::TryFromIntError),
    UnknownFuncId { func_id: u32 },
    InvalidRange { min: i64, max: i64 },
    ParamIndexOutOfBounds { func_id: u32, param_idx: u8, param_count: u8 },
    ArgCountMismatch { site_id: u32, supplied: u8, expected: u8 },
}

#[derive(Clone, Copy)]
struct PendingWork {
    site_id: u32,
    callee_idx: usize,
    boundary: CallBoundary,
    hop_depth: u8,
    weight: u64,
    facts: [ArgFact; MAX_SPEC_PARAMS],
    arg_count: u8,
    weighted_benefit: u128,
    clone_bytes: u32,
    eval: GuardEval,
}

impl PendingWork {
    const EMPTY: Self = Self {
        site_id: 0,
        callee_idx: 0,
        boundary: CallBoundary::SameModule,
        hop_depth: 0,
        weight: 0,
        facts: [ArgFact::Unknown; MAX_SPEC_PARAMS],
        arg_count: 0,
        weighted_benefit: 0,
        clone_bytes: 0,
        eval: GuardEval::EMPTY,
    };
}

/// Runs specialization under a strict code-size growth budget.
///
/// Supply a closed call graph. Model every possible external, exported or indirect
/// entry with an ENTRY_CALLER_ID site and Unknown arguments where unspecified.
/// Even zero-weight calls constrain facts. Original functions remain available.
pub fn specialize_whole_program(
    funcs: &[FuncSpecDecl<'_>],
    call_sites: &[CallSite],
    config: &SpecializeConfig,
) -> Result<SpecializeResult, SpecializeError> {
    let fn_count = funcs.len();
    let func_limit = SpecializeError::TooManyFuncs { count: fn_count, max: MAX_SPEC_FUNCS };
    let site_limit = SpecializeError::TooManyCallSites {
        count: call_sites.len(), max: MAX_CALL_SITES,
    };

    // 1. Validate functions, guards, and compute total baseline code bytes.
    let mut total_base_bytes = 0u32;
    let mut func_order = [(0u32, 0usize); MAX_SPEC_FUNCS];
    let order = func_order.get_mut(..fn_count).ok_or(func_limit)?;
    let mut site_ids = [0u32; MAX_CALL_SITES];
    let ids = site_ids.get_mut(..call_sites.len()).ok_or(site_limit)?;
    for (idx, (slot, f)) in order.iter_mut().zip(funcs).enumerate() {
        *slot = (f.func_id, idx);
    }
    order.sort_unstable();
    let mut previous = ENTRY_CALLER_ID;
    for &(func_id, fi) in order.iter() {
        let f = funcs.get(fi).ok_or(SpecializeError::UnknownFuncId { func_id })?;
        // The synthetic entry already owns this ID.
        if f.func_id == ENTRY_CALLER_ID || f.func_id == previous {
            return Err(SpecializeError::DuplicateFuncId { func_id: f.func_id });
        }
        previous = f.func_id;
        if usize::from(f.param_count) > MAX_SPEC_PARAMS {
            return Err(SpecializeError::TooManyParams {
                func_id: f.func_id,
                count: usize::from(f.param_count),
                max: MAX_SPEC_PARAMS,
            });
        }
        for guard in f.guards {
            validate_guard(f.func_id, f.param_count, guard)?;
        }
        // The public byte counters are u32. Capping the baseline can only
        // tighten the budget. Never saturate the cost charged against it.
        total_base_bytes = total_base_bytes.saturating_add(f.base_code_bytes);
    }

    // 2. Resolve edges once. Site IDs are unique so each can bind at most once.
    let resolve = |func_id| {
        let missing = SpecializeError::UnknownFuncId { func_id };
        let idx = crate::function_index(order, func_id).ok_or(missing)?;
        Ok::<_, SpecializeError>((idx, funcs.get(idx).ok_or(missing)?.param_count))
    };
    for (id, site) in ids.iter_mut().zip(call_sites) {
        *id = site.site_id;
    }
    ids.sort_unstable();
    for (&first, &second) in ids.iter().zip(ids.iter().skip(1)) {
        if first == second {
            return Err(SpecializeError::DuplicateSiteId { site_id: first });
        }
    }
    let mut edges = [(None, 0usize); MAX_CALL_SITES];
    let mut has_incoming = [false; MAX_SPEC_FUNCS];
    let mut has_outgoing = [false; MAX_SPEC_FUNCS];
    for (site, (caller, target)) in call_sites.iter().zip(edges.iter_mut()) {
        let (callee_idx, expected) = resolve(site.callee_func_id)?;
        *target = callee_idx;
        if site.arg_count != expected {
            return Err(SpecializeError::ArgCountMismatch {
                site_id: site.site_id,
                supplied: site.arg_count,
                expected,
            });
        }
        let caller_param_count = if site.caller_func_id == ENTRY_CALLER_ID {
            0u8
        } else {
            let (caller_idx, count) = resolve(site.caller_func_id)?;
            *caller = Some(caller_idx);
            *has_outgoing.get_mut(caller_idx).ok_or(func_limit)? = true;
            count
        };
        *has_incoming.get_mut(callee_idx).ok_or(func_limit)? = true;

        for &arg in site.args.iter().take(usize::from(site.arg_count)) {
            validate_arg_expr(site.caller_func_id, caller_param_count, arg)?;
        }
    }

    let max_allowed_added_bytes = compute_budget_bytes(total_base_bytes, config.max_code_growth_bps);

    // 3. A SiteBinding has no caller-clone key. Its facts must hold for every
    // invocation of that site. Start from top and synchronously refine using
    // ALL incoming edges, independent of weights or which clones can fit.
    // Every round is an overapproximation, even if a cycle hits the hop limit.
    let unknown = [ArgFact::Unknown; MAX_SPEC_PARAMS];
    let entry = (unknown, 0u8);
    let mut inputs = [(unknown, u8::MAX); MAX_SPEC_FUNCS];
    for (input, incoming) in inputs.iter_mut().zip(has_incoming) {
        if !incoming {
            *input = entry;
        }
    }
    for _round in 1..MAX_PROPAGATION_HOPS {
        let mut next = inputs;
        let mut seen = [false; MAX_SPEC_FUNCS];
        for (site, &(caller, target)) in call_sites.iter().zip(edges.iter()) {
            let (facts, distance) = match caller {
                Some(idx) => inputs.get(idx).ok_or(func_limit)?,
                None => &entry,
            };
            let (joined, depth) = next.get_mut(target).ok_or(func_limit)?;
            *depth = (*depth).min(distance.saturating_add(1));
            let args = eval_call_args(site, facts);
            let visited = seen.get_mut(target).ok_or(func_limit)?;
            if *visited {
                for (fact, arg) in joined.iter_mut().zip(args) {
                    *fact = fact.join(arg);
                }
            } else {
                *joined = args;
                *visited = true;
            }
        }
        if next == inputs {
            break;
        }
        inputs = next;
    }

    let mut worklist = [PendingWork::EMPTY; MAX_CALL_SITES];
    let mut work_len = 0usize;
    for (site, &(caller, target)) in call_sites.iter().zip(edges.iter()) {
        let (facts, distance) = match caller {
            Some(idx) => inputs.get(idx).ok_or(func_limit)?,
            None => &entry,
        };
        if *distance < MAX_PROPAGATION_HOPS && site.weight >= config.min_call_weight {
            let evaluated = eval_call_args(site, facts);
            if evaluated.iter().any(|fact| fact.is_known()) {
                *worklist.get_mut(work_len).ok_or(site_limit)? = score_work_item(
                    *funcs.get(target).ok_or(func_limit)?,
                    *has_outgoing.get(target).ok_or(func_limit)?,
                    site, target, distance.saturating_add(1), evaluated,
                );
                work_len = work_len.checked_add(1).ok_or(site_limit)?;
            }
        }
    }
    let pending = worklist.get_mut(..work_len).ok_or(site_limit)?;
    pending.sort_unstable_by(|a, b| {
        // Compare exact benefit per byte. Weight × benefit × size fits 64 + 32 + 32 bits.
        let left = a.weighted_benefit * u128::from(b.clone_bytes.max(1));
        let right = b.weighted_benefit * u128::from(a.clone_bytes.max(1));
        right.cmp(&left)
            .then_with(|| b.weight.cmp(&a.weight))
            .then_with(|| a.hop_depth.cmp(&b.hop_depth))
            .then_with(|| a.site_id.cmp(&b.site_id))
    });

    // 4. Process worklist in strict descending priority order while enforcing code-size budget.
    let mut clones = [SpecializedClone::EMPTY; MAX_CLONES];
    let mut clone_count = 0usize;
    let mut clones_per_func = [0u8; MAX_SPEC_FUNCS];
    let mut bindings = [SiteBinding::EMPTY; MAX_CALL_SITES];
    let mut binding_count = 0usize;

    let mut total_added_bytes = 0u32;
    let mut total_checks_eliminated = 0u32;
    let mut total_dead_branches_deleted = 0u32;
    let mut total_dead_branch_bytes_saved = 0u32;
    let mut total_weighted_cycles_saved = 0u64;
    let mut budget_rejected_count = 0u32;

    for item in pending.iter() {
        let callee = funcs.get(item.callee_idx).ok_or(func_limit)?;
        let eval = item.eval;

        // Skip leaf functions that gain neither guard elimination nor downstream propagation.
        if eval.checks_eliminated == 0
            && eval.dead_branches_deleted == 0
            && !*has_outgoing.get(item.callee_idx).ok_or(func_limit)?
        {
            continue;
        }

        // Deduplicate against existing clones with identical `(orig_func_id, arg_facts)`.
        // eval_call_args initializes every inactive slot to Unknown.
        let existing = clones.iter_mut().take(clone_count).find(|c| {
            c.orig_func_id == callee.func_id && c.arg_count == item.arg_count
                && c.arg_facts == item.facts
        });
        let clone_id = match existing {
            Some(found) => {
                found.call_weight = found.call_weight.saturating_add(item.weight);
                found.clone_id
            }
            None => {
                let clone_bytes = item.clone_bytes;
                let count = clones_per_func.get_mut(item.callee_idx).ok_or(func_limit)?;
                let cost = total_added_bytes.checked_add(clone_bytes);
                let Some(new_total) = cost.filter(|&n| n <= max_allowed_added_bytes) else {
                    budget_rejected_count = budget_rejected_count.saturating_add(1);
                    continue;
                };
                let Some(slot) = clones.get_mut(clone_count) else {
                    budget_rejected_count = budget_rejected_count.saturating_add(1);
                    continue;
                };
                if *count >= config.max_clones_per_func {
                    budget_rejected_count = budget_rejected_count.saturating_add(1);
                    continue;
                }

                clone_count = clone_count.checked_add(1).ok_or(site_limit)?;
                let clone_id = u32::try_from(clone_count).map_err(SpecializeError::IntegerConversion)?;
                *slot = SpecializedClone {
                    clone_id,
                    orig_func_id: callee.func_id,
                    boundary: item.boundary,
                    hop_depth: item.hop_depth,
                    arg_facts: item.facts,
                    arg_count: item.arg_count,
                    checks_eliminated: eval.checks_eliminated,
                    dead_branches_deleted: eval.dead_branches_deleted,
                    dead_branch_bytes_saved: eval.dead_branch_bytes_saved,
                    cycles_saved_per_call: eval.cycles_saved_per_call,
                    clone_code_bytes: clone_bytes,
                    call_weight: item.weight,
                };
                *count = count.saturating_add(1);
                total_added_bytes = new_total;
                total_checks_eliminated =
                    total_checks_eliminated.saturating_add(eval.checks_eliminated);
                total_dead_branches_deleted =
                    total_dead_branches_deleted.saturating_add(eval.dead_branches_deleted);
                total_dead_branch_bytes_saved =
                    total_dead_branch_bytes_saved.saturating_add(eval.dead_branch_bytes_saved);
                clone_id
            }
        };
        total_weighted_cycles_saved = total_weighted_cycles_saved.saturating_add(
            item.weight.saturating_mul(u64::from(eval.cycles_saved_per_call)),
        );
        *bindings.get_mut(binding_count).ok_or(site_limit)? =
            SiteBinding { site_id: item.site_id, clone_id };
        binding_count = binding_count.checked_add(1).ok_or(site_limit)?;
    }

    let code_growth_bps = if total_base_bytes == 0 {
        0
    } else {
        let bps = u64::from(total_added_bytes) * 10_000 / u64::from(total_base_bytes);
        u32::try_from(bps).unwrap_or(u32::MAX)
    };

    Ok(SpecializeResult {
        clones,
        clone_count,
        bindings,
        binding_count,
        total_base_bytes,
        max_allowed_added_bytes,
        total_added_bytes,
        code_growth_bps,
        total_checks_eliminated,
        total_dead_branches_deleted,
        total_dead_branch_bytes_saved,
        total_weighted_cycles_saved,
        budget_rejected_count,
    })
}

fn validate_guard(
    func_id: u32,
    param_count: u8,
    guard: &GuardSpec,
) -> Result<(), SpecializeError> {
    match guard.kind {
        GuardKind::BoundsCheck { param_idx, required } => {
            if param_idx >= param_count {
                return Err(SpecializeError::ParamIndexOutOfBounds {
                    func_id,
                    param_idx,
                    param_count,
                });
            }
            if !required.is_valid() {
                return Err(SpecializeError::InvalidRange {
                    min: required.min,
                    max: required.max,
                });
            }
        }
        GuardKind::CapabilityBranch { param_idx, witness: _ }
        | GuardKind::ConstBranch { param_idx, expected: _ } => {
            if param_idx >= param_count {
                return Err(SpecializeError::ParamIndexOutOfBounds {
                    func_id,
                    param_idx,
                    param_count,
                });
            }
        }
    }
    Ok(())
}

fn validate_arg_expr(
    caller_func_id: u32,
    caller_param_count: u8,
    expr: CallArgExpr,
) -> Result<(), SpecializeError> {
    match expr {
        CallArgExpr::Literal(ArgFact::Range(r)) => {
            if !r.is_valid() {
                return Err(SpecializeError::InvalidRange { min: r.min, max: r.max });
            }
        }
        CallArgExpr::Literal(
            ArgFact::Unknown | ArgFact::ConstInt(_) | ArgFact::ConstBool(_) | ArgFact::Capability(_),
        ) => {}
        CallArgExpr::ForwardParam(param_idx)
        | CallArgExpr::ForwardParamAdd { param_idx, delta: _ } => {
            if caller_func_id == ENTRY_CALLER_ID || param_idx >= caller_param_count {
                return Err(SpecializeError::ParamIndexOutOfBounds {
                    func_id: caller_func_id,
                    param_idx,
                    param_count: caller_param_count,
                });
            }
        }
        CallArgExpr::ForwardParamClamp { param_idx, clamp } => {
            if !clamp.is_valid() {
                return Err(SpecializeError::InvalidRange { min: clamp.min, max: clamp.max });
            }
            if caller_func_id == ENTRY_CALLER_ID || param_idx >= caller_param_count {
                return Err(SpecializeError::ParamIndexOutOfBounds {
                    func_id: caller_func_id,
                    param_idx,
                    param_count: caller_param_count,
                });
            }
        }
    }
    Ok(())
}

fn compute_budget_bytes(total_base_bytes: u32, max_code_growth_bps: u32) -> u32 {
    let scaled = u64::from(total_base_bytes)
        .saturating_mul(u64::from(max_code_growth_bps))
        / 10_000u64;
    u32::try_from(scaled).unwrap_or(u32::MAX)
}

fn compute_clone_code_bytes(base_code_bytes: u32, dead_branch_bytes_saved: u32) -> u32 {
    if base_code_bytes == 0 {
        return 0;
    }
    let floor = base_code_bytes.min(16);
    base_code_bytes.saturating_sub(dead_branch_bytes_saved).max(floor)
}

fn eval_call_args(
    site: &CallSite,
    caller_facts: &[ArgFact; MAX_SPEC_PARAMS],
) -> [ArgFact; MAX_SPEC_PARAMS] {
    let mut out = [ArgFact::Unknown; MAX_SPEC_PARAMS];
    let fact_at = |idx: u8| caller_facts.get(usize::from(idx)).copied().unwrap_or(ArgFact::Unknown);
    for (slot, &arg) in out.iter_mut().zip(site.args.iter()).take(usize::from(site.arg_count)) {
        *slot = match arg {
            CallArgExpr::Literal(fact) => fact,
            CallArgExpr::ForwardParam(p) => fact_at(p),
            CallArgExpr::ForwardParamAdd { param_idx, delta } => {
                match fact_at(param_idx) {
                    ArgFact::ConstInt(v) => match v.checked_add(delta) {
                        Some(shifted) => ArgFact::ConstInt(shifted),
                        None => ArgFact::Unknown,
                    },
                    ArgFact::Range(r) => match r.checked_add(delta) {
                        Some(shifted) => ArgFact::Range(shifted),
                        None => ArgFact::Unknown,
                    },
                    ArgFact::Unknown | ArgFact::ConstBool(_) | ArgFact::Capability(_) => {
                        ArgFact::Unknown
                    }
                }
            }
            CallArgExpr::ForwardParamClamp { param_idx, clamp } => {
                match fact_at(param_idx) {
                    ArgFact::ConstInt(v) => ArgFact::ConstInt(v.max(clamp.min).min(clamp.max)),
                    ArgFact::Range(r) => {
                        if r.max <= clamp.min {
                            ArgFact::ConstInt(clamp.min)
                        } else if r.min >= clamp.max {
                            ArgFact::ConstInt(clamp.max)
                        } else {
                            match r.intersect(clamp) {
                                Some(tight) => ArgFact::Range(tight),
                                None => ArgFact::Unknown,
                            }
                        }
                    }
                    ArgFact::Unknown | ArgFact::ConstBool(_) | ArgFact::Capability(_) => {
                        ArgFact::Unknown
                    }
                }
            }
        };
    }
    out
}

#[derive(Clone, Copy)]
struct GuardEval {
    checks_eliminated: u32,
    dead_branches_deleted: u32,
    dead_branch_bytes_saved: u32,
    cycles_saved_per_call: u32,
}

impl GuardEval {
    const EMPTY: Self = Self {
        checks_eliminated: 0,
        dead_branches_deleted: 0,
        dead_branch_bytes_saved: 0,
        cycles_saved_per_call: 0,
    };
}

fn evaluate_guards(callee: FuncSpecDecl<'_>, facts: &[ArgFact; MAX_SPEC_PARAMS]) -> GuardEval {
    let mut eval = GuardEval::EMPTY;
    let mut remaining = Some(callee.base_code_bytes);
    let fact_at = |idx: u8| facts.get(usize::from(idx)).copied().unwrap_or(ArgFact::Unknown);
    for guard in callee.guards {
        // All declared regions must fit, including those this clone keeps.
        remaining = remaining.and_then(|n| n.checked_sub(guard.dead_branch_bytes));
        let proven = match guard.kind {
            GuardKind::BoundsCheck { param_idx, required } => {
                match fact_at(param_idx) {
                    ArgFact::ConstInt(v) => required.contains(v),
                    ArgFact::Range(r) => r.is_subset_of(required),
                    ArgFact::Unknown | ArgFact::ConstBool(_) | ArgFact::Capability(_) => false,
                }
            }
            GuardKind::CapabilityBranch { param_idx, witness } => {
                fact_at(param_idx) == ArgFact::Capability(witness)
            }
            GuardKind::ConstBranch { param_idx, expected } => {
                match fact_at(param_idx) {
                    ArgFact::ConstInt(_) => true,
                    ArgFact::Range(r) => r.min == r.max || !r.contains(expected),
                    ArgFact::Unknown | ArgFact::ConstBool(_) | ArgFact::Capability(_) => false,
                }
            }
        };
        if proven {
            let count = match guard.kind {
                GuardKind::BoundsCheck { .. } => &mut eval.checks_eliminated,
                GuardKind::CapabilityBranch { .. } | GuardKind::ConstBranch { .. } => {
                    &mut eval.dead_branches_deleted
                }
            };
            *count = count.saturating_add(1);
            eval.dead_branch_bytes_saved =
                eval.dead_branch_bytes_saved.saturating_add(guard.dead_branch_bytes);
            eval.cycles_saved_per_call =
                eval.cycles_saved_per_call.saturating_add(guard.cycles_saved_per_call);
        }
    }
    // Inconsistent size estimates cannot justify any budget discount.
    if remaining.is_none() {
        eval.dead_branch_bytes_saved = 0;
    }
    eval
}

fn score_work_item(
    callee: FuncSpecDecl<'_>,
    has_outgoing: bool,
    site: &CallSite,
    callee_idx: usize,
    hop_depth: u8,
    facts: [ArgFact; MAX_SPEC_PARAMS],
) -> PendingWork {
    let weight = site.weight;
    let eval = evaluate_guards(callee, &facts);
    let known_cnt = facts.iter().filter(|fact| fact.is_known())
        .fold(0u32, |count, _| count.saturating_add(1));
    let forward_bonus = if has_outgoing { 25u32 } else { 0u32 };
    let benefit = eval
        .checks_eliminated
        .saturating_add(eval.dead_branches_deleted)
        .saturating_mul(100)
        .saturating_add(eval.cycles_saved_per_call)
        .saturating_add(known_cnt.saturating_mul(10))
        .saturating_add(forward_bonus)
        .max(1);
    let clone_bytes = compute_clone_code_bytes(callee.base_code_bytes, eval.dead_branch_bytes_saved);

    PendingWork {
        site_id: site.site_id,
        callee_idx,
        boundary: site.boundary,
        hop_depth,
        weight,
        facts,
        arg_count: site.arg_count,
        weighted_benefit: u128::from(weight) * u128::from(benefit),
        clone_bytes,
        eval,
    }
}

// ============================================================================
// Zero-allocation structured `blaze-tab` optimization report emitter
// ============================================================================

/// Fixed-capacity UTF-8 text buffer written without heap allocation or `core::fmt`.
#[derive(Clone, Copy, Debug)]
pub struct ReportBuf<const N: usize> {
    bytes: [u8; N],
    len: usize,
    truncated: bool,
}

impl<const N: usize> ReportBuf<N> {
    /// Creates an empty report buffer.
    pub const fn new() -> Self {
        Self { bytes: [0u8; N], len: 0, truncated: false }
    }

    /// Number of valid UTF-8 bytes written so far.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if zero bytes have been written.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// True if any write exceeded capacity `N`.
    #[inline]
    pub const fn is_truncated(&self) -> bool {
        self.truncated
    }

    /// Valid UTF-8 view of the formatted report (truncation always stops on a UTF-8 boundary).
    #[inline]
    pub fn as_str(&self) -> &str {
        // Writes accept only ASCII bytes and whole UTF-8 prefixes.
        core::str::from_utf8(crate::active_prefix(&self.bytes, self.len)).unwrap_or_default()
    }

    #[inline]
    fn push_byte(&mut self, b: u8) {
        if self.truncated {
            return;
        }
        if !b.is_ascii() {
            self.truncated = true;
            return;
        }
        match self.bytes.get_mut(self.len) {
            Some(slot) => {
                *slot = b;
                self.len = self.len.saturating_add(1);
            }
            None => self.truncated = true,
        }
    }

    fn push_str(&mut self, s: &str) {
        if self.truncated {
            return;
        }
        let Some(tail) = self.bytes.get_mut(self.len..) else {
            self.truncated = true;
            return;
        };
        let mut len = tail.len().min(s.len());
        while !s.is_char_boundary(len) {
            len = len.saturating_sub(1);
        }
        for (slot, &byte) in tail.iter_mut().zip(s.as_bytes()).take(len) {
            *slot = byte;
        }
        self.len = self.len.saturating_add(len);
        self.truncated = len < s.len();
    }

    fn push_u64(&mut self, mut n: u64) {
        // u64::MAX has 20 decimal digits. NUL marks unused slots.
        let mut tmp = [0u8; 20];
        for slot in &mut tmp {
            let Ok(digit) = u8::try_from(n % 10) else {
                self.truncated = true;
                return;
            };
            *slot = b'0'.saturating_add(digit);
            n /= 10;
            if n == 0 {
                break;
            }
        }
        for &digit in tmp.iter().rev().skip_while(|&&d| d == 0) {
            self.push_byte(digit);
        }
    }

    fn push_bool(&mut self, v: bool) {
        self.push_str(if v { "true" } else { "false" });
    }

    fn push_func_name<'a>(&mut self, mut funcs: impl Iterator<Item = (u32, &'a str)>, id: u32) {
        match funcs.find(|&(key, _)| key == id) {
            Some((_, name)) => self.push_tab_text(name),
            None => self.push_byte(b'_'),
        }
    }

    fn push_tab_text(&mut self, s: &str) {
        if is_bare_tab_ident(s) {
            self.push_str(s);
            return;
        }
        self.push_byte(b'"');
        let mut char_buf = [0u8; 4];
        for ch in s.chars() {
            match ch {
                '"' => self.push_str("\\\""),
                '\\' => self.push_str("\\\\"),
                '\n' => self.push_str("\\n"),
                '\r' => self.push_str("\\r"),
                '\t' => self.push_str("\\t"),
                control if control < ' ' => {
                    let value = u32::from(control);
                    self.push_str("\\u00");
                    for nibble in [value >> 4, value & 15] {
                        let Some(digit) = char::from_digit(nibble, 16) else {
                            self.truncated = true;
                            return;
                        };
                        self.push_str(digit.encode_utf8(&mut char_buf));
                    }
                }
                other => self.push_str(other.encode_utf8(&mut char_buf)),
            }
        }
        self.push_byte(b'"');
    }
}

impl<const N: usize> Default for ReportBuf<N> {
    fn default() -> Self {
        Self::new()
    }
}

fn is_bare_tab_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if matches!(s, "null" | "true" | "false" | "inf" | "nan" | "_") {
        return false;
    }
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    for &b in bytes {
        if !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'/' | b':' | b'-')) {
            return false;
        }
    }
    true
}

/// One named type's layout plan entry for [`WholeOptReport`].
#[derive(Clone, Copy, Debug)]
pub struct LayoutReportEntry<'a> {
    pub type_name: &'a str,
    pub plan: &'a LayoutPlan,
}

/// Combined whole-program optimization results rendered as structured `blaze-tab` tables.
#[derive(Clone, Copy, Debug)]
pub struct WholeOptReport<'a> {
    pub layouts: &'a [LayoutReportEntry<'a>],
    pub abi_funcs: &'a [FuncAbiSpec<'a>],
    pub abi: &'a AbiSynthesisResult,
    pub spec_funcs: &'a [FuncSpecDecl<'a>],
    pub spec: &'a SpecializeResult,
}

/// Formats a complete, machine-parseable `blaze-tab` optimization report covering layout
/// cache-line savings, custom internal ABI spills eliminated, and specialized clones created.
pub fn format_whole_opt_blaze_tab<const N: usize>(report: &WholeOptReport<'_>) -> ReportBuf<N> {
    let mut out = ReportBuf::<N>::new();

    // 1. Layout synthesis table
    out.push_str(
        "[[type orig_bytes hot_bytes before_lines after_lines bytes_saved_pct soa_promoted bitpack_bytes_saved];",
    );
    for entry in report.layouts {
        let p = entry.plan;
        out.push_str("\n  [");
        out.push_tab_text(entry.type_name);
        out.push_byte(b' ');
        out.push_u64(u64::from(p.hot_cold.orig_struct_bytes));
        out.push_byte(b' ');
        out.push_u64(u64::from(p.hot_cold.hot_part_bytes));
        out.push_byte(b' ');
        out.push_u64(u64::from(p.traffic.before_lines_per_iter));
        out.push_byte(b' ');
        out.push_u64(u64::from(p.traffic.after_lines_per_iter));
        out.push_byte(b' ');
        out.push_u64(u64::from(p.traffic.bytes_saved_pct));
        out.push_byte(b' ');
        out.push_bool(p.soa.promoted);
        out.push_byte(b' ');
        out.push_u64(u64::from(p.bit_pack.bytes_saved));
        out.push_byte(b']');
    }
    out.push_str("]\n");

    // 2. Custom ABI synthesis table
    out.push_str(
        "[[func target boundary custom_abi before_spills after_spills spills_saved moves_saved];",
    );
    for plan in report.abi.plans_slice() {
        let boundary_str = match plan.boundary {
            AbiBoundary::Internal => "internal",
            AbiBoundary::ExternC => "extern_c",
        };
        out.push_str("\n  [");
        out.push_func_name(report.abi_funcs.iter().map(|f| (f.func_id, f.name)), plan.func_id);
        out.push_byte(b' ');
        out.push_str(report.abi.target.as_str());
        out.push_byte(b' ');
        out.push_str(boundary_str);
        out.push_byte(b' ');
        out.push_bool(!plan.preserved_standard_abi);
        out.push_byte(b' ');
        out.push_u64(u64::from(plan.baseline_spills_per_call));
        out.push_byte(b' ');
        out.push_u64(u64::from(plan.custom_spills_per_call));
        out.push_byte(b' ');
        out.push_u64(plan.estimated_spills_saved);
        out.push_byte(b' ');
        out.push_u64(plan.estimated_moves_saved);
        out.push_byte(b']');
    }
    out.push_str("]\n");

    // 3. Cross-boundary specialization table
    out.push_str(
        "[[clone_id func boundary hop_depth checks_elim branches_del branch_bytes_saved clone_bytes];",
    );
    for clone in report.spec.clones_slice() {
        out.push_str("\n  [");
        out.push_u64(u64::from(clone.clone_id));
        out.push_byte(b' ');
        out.push_func_name(report.spec_funcs.iter().map(|f| (f.func_id, f.name)), clone.orig_func_id);
        out.push_byte(b' ');
        out.push_str(clone.boundary.as_str());
        out.push_byte(b' ');
        out.push_u64(u64::from(clone.hop_depth));
        out.push_byte(b' ');
        out.push_u64(u64::from(clone.checks_eliminated));
        out.push_byte(b' ');
        out.push_u64(u64::from(clone.dead_branches_deleted));
        out.push_byte(b' ');
        out.push_u64(u64::from(clone.dead_branch_bytes_saved));
        out.push_byte(b' ');
        out.push_u64(u64::from(clone.clone_code_bytes));
        out.push_byte(b']');
    }
    out.push_str("]\n");

    // 4. Aggregate whole-program summary row
    let mut total_lines_saved = 0u64;
    let mut total_bitpack_saved = 0u64;
    for entry in report.layouts {
        let saved_lines = entry
            .plan
            .traffic
            .before_lines_per_iter
            .saturating_sub(entry.plan.traffic.after_lines_per_iter);
        total_lines_saved = total_lines_saved.saturating_add(u64::from(saved_lines));
        total_bitpack_saved =
            total_bitpack_saved.saturating_add(u64::from(entry.plan.bit_pack.bytes_saved));
    }

    out.push_str(
        "[[layout_lines_saved bitpack_bytes_saved abi_spills_saved spec_clones checks_elim branches_del code_growth_bps budget_rejected];",
    );
    out.push_str("\n  [");
    out.push_u64(total_lines_saved);
    out.push_byte(b' ');
    out.push_u64(total_bitpack_saved);
    out.push_byte(b' ');
    out.push_u64(report.abi.total_spills_saved);
    out.push_byte(b' ');
    out.push_u64(u64::try_from(report.spec.clones_slice().len()).unwrap_or(u64::MAX));
    out.push_byte(b' ');
    out.push_u64(u64::from(report.spec.total_checks_eliminated));
    out.push_byte(b' ');
    out.push_u64(u64::from(report.spec.total_dead_branches_deleted));
    out.push_byte(b' ');
    out.push_u64(u64::from(report.spec.code_growth_bps));
    out.push_byte(b' ');
    out.push_u64(u64::from(report.spec.budget_rejected_count));
    out.push_str("]]\n");

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const POLICY: SpecializeConfig = SpecializeConfig {
        max_code_growth_bps: 30_000,
        max_clones_per_func: 4,
        min_call_weight: 1,
    };

    const BRANCH: GuardSpec = GuardSpec {
        kind: GuardKind::ConstBranch { param_idx: 0, expected: 9 },
        dead_branch_bytes: 0,
        cycles_saved_per_call: 1,
    };

    fn function(func_id: u32, guards: &[GuardSpec]) -> FuncSpecDecl<'_> {
        FuncSpecDecl {
            func_id, name: "f", module_path: "m", base_code_bytes: 100, param_count: 1, guards,
        }
    }

    fn site(id: u32, caller: u32, callee: u32, arg: CallArgExpr) -> Result<CallSite, SpecializeError> {
        CallSite::new(id, caller, callee, CallBoundary::SameModule, 1, &[arg])
    }

    #[test]
    fn joined_site_has_one_binding_and_includes_cold_and_recursive_inputs() -> Result<(), SpecializeError> {
        let funcs = [function(1, &[]), function(2, &[BRANCH])];
        let a = site(1, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(ArgFact::ConstInt(1)))?;
        let b = site(2, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(ArgFact::ConstInt(3)))?;
        let out = site(3, 1, 2, CallArgExpr::ForwardParam(0))?;
        let plan = specialize_whole_program(&funcs, &[a, b, out], &POLICY)?;
        assert_eq!(plan.binding_count, 3);
        let expected: &[ArgFact] = &[ArgFact::Range(ValidRange { min: 1, max: 3 })];
        assert_eq!(plan.clone_for_site(3).map(SpecializedClone::facts_slice), Some(expected));
        assert_eq!(Ok(plan), specialize_whole_program(&funcs, &[out, b, a], &POLICY));
        let cold = CallSite {
            weight: 0,
            ..site(2, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(ArgFact::Unknown))?
        };
        let cycle = site(2, 1, 1, CallArgExpr::ForwardParamAdd { param_idx: 0, delta: 1 })?;
        for input in [cold, cycle] {
            let result = specialize_whole_program(&funcs, &[a, input, out], &POLICY)?;
            assert!(result.clone_for_site(3).is_none());
            assert!(result.clone_for_site(2).is_none());
        }
        Ok(())
    }

    #[test]
    fn oversized_call_reports_the_full_argument_count() {
        let args = [CallArgExpr::Literal(ArgFact::Unknown); 256];
        assert_eq!(
            CallSite::new(1, ENTRY_CALLER_ID, 2, CallBoundary::SameModule, 1, &args),
            Err(SpecializeError::TooManyParams { func_id: 2, count: 256, max: MAX_SPEC_PARAMS }),
        );
    }

    #[test]
    fn entry_identity_and_capability_must_match_exactly() -> Result<(), SpecializeError> {
        let entry = function(ENTRY_CALLER_ID, &[]);
        assert_eq!(
            specialize_whole_program(&[entry], &[], &POLICY),
            Err(SpecializeError::DuplicateFuncId { func_id: ENTRY_CALLER_ID }),
        );
        let guards = [GuardSpec {
            kind: GuardKind::CapabilityBranch {
                param_idx: 0, witness: CapabilityWitness::StaticToken(1),
            },
            ..BRANCH
        }];
        let arg = ArgFact::Capability(CapabilityWitness::StaticToken(2));
        let call = site(1, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(arg))?;
        let plan = specialize_whole_program(&[function(1, &guards)], &[call], &POLICY)?;
        assert_eq!(plan.clone_count, 0);
        Ok(())
    }

    #[test]
    fn invalid_join_noninteger_clamp_and_overflow_cannot_create_proofs() -> Result<(), SpecializeError> {
        let invalid = ArgFact::Range(ValidRange { min: 1, max: -1 });
        assert_eq!(invalid.join(ArgFact::ConstInt(0)), ArgFact::Unknown);
        let clamp = ValidRange { min: 0, max: 5 };
        let call = site(1, 1, 2, CallArgExpr::ForwardParamClamp { param_idx: 0, clamp })?;
        for fact in [ArgFact::Unknown, ArgFact::ConstBool(true), ArgFact::Capability(CapabilityWitness::BumpAlloc)] {
            assert_eq!(eval_call_args(&call, &[fact; MAX_SPEC_PARAMS]).first(), Some(&ArgFact::Unknown));
        }
        let add = site(2, 1, 2, CallArgExpr::ForwardParamAdd { param_idx: 0, delta: 1 })?;
        let range = ArgFact::Range(ValidRange { min: 0, max: i64::MAX });
        for fact in [range, ArgFact::ConstInt(i64::MAX)] {
            assert_eq!(eval_call_args(&add, &[fact; MAX_SPEC_PARAMS]).first(), Some(&ArgFact::Unknown));
        }
        Ok(())
    }

    #[test]
    fn saturated_limit_and_impossible_guard_savings_do_not_admit_extra_clones() -> Result<(), SpecializeError> {
        let a = site(1, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(ArgFact::ConstInt(1)))?;
        let b = site(2, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(ArgFact::ConstInt(2)))?;
        let huge = FuncSpecDecl { base_code_bytes: u32::MAX, ..function(1, &[BRANCH]) };
        let result = specialize_whole_program(&[huge], &[b, a], &POLICY)?;
        assert_eq!(result.total_added_bytes, u32::MAX);
        assert_eq!(result.budget_rejected_count, 1);
        assert!(result.clone_for_site(1).is_some());
        let guards = [GuardSpec { dead_branch_bytes: u32::MAX, ..BRANCH }; 2];
        let funcs = [function(1, &guards)];
        let tight = SpecializeConfig { max_code_growth_bps: 5_000, ..POLICY };
        let plan = specialize_whole_program(&funcs, &[a], &tight)?;
        assert_eq!(plan.clone_count, 0);
        Ok(())
    }

    #[test]
    fn inconsistent_unproven_guard_invalidates_the_discount() -> Result<(), SpecializeError> {
        let guards = [
            GuardSpec { dead_branch_bytes: 80, ..BRANCH },
            GuardSpec {
                kind: GuardKind::BoundsCheck {
                    param_idx: 0, required: ValidRange { min: 0, max: 1 },
                },
                dead_branch_bytes: 40,
                ..BRANCH
            },
        ];
        let call = site(1, ENTRY_CALLER_ID, 1, CallArgExpr::Literal(ArgFact::ConstInt(9)))?;
        let tight = SpecializeConfig { max_code_growth_bps: 5_000, ..POLICY };
        let plan = specialize_whole_program(&[function(1, &guards)], &[call], &tight)?;
        assert_eq!(plan.budget_rejected_count, 1);
        assert_eq!(plan.clone_count, 0);
        Ok(())
    }

    #[test]
    fn report_integer_extremes_and_zero_capacity() {
        let mut out = ReportBuf::<22>::new();
        out.push_u64(0);
        out.push_byte(b' ');
        out.push_u64(u64::MAX);
        assert_eq!(out.as_str(), "0 18446744073709551615");
        assert!(!out.is_truncated());
        let mut empty = ReportBuf::<0>::new();
        empty.push_str("é");
        assert!(empty.is_truncated());
        assert_eq!(empty.as_str(), "");
    }

    #[test]
    fn priority_distinguishes_large_clones_with_small_benefits() -> Result<(), SpecializeError> {
        let funcs = [
            FuncSpecDecl { base_code_bytes: 300_000, ..function(1, &[BRANCH]) },
            FuncSpecDecl { base_code_bytes: 200_000, ..function(2, &[BRANCH]) },
        ];
        let arg = CallArgExpr::Literal(ArgFact::ConstInt(9));
        let sites = [site(1, ENTRY_CALLER_ID, 1, arg)?, site(2, ENTRY_CALLER_ID, 2, arg)?];
        let policy = SpecializeConfig { max_code_growth_bps: 6_000, ..POLICY };
        let plan = specialize_whole_program(&funcs, &sites, &policy)?;
        assert!(plan.clone_for_site(2).is_some());
        assert!(plan.clone_for_site(1).is_none());
        Ok(())
    }

    #[test]
    fn report_quotes_ascii_controls() {
        let mut out = ReportBuf::<32>::new();
        out.push_tab_text("a\0\u{1f}b");
        assert_eq!(out.as_str(), "\"a\\u0000\\u001fb\"");
    }

    #[test]
    fn truncated_report_stays_a_utf8_prefix() {
        let mut out = ReportBuf::<2>::new();
        out.push_str("aé");
        out.push_byte(b'b');
        out.push_str("c");
        assert!(out.is_truncated());
        assert_eq!(out.as_str(), "a");
    }
}
