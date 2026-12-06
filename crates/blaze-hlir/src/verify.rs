//! Single-pass iterative RVSDG verifier for [`HlirModule`] (Rule 74: verify once).
//!
//! Checks:
//! 1. **Region-tree integrity:** every function root and child region is in bounds, visited at
//!    most once (strict tree, zero cycles or aliased regions), and within [`MAX_REGION_DEPTH`].
//! 2. **Lexical RVSDG scoping:** every operand [`ValId`] is in bounds and defined in an enclosing
//!    ancestor region or earlier in the current region.
//! 3. **Type & arity soundness:** every scalar, memory, control-flow (`If`/`Switch`/`For`/`While`),
//!    and combinator (`Source`/`Map`/`Filter`/`Zip`/`Reduce`/`Scan`/`Tile`/`FusedPipeline`) node
//!    matches its exact input/output types and region port signatures.
//! 4. **Linear state-edge discipline:** each [`HlirTy::State`] token is consumed at most once per
//!    region, forbidding implicit side-effect reordering.
//! 5. **GPU uniformity & barrier convergence:** [`NodeKind::Barrier`] is refused loudly if any
//!    enclosing conditional or `While` loop has a non-[`Uniformity::Uniform`] control predicate.
//! 6. **Cypress linear `EventArray` async verification:** every `Signal` must be awaited by at
//!    least one `Wait`, every `Wait` must reference a declared `Signal` in the same region scope,
//!    and the combined dataflow + `EventArray` dependency graph must be acyclic (deadlock-free).
//! 7. **Deterministic BLAKE3 proof token:** mints [`VerifiedHlir`] (private fields; cannot be
//!    forged outside this module).

use core::alloc::Allocator;

use blaze_blake3::{Engine, Hasher, Mode};
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};

use crate::ir::{
    AddrSpace, BinaryOp, EffectMask, EventId, EventOp, FusedSink, FusedStage, GpuBuiltinKind,
    HlirModule, HlirTy, MonoidOp, NodeId, NodeKind, ProcKind, RegionId, RegionKind, ScalarTy,
    UnaryOp, Uniformity, ValDef, ValId, u32_to_usize, usize_to_u32_sat,
};

#[inline]
const fn region_kind_tag(rk: RegionKind) -> u8 {
    match rk {
        RegionKind::FuncRoot => 0,
        RegionKind::IfThen => 1,
        RegionKind::IfElse => 2,
        RegionKind::SwitchArm => 3,
        RegionKind::ForBody => 4,
        RegionKind::WhileCond => 5,
        RegionKind::WhileBody => 6,
        RegionKind::Combinator => 7,
        RegionKind::TileBody => 8,
    }
}

#[inline]
const fn uniformity_tag(u: Uniformity) -> u8 {
    match u {
        Uniformity::Uniform => 0,
        Uniformity::SubgroupUniform => 1,
        Uniformity::ThreadVarying => 2,
    }
}

#[inline]
const fn proc_kind_tag(p: ProcKind) -> u8 {
    match p {
        ProcKind::TmaCopy => 0,
        ProcKind::Mma => 1,
        ProcKind::Compute => 2,
        ProcKind::CommPut => 3,
    }
}

#[inline]
const fn scalar_ty_tag(s: ScalarTy) -> u8 {
    match s {
        ScalarTy::Bool => 0,
        ScalarTy::I32 => 1,
        ScalarTy::U32 => 2,
        ScalarTy::I64 => 3,
        ScalarTy::U64 => 4,
        ScalarTy::F32 => 5,
        ScalarTy::F64 => 6,
    }
}

#[inline]
const fn binary_op_tag(op: BinaryOp) -> u8 {
    match op {
        BinaryOp::Add => 0,
        BinaryOp::Sub => 1,
        BinaryOp::Mul => 2,
        BinaryOp::Div => 3,
        BinaryOp::Rem => 4,
        BinaryOp::Min => 5,
        BinaryOp::Max => 6,
        BinaryOp::And => 7,
        BinaryOp::Or => 8,
        BinaryOp::Xor => 9,
        BinaryOp::Shl => 10,
        BinaryOp::Shr => 11,
        BinaryOp::Eq => 12,
        BinaryOp::Ne => 13,
        BinaryOp::Lt => 14,
        BinaryOp::Le => 15,
        BinaryOp::Gt => 16,
        BinaryOp::Ge => 17,
        BinaryOp::Pow => 18,
        BinaryOp::Atan2 => 19,
    }
}

#[inline]
const fn gpu_builtin_tag(k: GpuBuiltinKind) -> u8 {
    match k {
        GpuBuiltinKind::GlobalId => 0,
        GpuBuiltinKind::LocalId => 1,
        GpuBuiltinKind::WorkgroupId => 2,
        GpuBuiltinKind::NumWorkgroups => 3,
    }
}

#[inline]
const fn monoid_op_tag(op: MonoidOp) -> u8 {
    match op {
        MonoidOp::Add => 0,
        MonoidOp::Mul => 1,
        MonoidOp::Min => 2,
        MonoidOp::Max => 3,
    }
}

/// Maximum permitted RVSDG region nesting depth (Rule 18: bounded work).
pub const MAX_REGION_DEPTH: usize = 64;

/// Default hardware workgroup-shared SRAM budget in bytes (32 KiB for Apple Silicon / WGSL).
pub const DEFAULT_MAX_SHARED_BYTES: u32 = 32_768;

/// Default maximum static loop iteration count exempt from dynamic fuel instrumentation.
pub const DEFAULT_MAX_STATIC_ITERS: u64 = 1_048_576;

/// Default per-thread GPU loop fuel budget for dynamically bounded loops.
pub const DEFAULT_GPU_LOOP_FUEL: u32 = 65_536;

/// Typed error returned when [`verify_module`] rejects an [`HlirModule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HlirVerifyError {
    /// Module contains zero functions.
    EmptyModule,
    /// Region ID is out of bounds.
    InvalidRegion { region: RegionId },
    /// Node ID is out of bounds.
    InvalidNode { node: NodeId },
    /// Value ID is out of bounds or not in lexical RVSDG scope.
    OutOfScopeValue { region: RegionId, val: ValId },
    /// A region is referenced by more than one parent (violating RVSDG tree structure).
    SharedRegion { region: RegionId },
    /// Region nesting exceeded [`MAX_REGION_DEPTH`].
    NestingTooDeep { limit: usize },
    /// Type mismatch on an operand or region result.
    TypeMismatch { region: RegionId, node: Option<NodeId>, what: &'static str },
    /// Arity mismatch on node inputs, outputs, or region params/results.
    ArityMismatch { region: RegionId, node: Option<NodeId>, what: &'static str },
    /// A linear [`HlirTy::State`] token was consumed more than once.
    DuplicateStateUse { region: RegionId, state: ValId },
    /// A [`NodeKind::Barrier`] appears inside a non-uniform (`ThreadVarying`) control-flow region.
    NonUniformBarrier { region: RegionId, node: NodeId },
    /// A combinator (`Map`/`Filter`) body region performs side effects.
    ImpureCombinatorRegion { node: NodeId, region: RegionId },
    /// Invalid GPU thread axis (must be `0..=2`).
    InvalidAxis { node: NodeId, axis: u8 },
    /// A Cypress [`crate::ir::EventArray`] op references an out-of-bounds or unreachable node.
    InvalidEventNode { event: EventId, node: NodeId },
    /// Two `EventOp::Signal` operations declared the same linear [`EventId`].
    DuplicateEventSignal { event: EventId },
    /// A linear `EventOp::Signal` token was never awaited by any `EventOp::Wait`.
    UnawaitedEventSignal { event: EventId, producer_node: NodeId },
    /// An `EventOp::Wait` references an undeclared [`EventId`] with no matching `Signal`.
    UndeclaredEventWait { event: EventId, consumer_node: NodeId },
    /// An `EventOp::Signal` and its matching `EventOp::Wait` reside in different RVSDG regions.
    CrossRegionEvent { event: EventId, producer_region: RegionId, consumer_region: RegionId },
    /// The combined RVSDG dataflow + [`crate::ir::EventArray`] graph contains a deadlock cycle.
    EventDeadlockCycle { region: RegionId, node: NodeId },
    /// Function index is out of bounds for GPU safety verification.
    InvalidFuncIndex { index: usize, count: usize },
    /// Non-Pod or unsupported GPU scalar type rejected under `GpuSafetyPolicy::require_pod`.
    NonPodGpuType { region: RegionId, val: ValId, ty: ScalarTy },
    /// Workgroup-shared memory usage exceeded `GpuSafetyPolicy::max_shared_bytes`.
    SharedMemoryLimitExceeded { bytes: u32, limit: u32 },
    /// Kernel has dynamically bounded loops but `GpuSafetyPolicy::loop_fuel == 0`.
    ZeroLoopFuel,
}

impl HlirVerifyError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::EmptyModule => "HLIR module has no functions",
            Self::InvalidRegion { .. } => "HLIR invalid region",
            Self::InvalidNode { .. } => "HLIR invalid node",
            Self::OutOfScopeValue { .. } => "HLIR value is out of lexical scope",
            Self::SharedRegion { .. } => "HLIR region is referenced by more than one parent",
            Self::NestingTooDeep { .. } => "HLIR region nesting exceeded limit",
            Self::TypeMismatch { what, .. } | Self::ArityMismatch { what, .. } => what,
            Self::DuplicateStateUse { .. } => "HLIR linear state token consumed twice",
            Self::NonUniformBarrier { .. } => {
                "HLIR barrier executes inside non-uniform divergent control flow"
            }
            Self::ImpureCombinatorRegion { .. } => {
                "HLIR combinator requires pure body region, but region has effects"
            }
            Self::InvalidAxis { .. } => "HLIR GpuThreadId/GpuBuiltin has invalid axis",
            Self::InvalidFuncIndex { .. } => "HLIR GPU safety: invalid function index",
            Self::NonPodGpuType { .. } => {
                "HLIR GPU safety: value has non-Pod/unsupported GPU scalar type"
            }
            Self::SharedMemoryLimitExceeded { .. } => {
                "HLIR GPU safety: shared memory exceeds policy limit"
            }
            Self::ZeroLoopFuel => {
                "HLIR GPU safety: dynamic loop requires non-zero loop_fuel budget"
            }
            Self::InvalidEventNode { .. } => {
                "HLIR event references invalid or unreachable node"
            }
            Self::DuplicateEventSignal { .. } => "HLIR linear event signaled more than once",
            Self::UnawaitedEventSignal { .. } => {
                "HLIR linear event signaled with no matching Wait"
            }
            Self::UndeclaredEventWait { .. } => "HLIR event Wait references undeclared event",
            Self::CrossRegionEvent { .. } => "HLIR event crosses regions",
            Self::EventDeadlockCycle { .. } => {
                "HLIR combined dataflow + EventArray graph has an async deadlock cycle"
            }
        }
    }
}

impl core::fmt::Display for HlirVerifyError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

/// Unforgeable Rule-74 proof token witnessing that an [`HlirModule`] passed full RVSDG
/// structural, lexical-scoping, type, state-linearity, and GPU uniformity verification.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedHlir {
    func_count: u32,
    region_count: u32,
    node_count: u32,
    val_count: u32,
    digest: [u8; 32],
}

impl VerifiedHlir {
    #[inline]
    pub const fn func_count(&self) -> u32 {
        self.func_count
    }

    #[inline]
    pub const fn region_count(&self) -> u32 {
        self.region_count
    }

    #[inline]
    pub const fn node_count(&self) -> u32 {
        self.node_count
    }

    #[inline]
    pub const fn val_count(&self) -> u32 {
        self.val_count
    }

    /// Deterministic BLAKE3 content digest of the verified RVSDG module.
    #[inline]
    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }
}

/// Active frame on the iterative region verification stack.
#[derive(Clone, Copy)]
struct VerifyFrame {
    region: RegionId,
    /// Index into `module.region_nodes(region)` of the next node to verify.
    next_node: usize,
    /// Number of values in `scope_stack` before entering this region.
    scope_mark: usize,
    /// Control-flow uniformity context inherited from enclosing Gamma/Theta nodes.
    ctrl_uniformity: Uniformity,
    /// If `true`, all nodes inside this region must be pure (combinator bodies).
    require_pure: bool,
    /// Whether this region's params have already been pushed onto `scope_stack`.
    entered: bool,
}

/// Verifies `module` once and mints a [`VerifiedHlir`] proof token.
pub fn verify_module<'id, A: Allocator>(
    module: &HlirModule<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedHlir, HlirVerifyError> {
    if module.func_count() == 0 {
        return Err(HlirVerifyError::EmptyModule);
    }

    let r_count = module.region_count();
    let v_count = module.val_count();
    let n_count = module.node_count();

    let mut region_seen = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    region_seen.resize(alloc, r_count, false);

    let mut in_scope = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u8>| v.free(alloc));
    in_scope.resize(alloc, v_count, 0);

    let mut state_consumed = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    state_consumed.resize(alloc, v_count, false);

    let mut node_region = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    node_region.resize(alloc, n_count, u32::MAX);

    let mut scope_stack = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
    let mut stack = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, VerifyFrame>| v.free(alloc));

    for func_idx in 0..module.func_count() {
        let Some(&func) = module.funcs.as_slice().get(func_idx) else {
            continue;
        };
        push_region_frame(
            module,
            func.root_region,
            Uniformity::Uniform,
            false,
            region_seen.as_mut_slice(),
            &mut stack,
            alloc,
        )?;

        while let Some(frame) = stack.as_mut_slice().last_mut() {
            let rid = frame.region;
            if !frame.entered {
                frame.entered = true;
                frame.scope_mark = scope_stack.len();
                for &p in module.region_params(rid) {
                    let Some(slot) = in_scope.as_mut_slice().get_mut(p.index()) else {
                        return Err(HlirVerifyError::OutOfScopeValue { region: rid, val: p });
                    };
                    *slot = slot.saturating_add(1);
                    scope_stack.push(alloc, p);
                }
            }

            let nodes = module.region_nodes(rid);
            let ctrl_unif = frame.ctrl_uniformity;
            let require_pure = frame.require_pure;

            if let Some(&nid) = nodes.get(frame.next_node) {
                frame.next_node += 1;

                let Some(nr_slot) = node_region.as_mut_slice().get_mut(nid.index()) else {
                    return Err(HlirVerifyError::InvalidNode { node: nid });
                };
                *nr_slot = rid.0;

                let (Some(&kind), Some(&effects)) =
                    (module.node_kinds().get(nid.index()), module.node_effects().get(nid.index()))
                else {
                    return Err(HlirVerifyError::InvalidNode { node: nid });
                };
                let outputs = module.node_outputs(nid);

                if require_pure && !effects.is_pure() {
                    return Err(HlirVerifyError::ImpureCombinatorRegion { node: nid, region: rid });
                }

                // Check operands, types, state linearity, and queue any child regions.
                let mut child_regions = [(RegionId(0), Uniformity::Uniform, false); 16];
                let mut child_count = 0usize;

                verify_node(
                    module,
                    rid,
                    nid,
                    kind,
                    outputs,
                    ctrl_unif,
                    in_scope.as_slice(),
                    state_consumed.as_mut_slice(),
                    &mut child_regions,
                    &mut child_count,
                )?;

                // Bring this node's outputs into scope for subsequent nodes in `rid`.
                for &out_v in outputs {
                    let Some(slot) = in_scope.as_mut_slice().get_mut(out_v.index()) else {
                        return Err(HlirVerifyError::OutOfScopeValue { region: rid, val: out_v });
                    };
                    *slot = slot.saturating_add(1);
                    scope_stack.push(alloc, out_v);
                }

                // Push child regions in reverse order so they verify in source order.
                if let Some(children) = child_regions.get(..child_count) {
                    for &(child_r, child_u, child_pure) in children.iter().rev() {
                        push_region_frame(
                            module,
                            child_r,
                            child_u,
                            child_pure,
                            region_seen.as_mut_slice(),
                            &mut stack,
                            alloc,
                        )?;
                    }
                }
            } else {
                // Finished all nodes in `rid`: verify every region result is in scope.
                for &rv in module.region_results(rid) {
                    if in_scope.as_slice().get(rv.index()).copied().unwrap_or(0) == 0 {
                        return Err(HlirVerifyError::OutOfScopeValue { region: rid, val: rv });
                    }
                }
                let mark = frame.scope_mark;
                stack.pop();
                while scope_stack.len() > mark {
                    if let Some(v) = scope_stack.pop()
                        && let Some(slot) = in_scope.as_mut_slice().get_mut(v.index())
                    {
                        *slot = slot.saturating_sub(1);
                    }
                }
            }
        }
    }

    verify_events(module, node_region.as_slice(), alloc)?;

    let digest = compute_digest(module);
    Ok(VerifiedHlir {
        func_count: usize_to_u32_sat(module.func_count()),
        region_count: usize_to_u32_sat(r_count),
        node_count: usize_to_u32_sat(n_count),
        val_count: usize_to_u32_sat(v_count),
        digest,
    })
}

fn push_region_frame<'id, A: Allocator>(
    module: &HlirModule<'id>,
    region: RegionId,
    ctrl_uniformity: Uniformity,
    require_pure: bool,
    region_seen: &mut [bool],
    stack: &mut UnmanagedVec<'id, VerifyFrame>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), HlirVerifyError> {
    if region.index() >= module.region_count() {
        return Err(HlirVerifyError::InvalidRegion { region });
    }
    let Some(seen_slot) = region_seen.get_mut(region.index()) else {
        return Err(HlirVerifyError::InvalidRegion { region });
    };
    if *seen_slot {
        return Err(HlirVerifyError::SharedRegion { region });
    }
    if stack.len() >= MAX_REGION_DEPTH {
        return Err(HlirVerifyError::NestingTooDeep { limit: MAX_REGION_DEPTH });
    }
    *seen_slot = true;
    stack.push(
        alloc,
        VerifyFrame {
            region,
            next_node: 0,
            scope_mark: 0,
            ctrl_uniformity,
            require_pure,
            entered: false,
        },
    );
    Ok(())
}

#[inline]
fn require_val(
    module: &HlirModule<'_>,
    region: RegionId,
    in_scope: &[u8],
    val: ValId,
) -> Result<HlirTy, HlirVerifyError> {
    if in_scope.get(val.index()).copied().unwrap_or(0) == 0 {
        return Err(HlirVerifyError::OutOfScopeValue { region, val });
    }
    module
        .val_ty(val)
        .ok_or(HlirVerifyError::OutOfScopeValue { region, val })
}

#[inline]
fn consume_state(
    module: &HlirModule<'_>,
    region: RegionId,
    node: NodeId,
    in_scope: &[u8],
    state_consumed: &mut [bool],
    state: ValId,
) -> Result<(), HlirVerifyError> {
    let ty = require_val(module, region, in_scope, state)?;
    if !ty.is_state() {
        return Err(HlirVerifyError::TypeMismatch {
            region,
            node: Some(node),
            what: "expected State token",
        });
    }
    let Some(slot) = state_consumed.get_mut(state.index()) else {
        return Err(HlirVerifyError::OutOfScopeValue { region, val: state });
    };
    if *slot {
        return Err(HlirVerifyError::DuplicateStateUse { region, state });
    }
    *slot = true;
    Ok(())
}

fn push_child(
    children: &mut [(RegionId, Uniformity, bool); 16],
    count: &mut usize,
    region: RegionId,
    unif: Uniformity,
    require_pure: bool,
) -> Result<(), HlirVerifyError> {
    let Some(slot) = children.get_mut(*count) else {
        return Err(HlirVerifyError::NestingTooDeep { limit: children.len() });
    };
    *slot = (region, unif, require_pure);
    *count += 1;
    Ok(())
}

fn verify_node(
    module: &HlirModule<'_>,
    region: RegionId,
    node: NodeId,
    kind: NodeKind,
    outputs: &[ValId],
    ctrl_unif: Uniformity,
    in_scope: &[u8],
    state_consumed: &mut [bool],
    children: &mut [(RegionId, Uniformity, bool); 16],
    child_count: &mut usize,
) -> Result<(), HlirVerifyError> {
    let expect_out = |idx: usize, expected: HlirTy, what: &'static str| -> Result<(), HlirVerifyError> {
        let Some(&v) = outputs.get(idx) else {
            return Err(HlirVerifyError::ArityMismatch { region, node: Some(node), what });
        };
        if module.val_ty(v) != Some(expected) {
            return Err(HlirVerifyError::TypeMismatch { region, node: Some(node), what });
        }
        Ok(())
    };

    match kind {
        NodeKind::ConstI32(_) => expect_out(0, HlirTy::I32, "ConstI32 output must be i32")?,
        NodeKind::ConstU32(_) => expect_out(0, HlirTy::U32, "ConstU32 output must be u32")?,
        NodeKind::ConstI64(_) => expect_out(0, HlirTy::I64, "ConstI64 output must be i64")?,
        NodeKind::ConstF32(_) => expect_out(0, HlirTy::F32, "ConstF32 output must be f32")?,
        NodeKind::ConstBool(_) => expect_out(0, HlirTy::BOOL, "ConstBool output must be bool")?,

        NodeKind::Unary { op, arg } => {
            let arg_ty = require_val(module, region, in_scope, arg)?;
            let Some(scalar) = arg_ty.scalar() else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Unary operand must be scalar",
                });
            };
            let out_ty = match op {
                UnaryOp::Cast(dst) => HlirTy::Scalar(dst),
                UnaryOp::Neg
                | UnaryOp::Not
                | UnaryOp::Abs
                | UnaryOp::Sqrt
                | UnaryOp::Exp
                | UnaryOp::Sin
                | UnaryOp::Cos
                | UnaryOp::Floor
                | UnaryOp::Fract
                | UnaryOp::Rsqrt => HlirTy::Scalar(scalar),
            };
            expect_out(0, out_ty, "Unary output type mismatch")?;
        }

        NodeKind::Binary { op, lhs, rhs } => {
            let lt = require_val(module, region, in_scope, lhs)?;
            let rt = require_val(module, region, in_scope, rhs)?;
            if lt != rt || lt.scalar().is_none() {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Binary operands must be matching scalars",
                });
            }
            let out_ty = if op.is_comparison() { HlirTy::BOOL } else { lt };
            expect_out(0, out_ty, "Binary output type mismatch")?;
        }

        NodeKind::Select { cond, if_true, if_false } => {
            if require_val(module, region, in_scope, cond)? != HlirTy::BOOL {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Select condition must be bool",
                });
            }
            let tt = require_val(module, region, in_scope, if_true)?;
            let ft = require_val(module, region, in_scope, if_false)?;
            if tt != ft {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Select arms must match in type",
                });
            }
            expect_out(0, tt, "Select output must match arm type")?;
        }

        NodeKind::Load { buf, idx, state } | NodeKind::SoaField { base: buf, idx, state, .. } => {
            let HlirTy::Ptr { elem, .. } = require_val(module, region, in_scope, buf)? else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Load/SoaField base must be Ptr",
                });
            };
            let idx_ty = require_val(module, region, in_scope, idx)?;
            if !idx_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Load/SoaField index must be integer",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, HlirTy::Scalar(elem), "Load/SoaField elem output mismatch")?;
            expect_out(1, HlirTy::State, "Load/SoaField state output must be State")?;
        }

        NodeKind::Store { buf, idx, val, state } => {
            let HlirTy::Ptr { elem, .. } = require_val(module, region, in_scope, buf)? else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Store base must be Ptr",
                });
            };
            let idx_ty = require_val(module, region, in_scope, idx)?;
            if !idx_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Store index must be integer",
                });
            }
            if require_val(module, region, in_scope, val)? != HlirTy::Scalar(elem) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Store value must match Ptr elem type",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, HlirTy::State, "Store output must be State")?;
        }

        NodeKind::GpuThreadId { axis } => {
            if axis > 2 {
                return Err(HlirVerifyError::InvalidAxis { node, axis });
            }
            expect_out(0, HlirTy::U32, "GpuThreadId output must be u32")?;
        }

        NodeKind::GpuBuiltin { axis, .. } => {
            if axis > 2 {
                return Err(HlirVerifyError::InvalidAxis { node, axis });
            }
            expect_out(0, HlirTy::U32, "GpuBuiltin output must be u32")?;
        }

        NodeKind::Barrier { state } => {
            if ctrl_unif != Uniformity::Uniform {
                return Err(HlirVerifyError::NonUniformBarrier { region, node });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, HlirTy::State, "Barrier output must be State")?;
        }

        NodeKind::If { cond, inputs, then_region, else_region } => {
            if require_val(module, region, in_scope, cond)? != HlirTy::BOOL {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "If condition must be bool",
                });
            }
            let cond_u = module.val_uniformity(cond).unwrap_or(Uniformity::ThreadVarying);
            let branch_u = ctrl_unif.join(cond_u);

            let in_vals = module.val_slice(inputs);
            for &iv in in_vals {
                let ty = require_val(module, region, in_scope, iv)?;
                if ty.is_state() {
                    consume_state(module, region, node, in_scope, state_consumed, iv)?;
                }
            }

            verify_region_ports(module, region, node, then_region, in_vals, outputs)?;
            verify_region_ports(module, region, node, else_region, in_vals, outputs)?;

            push_child(children, child_count, then_region, branch_u, false)?;
            push_child(children, child_count, else_region, branch_u, false)?;
        }

        NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
            let sc_ty = require_val(module, region, in_scope, scrutinee)?;
            if !sc_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Switch scrutinee must be integer",
                });
            }
            let sc_u = module.val_uniformity(scrutinee).unwrap_or(Uniformity::ThreadVarying);
            let arm_u = ctrl_unif.join(sc_u);

            let in_vals = module.val_slice(inputs);
            for &iv in in_vals {
                let ty = require_val(module, region, in_scope, iv)?;
                if ty.is_state() {
                    consume_state(module, region, node, in_scope, state_consumed, iv)?;
                }
            }
            for &arm in module.switch_arm_slice(arms) {
                verify_region_ports(module, region, node, arm.region, in_vals, outputs)?;
                push_child(children, child_count, arm.region, arm_u, false)?;
            }
            verify_region_ports(module, region, node, default_region, in_vals, outputs)?;
            push_child(children, child_count, default_region, arm_u, false)?;
        }

        NodeKind::For { start, end, step, init_vals, body_region, .. } => {
            let st_ty = require_val(module, region, in_scope, start)?;
            let en_ty = require_val(module, region, in_scope, end)?;
            let sp_ty = require_val(module, region, in_scope, step)?;
            if st_ty != en_ty || st_ty != sp_ty || !st_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "For start/end/step must be matching integers",
                });
            }
            let loop_u = ctrl_unif
                .join(module.val_uniformity(start).unwrap_or(Uniformity::ThreadVarying))
                .join(module.val_uniformity(end).unwrap_or(Uniformity::ThreadVarying))
                .join(module.val_uniformity(step).unwrap_or(Uniformity::ThreadVarying));

            let inits = module.val_slice(init_vals);
            if inits.len() != outputs.len() {
                return Err(HlirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "For init_vals and outputs must have same arity",
                });
            }
            let body_params = module.region_params(body_region);
            let body_results = module.region_results(body_region);
            if body_params.len() != inits.len() + 1 || body_results.len() != inits.len() {
                return Err(HlirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "For body params must be (iv, carried...) and results (carried...)",
                });
            }
            if module.val_ty(body_params[0]) != Some(st_ty) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "For body iv parameter must match start/end type",
                });
            }
            for (((&iv, &bp), &br), &ov) in inits
                .iter()
                .zip(body_params.get(1..).unwrap_or(&[]).iter())
                .zip(body_results.iter())
                .zip(outputs.iter())
            {
                let ty = require_val(module, region, in_scope, iv)?;
                if ty.is_state() {
                    consume_state(module, region, node, in_scope, state_consumed, iv)?;
                }
                if module.val_ty(bp) != Some(ty)
                    || module.val_ty(br) != Some(ty)
                    || module.val_ty(ov) != Some(ty)
                {
                    return Err(HlirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "For loop-carried value type mismatch",
                    });
                }
            }
            push_child(children, child_count, body_region, loop_u, false)?;
        }

        NodeKind::While { init_vals, cond_region, body_region } => {
            let inits = module.val_slice(init_vals);
            if inits.len() != outputs.len() {
                return Err(HlirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "While init_vals and outputs must have same arity",
                });
            }
            for &iv in inits {
                let ty = require_val(module, region, in_scope, iv)?;
                if ty.is_state() {
                    consume_state(module, region, node, in_scope, state_consumed, iv)?;
                }
            }
            let cond_params = module.region_params(cond_region);
            let cond_results = module.region_results(cond_region);
            if cond_params.len() != inits.len() || cond_results.len() != 1 {
                return Err(HlirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "While cond_region must take carried vals and yield 1 bool",
                });
            }
            if module.val_ty(cond_results[0]) != Some(HlirTy::BOOL) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "While cond_region result must be bool",
                });
            }
            verify_region_ports(module, region, node, body_region, inits, outputs)?;
            let cond_u = module.val_uniformity(cond_results[0]).unwrap_or(Uniformity::ThreadVarying);
            let body_u = ctrl_unif.join(cond_u);
            push_child(children, child_count, cond_region, ctrl_unif, false)?;
            push_child(children, child_count, body_region, body_u, false)?;
        }

        NodeKind::Source { buf, len, elem, state } => {
            let HlirTy::Ptr { elem: ptr_elem, .. } = require_val(module, region, in_scope, buf)? else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Source buffer must be Ptr",
                });
            };
            if ptr_elem != elem {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Source elem type must match Ptr elem",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, HlirTy::Stream { elem, len }, "Source output 0 must be Stream")?;
            expect_out(1, HlirTy::State, "Source output 1 must be State")?;
        }

        NodeKind::Map { input, body_region } => {
            let in_ty = require_val(module, region, in_scope, input)?;
            let body_params = module.region_params(body_region);
            let body_results = module.region_results(body_region);
            let len = match in_ty {
                HlirTy::Stream { elem, len } => {
                    if body_params.len() != 1
                        || module.val_ty(body_params[0]) != Some(HlirTy::Scalar(elem))
                    {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "Map body param must match Stream elem",
                        });
                    }
                    len
                }
                HlirTy::ZippedStream { lhs, rhs, len } => {
                    if body_params.len() != 2
                        || module.val_ty(body_params[0]) != Some(HlirTy::Scalar(lhs))
                        || module.val_ty(body_params[1]) != Some(HlirTy::Scalar(rhs))
                    {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "Map body params must match ZippedStream (lhs, rhs)",
                        });
                    }
                    len
                }
                _ => {
                    return Err(HlirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "Map input must be Stream or ZippedStream",
                    });
                }
            };
            let Some(&res_v) = body_results.first() else {
                return Err(HlirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "Map body must yield 1 scalar",
                });
            };
            let Some(out_elem) = module.val_ty(res_v).and_then(HlirTy::scalar) else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Map body result must be scalar",
                });
            };
            expect_out(0, HlirTy::Stream { elem: out_elem, len }, "Map output stream mismatch")?;
            push_child(children, child_count, body_region, ctrl_unif, true)?;
        }

        NodeKind::Filter { input, pred_region } => {
            let Some((elem, len)) = require_val(module, region, in_scope, input)?.stream_elem_and_len() else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Filter input must be Stream",
                });
            };
            let pred_params = module.region_params(pred_region);
            let pred_results = module.region_results(pred_region);
            if pred_params.len() != 1
                || module.val_ty(pred_params[0]) != Some(HlirTy::Scalar(elem))
                || pred_results.len() != 1
                || module.val_ty(pred_results[0]) != Some(HlirTy::BOOL)
            {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Filter pred_region must be (elem) -> bool",
                });
            }
            expect_out(0, HlirTy::Stream { elem, len }, "Filter output stream mismatch")?;
            push_child(children, child_count, pred_region, ctrl_unif, true)?;
        }

        NodeKind::Zip { lhs, rhs } => {
            let Some((le, llen)) = require_val(module, region, in_scope, lhs)?.stream_elem_and_len() else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Zip lhs must be Stream",
                });
            };
            let Some((re, rlen)) = require_val(module, region, in_scope, rhs)?.stream_elem_and_len() else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Zip rhs must be Stream",
                });
            };
            if llen != rlen {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Zip stream lengths must match",
                });
            }
            expect_out(
                0,
                HlirTy::ZippedStream { lhs: le, rhs: re, len: llen },
                "Zip output must be ZippedStream",
            )?;
        }

        NodeKind::Reduce { input, init, .. } => {
            let Some((elem, _)) = require_val(module, region, in_scope, input)?.stream_elem_and_len() else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Reduce input must be Stream",
                });
            };
            let init_ty = require_val(module, region, in_scope, init)?;
            if init_ty != HlirTy::Scalar(elem) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Reduce init must match Stream elem",
                });
            }
            expect_out(0, init_ty, "Reduce output must match init type")?;
        }

        NodeKind::Scan { input, init, out_buf, .. } => {
            let Some((elem, _)) = require_val(module, region, in_scope, input)?.stream_elem_and_len() else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan input must be Stream",
                });
            };
            let init_ty = require_val(module, region, in_scope, init)?;
            if init_ty != HlirTy::Scalar(elem) {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan init must match Stream elem",
                });
            }
            let HlirTy::Ptr { elem: out_elem, .. } = require_val(module, region, in_scope, out_buf)? else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan out_buf must be Ptr",
                });
            };
            if out_elem != elem {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan out_buf elem must match Stream elem",
                });
            }
            expect_out(0, init_ty, "Scan output must match elem scalar")?;
        }

        NodeKind::Tile { input, body_region, .. } => {
            let _ = require_val(module, region, in_scope, input)?;
            push_child(children, child_count, body_region, ctrl_unif, false)?;
        }

        NodeKind::FusedPipeline { source_buf, rhs_buf, elem, state, stages, sink, .. } => {
            let HlirTy::Ptr { elem: src_elem, .. } = require_val(module, region, in_scope, source_buf)? else {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "FusedPipeline source_buf must be Ptr",
                });
            };
            if src_elem != elem {
                return Err(HlirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "FusedPipeline source_buf elem mismatch",
                });
            }
            let rhs_elem = if let Some(rb) = rhs_buf {
                let HlirTy::Ptr { elem: re, .. } = require_val(module, region, in_scope, rb)? else {
                    return Err(HlirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "FusedPipeline rhs_buf must be Ptr",
                    });
                };
                Some(re)
            } else {
                None
            };
            consume_state(module, region, node, in_scope, state_consumed, state)?;

            let mut cur_elem = elem;
            for &stage in module.fused_stage_slice(stages) {
                match stage {
                    FusedStage::Map { region: sr } => {
                        let ps = module.region_params(sr);
                        let rs = module.region_results(sr);
                        if ps.len() != 1
                            || module.val_ty(ps[0]) != Some(HlirTy::Scalar(cur_elem))
                            || rs.len() != 1
                        {
                            return Err(HlirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::Map signature mismatch",
                            });
                        }
                        let Some(next_elem) = module.val_ty(rs[0]).and_then(HlirTy::scalar) else {
                            return Err(HlirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::Map result must be scalar",
                            });
                        };
                        cur_elem = next_elem;
                        push_child(children, child_count, sr, ctrl_unif, true)?;
                    }
                    FusedStage::ZipMap { region: sr } => {
                        let Some(re) = rhs_elem else {
                            return Err(HlirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::ZipMap requires rhs_buf",
                            });
                        };
                        let ps = module.region_params(sr);
                        let rs = module.region_results(sr);
                        if ps.len() != 2
                            || module.val_ty(ps[0]) != Some(HlirTy::Scalar(cur_elem))
                            || module.val_ty(ps[1]) != Some(HlirTy::Scalar(re))
                            || rs.len() != 1
                        {
                            return Err(HlirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::ZipMap signature mismatch",
                            });
                        }
                        let Some(next_elem) = module.val_ty(rs[0]).and_then(HlirTy::scalar) else {
                            return Err(HlirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::ZipMap result must be scalar",
                            });
                        };
                        cur_elem = next_elem;
                        push_child(children, child_count, sr, ctrl_unif, true)?;
                    }
                    FusedStage::Filter { region: sr } => {
                        let ps = module.region_params(sr);
                        let rs = module.region_results(sr);
                        if ps.len() != 1
                            || module.val_ty(ps[0]) != Some(HlirTy::Scalar(cur_elem))
                            || rs.len() != 1
                            || module.val_ty(rs[0]) != Some(HlirTy::BOOL)
                        {
                            return Err(HlirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::Filter signature mismatch",
                            });
                        }
                        push_child(children, child_count, sr, ctrl_unif, true)?;
                    }
                }
            }

            match sink {
                FusedSink::Reduce { init, .. } => {
                    if require_val(module, region, in_scope, init)? != HlirTy::Scalar(cur_elem) {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Reduce init must match final stage elem",
                        });
                    }
                    expect_out(0, HlirTy::Scalar(cur_elem), "FusedPipeline Reduce output 0 mismatch")?;
                    expect_out(1, HlirTy::State, "FusedPipeline output 1 must be State")?;
                }
                FusedSink::Scan { init, out_buf, .. } => {
                    if require_val(module, region, in_scope, init)? != HlirTy::Scalar(cur_elem) {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Scan init mismatch",
                        });
                    }
                    let HlirTy::Ptr { elem: oe, .. } = require_val(module, region, in_scope, out_buf)? else {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Scan out_buf must be Ptr",
                        });
                    };
                    if oe != cur_elem {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Scan out_buf elem mismatch",
                        });
                    }
                    expect_out(0, HlirTy::Scalar(cur_elem), "FusedPipeline Scan output 0 mismatch")?;
                    expect_out(1, HlirTy::State, "FusedPipeline output 1 must be State")?;
                }
                FusedSink::Store { out_buf } => {
                    let HlirTy::Ptr { elem: oe, .. } = require_val(module, region, in_scope, out_buf)? else {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Store out_buf must be Ptr",
                        });
                    };
                    if oe != cur_elem {
                        return Err(HlirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Store out_buf elem mismatch",
                        });
                    }
                    expect_out(0, HlirTy::U32, "FusedPipeline Store output 0 must be u32 count")?;
                    expect_out(1, HlirTy::State, "FusedPipeline output 1 must be State")?;
                }
            }
        }
    }

    Ok(())
}

fn verify_region_ports(
    module: &HlirModule<'_>,
    parent: RegionId,
    node: NodeId,
    child: RegionId,
    in_vals: &[ValId],
    outputs: &[ValId],
) -> Result<(), HlirVerifyError> {
    if child.index() >= module.region_count() {
        return Err(HlirVerifyError::InvalidRegion { region: child });
    }
    let params = module.region_params(child);
    let results = module.region_results(child);
    if params.len() != in_vals.len() {
        return Err(HlirVerifyError::ArityMismatch {
            region: parent,
            node: Some(node),
            what: "child region param arity mismatch",
        });
    }
    if results.len() != outputs.len() {
        return Err(HlirVerifyError::ArityMismatch {
            region: parent,
            node: Some(node),
            what: "child region result arity mismatch",
        });
    }
    for (&iv, &p) in in_vals.iter().zip(params.iter()) {
        if module.val_ty(p) != module.val_ty(iv) {
            return Err(HlirVerifyError::TypeMismatch {
                region: parent,
                node: Some(node),
                what: "child region param type mismatch",
            });
        }
    }
    for (&ov, &res) in outputs.iter().zip(results.iter()) {
        if module.val_ty(res) != module.val_ty(ov) {
            return Err(HlirVerifyError::TypeMismatch {
                region: parent,
                node: Some(node),
                what: "child region result type mismatch",
            });
        }
    }
    Ok(())
}

fn compute_digest(module: &HlirModule<'_>) -> [u8; 32] {
    let mut h = Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(b"blaze-hlir-rvsdg-v1");
    h.update(&usize_to_u32_sat(module.func_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.region_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.node_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.val_count()).to_le_bytes());
    for f in module.funcs.as_slice() {
        h.update(module.func_name(f).as_bytes());
        h.update(&f.root_region.0.to_le_bytes());
        h.update(&[u8::from(f.is_gpu_kernel)]);
    }
    for (&rk, &pr, &nr, &rr) in module.regions.iter() {
        h.update(&[region_kind_tag(rk)]);
        h.update(&pr.len.to_le_bytes());
        h.update(&nr.len.to_le_bytes());
        h.update(&rr.len.to_le_bytes());
    }
    for (&kind, &outs, &eff, &unif, &pol) in module.nodes.iter() {
        h.update(&[eff.0, uniformity_tag(unif)]);
        h.update(&pol.to_bits().to_le_bytes());
        h.update(&outs.len.to_le_bytes());
        hash_node_kind(&mut h, kind);
    }
    h.update(&usize_to_u32_sat(module.events.len()).to_le_bytes());
    for &op in module.events.as_slice() {
        match op {
            EventOp::Signal { event, producer_node, proc_kind } => {
                h.update(&[0u8, proc_kind_tag(proc_kind)]);
                h.update(&event.0.to_le_bytes());
                h.update(&producer_node.0.to_le_bytes());
            }
            EventOp::Wait { event, consumer_node, proc_kind } => {
                h.update(&[1u8, proc_kind_tag(proc_kind)]);
                h.update(&event.0.to_le_bytes());
                h.update(&consumer_node.0.to_le_bytes());
            }
        }
    }
    h.finalize()
}

/// Recorded linear `Signal` entry during Cypress [`crate::ir::EventArray`] verification.
#[derive(Clone, Copy)]
struct SignalEntry {
    event: EventId,
    producer_node: NodeId,
    region: RegionId,
    wait_count: u32,
}

/// Verifies Cypress compile-time erased linear [`crate::ir::EventArray`] invariants:
/// 1. Every `Signal` and `Wait` targets an in-bounds, reachable RVSDG node.
/// 2. Every `Signal` declares a unique `EventId` and has at least one matching `Wait`.
/// 3. Every `Wait` refers to a declared `Signal` in the exact same region scope.
/// 4. The combined RVSDG dataflow + `EventArray` dependency graph is strictly acyclic (Kahn's DAG).
fn verify_events<'id, A: Allocator>(
    module: &HlirModule<'id>,
    node_region: &[u32],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), HlirVerifyError> {
    let ops = module.events.as_slice();
    if ops.is_empty() {
        return Ok(());
    }
    let n_count = module.node_count();

    // Pass 1: collect all Signal declarations and check producer node scope.
    let mut signals =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SignalEntry>| v.free(alloc));
    for &op in ops {
        if let EventOp::Signal { event, producer_node, .. } = op {
            let p_idx = producer_node.index();
            let p_reg = node_region.get(p_idx).copied().unwrap_or(u32::MAX);
            if p_idx >= n_count || p_reg == u32::MAX {
                return Err(HlirVerifyError::InvalidEventNode { event, node: producer_node });
            }
            signals.push(
                alloc,
                SignalEntry {
                    event,
                    producer_node,
                    region: RegionId(p_reg),
                    wait_count: 0,
                },
            );
        }
    }

    // Sort by EventId for O(log S) Wait lookup and adjacent duplicate-Signal detection.
    signals.as_mut_slice().sort_unstable_by_key(|s| s.event.0);
    for pair in signals.as_slice().windows(2) {
        if pair[0].event == pair[1].event {
            return Err(HlirVerifyError::DuplicateEventSignal { event: pair[1].event });
        }
    }

    // Pass 2: verify every Wait references a declared Signal in the same region scope.
    let mut event_edges =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (u32, u32)>| v.free(alloc));
    for &op in ops {
        if let EventOp::Wait { event, consumer_node, .. } = op {
            let c_idx = consumer_node.index();
            let c_reg = node_region.get(c_idx).copied().unwrap_or(u32::MAX);
            if c_idx >= n_count || c_reg == u32::MAX {
                return Err(HlirVerifyError::InvalidEventNode { event, node: consumer_node });
            }
            let Ok(sig_idx) = signals.as_slice().binary_search_by_key(&event.0, |s| s.event.0)
            else {
                return Err(HlirVerifyError::UndeclaredEventWait { event, consumer_node });
            };
            let Some(sig) = signals.as_mut_slice().get_mut(sig_idx) else {
                return Err(HlirVerifyError::UndeclaredEventWait { event, consumer_node });
            };
            let consumer_region = RegionId(c_reg);
            if sig.region != consumer_region {
                return Err(HlirVerifyError::CrossRegionEvent {
                    event,
                    producer_region: sig.region,
                    consumer_region,
                });
            }
            if sig.producer_node == consumer_node {
                return Err(HlirVerifyError::EventDeadlockCycle {
                    region: consumer_region,
                    node: consumer_node,
                });
            }
            sig.wait_count = sig.wait_count.saturating_add(1);
            event_edges.push(alloc, (sig.producer_node.0, consumer_node.0));
        }
    }

    // Pass 3: Cypress linear-token check — zero unawaited Signals permitted.
    for sig in signals.as_slice() {
        if sig.wait_count == 0 {
            return Err(HlirVerifyError::UnawaitedEventSignal {
                event: sig.event,
                producer_node: sig.producer_node,
            });
        }
    }

    // Pass 4: combined RVSDG dataflow + EventArray DAG check (CSR + Kahn topological sort).
    let mut out_deg =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    out_deg.resize(alloc, n_count, 0);
    let mut in_deg =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    in_deg.resize(alloc, n_count, 0);

    let val_defs = module.val_defs();
    let node_kinds = module.node_kinds();
    let mut active_nodes = 0usize;
    let mut total_edges = 0usize;

    for (v, &v_reg) in node_region.iter().enumerate() {
        if v_reg == u32::MAX {
            continue;
        }
        let Some(&kind) = node_kinds.get(v) else { continue };
        active_nodes += 1;
        module.for_each_node_val(kind, |val| {
            if let Some(&ValDef::NodeOutput { node: u, .. }) = val_defs.get(val.index()) {
                let u_idx = u.index();
                if u_idx != v && node_region.get(u_idx).copied() == Some(v_reg) {
                    if let Some(od) = out_deg.as_mut_slice().get_mut(u_idx) {
                        *od = od.saturating_add(1);
                    }
                    if let Some(id) = in_deg.as_mut_slice().get_mut(v) {
                        *id = id.saturating_add(1);
                    }
                    total_edges += 1;
                }
            }
        });
    }
    for &(u_raw, v_raw) in event_edges.as_slice() {
        let u_idx = u32_to_usize(u_raw);
        let v_idx = u32_to_usize(v_raw);
        if let Some(od) = out_deg.as_mut_slice().get_mut(u_idx) {
            *od = od.saturating_add(1);
        }
        if let Some(id) = in_deg.as_mut_slice().get_mut(v_idx) {
            *id = id.saturating_add(1);
        }
        total_edges += 1;
    }

    let mut out_off =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    out_off.resize(alloc, n_count + 1, 0);
    let mut running = 0u32;
    for (slot, &deg) in out_off.as_mut_slice().iter_mut().zip(out_deg.as_slice().iter()) {
        *slot = running;
        running = running.saturating_add(deg);
    }
    if let Some(last) = out_off.as_mut_slice().get_mut(n_count) {
        *last = running;
    }

    let mut cursor =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    cursor.resize(alloc, n_count, 0);
    if let Some(src) = out_off.as_slice().get(..n_count) {
        cursor.as_mut_slice().copy_from_slice(src);
    }

    let mut adj =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    adj.resize(alloc, total_edges, 0);

    for (v, &v_reg) in node_region.iter().enumerate() {
        if v_reg == u32::MAX {
            continue;
        }
        let Some(&kind) = node_kinds.get(v) else { continue };
        module.for_each_node_val(kind, |val| {
            if let Some(&ValDef::NodeOutput { node: u, .. }) = val_defs.get(val.index()) {
                let u_idx = u.index();
                if u_idx != v && node_region.get(u_idx).copied() == Some(v_reg)
                    && let Some(cur_slot) = cursor.as_mut_slice().get_mut(u_idx)
                {
                    let pos = u32_to_usize(*cur_slot);
                    *cur_slot = cur_slot.saturating_add(1);
                    if let Some(a) = adj.as_mut_slice().get_mut(pos) {
                        *a = usize_to_u32_sat(v);
                    }
                }
            }
        });
    }
    for &(u_raw, v_raw) in event_edges.as_slice() {
        let u_idx = u32_to_usize(u_raw);
        if let Some(cur_slot) = cursor.as_mut_slice().get_mut(u_idx) {
            let pos = u32_to_usize(*cur_slot);
            *cur_slot = cur_slot.saturating_add(1);
            if let Some(a) = adj.as_mut_slice().get_mut(pos) {
                *a = v_raw;
            }
        }
    }

    let mut queue =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    for (v, (&v_reg, &deg)) in node_region.iter().zip(in_deg.as_slice().iter()).enumerate() {
        if v_reg != u32::MAX && deg == 0 {
            queue.push(alloc, usize_to_u32_sat(v));
        }
    }

    let mut head = 0usize;
    let mut visited = 0usize;
    while let Some(&u_raw) = queue.as_slice().get(head) {
        let u = u32_to_usize(u_raw);
        head += 1;
        visited += 1;
        let start = out_off.as_slice().get(u).copied().map_or(0, u32_to_usize);
        let end = out_off.as_slice().get(u + 1).copied().map_or(0, u32_to_usize);
        if let Some(neighbors) = adj.as_slice().get(start..end) {
            for &v_raw in neighbors {
                let v = u32_to_usize(v_raw);
                if let Some(slot) = in_deg.as_mut_slice().get_mut(v) {
                    *slot = slot.saturating_sub(1);
                    if *slot == 0 {
                        queue.push(alloc, v_raw);
                    }
                }
            }
        }
    }

    if visited < active_nodes {
        for (v, (&v_reg, &deg)) in node_region.iter().zip(in_deg.as_slice().iter()).enumerate() {
            if v_reg != u32::MAX && deg > 0 {
                return Err(HlirVerifyError::EventDeadlockCycle {
                    region: RegionId(v_reg),
                    node: NodeId(usize_to_u32_sat(v)),
                });
            }
        }
    }

    Ok(())
}

fn hash_node_kind(h: &mut Hasher, kind: NodeKind) {
    match kind {
        NodeKind::ConstI32(v) => {
            h.update(&[0]);
            h.update(&v.to_le_bytes());
        }
        NodeKind::ConstU32(v) => {
            h.update(&[1]);
            h.update(&v.to_le_bytes());
        }
        NodeKind::ConstI64(v) => {
            h.update(&[2]);
            h.update(&v.to_le_bytes());
        }
        NodeKind::ConstF32(b) => {
            h.update(&[3]);
            h.update(&b.to_le_bytes());
        }
        NodeKind::ConstBool(b) => {
            h.update(&[4, u8::from(b)]);
        }
        NodeKind::Unary { op, arg } => {
            h.update(&[5]);
            let tag = match op {
                UnaryOp::Neg => 0u8,
                UnaryOp::Not => 1,
                UnaryOp::Abs => 2,
                UnaryOp::Sqrt => 3,
                UnaryOp::Exp => 4,
                UnaryOp::Sin => 5,
                UnaryOp::Cos => 6,
                UnaryOp::Floor => 7,
                UnaryOp::Fract => 8,
                UnaryOp::Rsqrt => 9,
                UnaryOp::Cast(s) => 16 + scalar_ty_tag(s),
            };
            h.update(&[tag]);
            h.update(&arg.0.to_le_bytes());
        }
        NodeKind::Binary { op, lhs, rhs } => {
            h.update(&[6, binary_op_tag(op)]);
            h.update(&lhs.0.to_le_bytes());
            h.update(&rhs.0.to_le_bytes());
        }
        NodeKind::Select { cond, if_true, if_false } => {
            h.update(&[7]);
            h.update(&cond.0.to_le_bytes());
            h.update(&if_true.0.to_le_bytes());
            h.update(&if_false.0.to_le_bytes());
        }
        NodeKind::Load { buf, idx, state } => {
            h.update(&[8]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::Store { buf, idx, val, state } => {
            h.update(&[9]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&val.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::SoaField { base, field_index, idx, state } => {
            h.update(&[10]);
            h.update(&base.0.to_le_bytes());
            h.update(&field_index.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::GpuThreadId { axis } => {
            h.update(&[11, axis]);
        }
        NodeKind::GpuBuiltin { kind, axis } => {
            h.update(&[25, gpu_builtin_tag(kind), axis]);
        }
        NodeKind::Barrier { state } => {
            h.update(&[12]);
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::If { cond, then_region, else_region, .. } => {
            h.update(&[13]);
            h.update(&cond.0.to_le_bytes());
            h.update(&then_region.0.to_le_bytes());
            h.update(&else_region.0.to_le_bytes());
        }
        NodeKind::Switch { scrutinee, arms, default_region, .. } => {
            h.update(&[14]);
            h.update(&scrutinee.0.to_le_bytes());
            h.update(&arms.len.to_le_bytes());
            h.update(&default_region.0.to_le_bytes());
        }
        NodeKind::For { start, end, step, body_region, unroll_hint, .. } => {
            h.update(&[15, unroll_hint]);
            h.update(&start.0.to_le_bytes());
            h.update(&end.0.to_le_bytes());
            h.update(&step.0.to_le_bytes());
            h.update(&body_region.0.to_le_bytes());
        }
        NodeKind::While { cond_region, body_region, .. } => {
            h.update(&[16]);
            h.update(&cond_region.0.to_le_bytes());
            h.update(&body_region.0.to_le_bytes());
        }
        NodeKind::Source { buf, len, elem, state } => {
            h.update(&[17, scalar_ty_tag(elem)]);
            h.update(&buf.0.to_le_bytes());
            h.update(&len.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::Map { input, body_region } => {
            h.update(&[18]);
            h.update(&input.0.to_le_bytes());
            h.update(&body_region.0.to_le_bytes());
        }
        NodeKind::Filter { input, pred_region } => {
            h.update(&[19]);
            h.update(&input.0.to_le_bytes());
            h.update(&pred_region.0.to_le_bytes());
        }
        NodeKind::Zip { lhs, rhs } => {
            h.update(&[20]);
            h.update(&lhs.0.to_le_bytes());
            h.update(&rhs.0.to_le_bytes());
        }
        NodeKind::Reduce { input, op, init } => {
            h.update(&[21, monoid_op_tag(op)]);
            h.update(&input.0.to_le_bytes());
            h.update(&init.0.to_le_bytes());
        }
        NodeKind::Scan { input, op, init, out_buf, inclusive } => {
            h.update(&[22, monoid_op_tag(op), u8::from(inclusive)]);
            h.update(&input.0.to_le_bytes());
            h.update(&init.0.to_le_bytes());
            h.update(&out_buf.0.to_le_bytes());
        }
        NodeKind::Tile { input, tile_m, tile_n, tile_k, body_region } => {
            h.update(&[23]);
            h.update(&input.0.to_le_bytes());
            h.update(&tile_m.to_le_bytes());
            h.update(&tile_n.to_le_bytes());
            h.update(&tile_k.to_le_bytes());
            h.update(&body_region.0.to_le_bytes());
        }
        NodeKind::FusedPipeline { source_buf, rhs_buf, len, elem, state, stages, sink } => {
            h.update(&[24, scalar_ty_tag(elem)]);
            h.update(&source_buf.0.to_le_bytes());
            h.update(&rhs_buf.map_or(u32::MAX, |v| v.0).to_le_bytes());
            h.update(&len.to_le_bytes());
            h.update(&state.0.to_le_bytes());
            h.update(&stages.len.to_le_bytes());
            match sink {
                FusedSink::Reduce { op, init } => {
                    h.update(&[0, monoid_op_tag(op)]);
                    h.update(&init.0.to_le_bytes());
                }
                FusedSink::Scan { op, init, out_buf, inclusive } => {
                    h.update(&[1, monoid_op_tag(op), u8::from(inclusive)]);
                    h.update(&init.0.to_le_bytes());
                    h.update(&out_buf.0.to_le_bytes());
                }
                FusedSink::Store { out_buf } => {
                    h.update(&[2]);
                    h.update(&out_buf.0.to_le_bytes());
                }
            }
        }
    }
}

/// Helper verifying whether a region kind is expected to be pure.
#[inline]
pub const fn is_combinator_region_kind(kind: RegionKind) -> bool {
    matches!(kind, RegionKind::Combinator)
}

// =================================================================================================
// HLIR GPU Safety Verification & Deterministic BLAKE3 Certificate
// =================================================================================================

/// Policy governing GPU kernel safety verification over a verified RVSDG [`HlirModule`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct GpuSafetyPolicy {
    /// Maximum static iteration count classified as statically bounded (exempt from loop fuel).
    pub max_static_iters: u64,
    /// Per-thread fuel budget for dynamically bounded `For`/`While` loops.
    pub loop_fuel: u32,
    /// Maximum permitted workgroup-shared memory footprint in bytes.
    pub max_shared_bytes: u32,
    /// When `true`, enforces portable GPU `Pod` scalar types (rejecting `ScalarTy::F64`).
    pub require_pod: bool,
}

impl Default for GpuSafetyPolicy {
    #[inline]
    fn default() -> Self {
        Self {
            max_static_iters: DEFAULT_MAX_STATIC_ITERS,
            loop_fuel: DEFAULT_GPU_LOOP_FUEL,
            max_shared_bytes: DEFAULT_MAX_SHARED_BYTES,
            require_pod: true,
        }
    }
}

/// Deterministic BLAKE3-digested GPU safety certificate for one HLIR function.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct HlirGpuSafetyCert {
    pub digest: [u8; 32],
    pub uniform_barriers: u32,
    pub statically_bounded_loops: u32,
    pub fuel_instrumented_loops: u32,
    pub checked_memory_ops: u32,
    pub shared_memory_bytes: u32,
}

/// Rule-74 unforgeable proof token witnessing that function `func_idx` of a [`VerifiedHlir`]
/// module satisfies [`GpuSafetyPolicy`].
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VerifiedSafeGpuHlir {
    verified: VerifiedHlir,
    func_idx: u32,
    cert: HlirGpuSafetyCert,
}

impl VerifiedSafeGpuHlir {
    /// Returns the deterministic GPU safety certificate.
    #[inline]
    pub const fn cert(&self) -> &HlirGpuSafetyCert {
        &self.cert
    }

    /// Returns the underlying RVSDG module proof token.
    #[inline]
    pub const fn verified(&self) -> &VerifiedHlir {
        &self.verified
    }

    /// Returns the domain-separated BLAKE3-256 safety certificate digest.
    #[inline]
    pub const fn digest(&self) -> [u8; 32] {
        self.cert.digest
    }

    /// Returns the verified function index within the module.
    #[inline]
    pub fn func_idx(&self) -> usize {
        u32_to_usize(self.func_idx)
    }
}

#[derive(Clone, Copy)]
struct SafeGpuFrame {
    region: RegionId,
    next_node: usize,
    ctrl_uniformity: Uniformity,
}

/// Verifies GPU safety invariants (uniform barriers, static vs. fuel-bounded loops, checked memory
/// accesses, Pod scalar types, and workgroup-shared SRAM ceiling) iteratively over `func_idx` and
/// mints a [`VerifiedSafeGpuHlir`] proof token.
pub fn verify_safe_gpu_hlir<'id, A: Allocator>(
    module: &HlirModule<'id>,
    verified: &VerifiedHlir,
    func_idx: usize,
    policy: GpuSafetyPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedSafeGpuHlir, HlirVerifyError> {
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(HlirVerifyError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };

    let mut uniform_barriers = 0u32;
    let mut statically_bounded_loops = 0u32;
    let mut fuel_instrumented_loops = 0u32;
    let mut checked_memory_ops = 0u32;
    let mut shared_memory_bytes = 0u32;

    // Track whether a Workgroup pointer param already had an explicit `Source`/`FusedPipeline` length
    // accounted so we don't double-count its default workgroup slot estimate.
    let mut wg_ptr_accounted =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    wg_ptr_accounted.resize(alloc, module.val_count(), false);

    let mut stack =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SafeGpuFrame>| v.free(alloc));
    stack.push(
        alloc,
        SafeGpuFrame {
            region: func.root_region,
            next_node: 0,
            ctrl_uniformity: Uniformity::Uniform,
        },
    );

    // Check root region parameter Pod types up front.
    if policy.require_pod {
        for &p in module.region_params(func.root_region) {
            check_val_pod(module, func.root_region, p)?;
        }
    }

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let ctrl_u = top.ctrl_uniformity;
        let nodes = module.region_nodes(rid);

        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;

            if policy.require_pod {
                for &ov in module.node_outputs(nid) {
                    check_val_pod(module, rid, ov)?;
                }
            }

            let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
            match kind {
                NodeKind::Barrier { .. } => {
                    if ctrl_u != Uniformity::Uniform {
                        return Err(HlirVerifyError::NonUniformBarrier { region: rid, node: nid });
                    }
                    uniform_barriers = uniform_barriers.saturating_add(1);
                }

                NodeKind::Load { .. } | NodeKind::Store { .. } | NodeKind::SoaField { .. } => {
                    checked_memory_ops = checked_memory_ops.saturating_add(1);
                }

                NodeKind::If { cond, then_region, else_region, .. } => {
                    let cond_u = module.val_uniformity(cond).unwrap_or(Uniformity::ThreadVarying);
                    let branch_u = ctrl_u.join(cond_u);
                    push_safe_frame(&mut stack, else_region, branch_u, module, policy, alloc)?;
                    push_safe_frame(&mut stack, then_region, branch_u, module, policy, alloc)?;
                }

                NodeKind::Switch { scrutinee, arms, default_region, .. } => {
                    let sc_u =
                        module.val_uniformity(scrutinee).unwrap_or(Uniformity::ThreadVarying);
                    let arm_u = ctrl_u.join(sc_u);
                    push_safe_frame(&mut stack, default_region, arm_u, module, policy, alloc)?;
                    for &arm in module.switch_arm_slice(arms).iter().rev() {
                        push_safe_frame(&mut stack, arm.region, arm_u, module, policy, alloc)?;
                    }
                }

                NodeKind::For { start, end, step, body_region, .. } => {
                    if let Some(iters) = static_for_trip_count(module, start, end, step)
                        && iters <= policy.max_static_iters
                    {
                        statically_bounded_loops = statically_bounded_loops.saturating_add(1);
                    } else {
                        fuel_instrumented_loops = fuel_instrumented_loops.saturating_add(1);
                    }
                    let loop_u = ctrl_u
                        .join(module.val_uniformity(start).unwrap_or(Uniformity::ThreadVarying))
                        .join(module.val_uniformity(end).unwrap_or(Uniformity::ThreadVarying))
                        .join(module.val_uniformity(step).unwrap_or(Uniformity::ThreadVarying));
                    push_safe_frame(&mut stack, body_region, loop_u, module, policy, alloc)?;
                }

                NodeKind::While { cond_region, body_region, .. } => {
                    fuel_instrumented_loops = fuel_instrumented_loops.saturating_add(1);
                    let cond_u = module
                        .region_results(cond_region)
                        .first()
                        .and_then(|&v| module.val_uniformity(v))
                        .unwrap_or(Uniformity::ThreadVarying);
                    let body_u = ctrl_u.join(cond_u);
                    push_safe_frame(&mut stack, body_region, body_u, module, policy, alloc)?;
                    push_safe_frame(&mut stack, cond_region, ctrl_u, module, policy, alloc)?;
                }

                NodeKind::Tile { input, tile_m, tile_n, body_region, .. } => {
                    let elem_bytes = match module.val_ty(input) {
                        Some(
                            HlirTy::Ptr { elem, .. }
                            | HlirTy::Stream { elem, .. }
                            | HlirTy::Tile { elem, .. }
                            | HlirTy::Scalar(elem),
                        ) => elem.byte_width(),
                        _ => 4,
                    };
                    let tile_bytes = u32::from(tile_m)
                        .saturating_mul(u32::from(tile_n))
                        .saturating_mul(elem_bytes);
                    shared_memory_bytes = shared_memory_bytes.saturating_add(tile_bytes);
                    push_safe_frame(&mut stack, body_region, ctrl_u, module, policy, alloc)?;
                }

                NodeKind::Source { buf, len, elem, .. } => {
                    if matches!(module.val_ty(buf), Some(HlirTy::Ptr { space: AddrSpace::Workgroup, .. })) {
                        let bytes = len.saturating_mul(elem.byte_width());
                        shared_memory_bytes = shared_memory_bytes.saturating_add(bytes);
                        if let Some(slot) = wg_ptr_accounted.as_mut_slice().get_mut(buf.index()) {
                            *slot = true;
                        }
                    }
                }

                NodeKind::FusedPipeline { source_buf, rhs_buf, len, elem, stages, sink, .. } => {
                    if u64::from(len) <= policy.max_static_iters {
                        statically_bounded_loops = statically_bounded_loops.saturating_add(1);
                    } else {
                        fuel_instrumented_loops = fuel_instrumented_loops.saturating_add(1);
                    }
                    // Each fused pipeline performs a checked load on `source_buf` (plus `rhs_buf`
                    // if zipped, plus a checked store for `Scan`/`Store` sinks).
                    checked_memory_ops = checked_memory_ops.saturating_add(1);
                    if matches!(
                        module.val_ty(source_buf),
                        Some(HlirTy::Ptr { space: AddrSpace::Workgroup, .. })
                    ) {
                        shared_memory_bytes =
                            shared_memory_bytes.saturating_add(len.saturating_mul(elem.byte_width()));
                        if let Some(slot) =
                            wg_ptr_accounted.as_mut_slice().get_mut(source_buf.index())
                        {
                            *slot = true;
                        }
                    }
                    if let Some(rb) = rhs_buf {
                        checked_memory_ops = checked_memory_ops.saturating_add(1);
                        if let Some(HlirTy::Ptr { elem: re, space: AddrSpace::Workgroup }) =
                            module.val_ty(rb)
                        {
                            shared_memory_bytes = shared_memory_bytes
                                .saturating_add(len.saturating_mul(re.byte_width()));
                            if let Some(slot) = wg_ptr_accounted.as_mut_slice().get_mut(rb.index()) {
                                *slot = true;
                            }
                        }
                    }
                    if matches!(sink, FusedSink::Scan { .. } | FusedSink::Store { .. }) {
                        checked_memory_ops = checked_memory_ops.saturating_add(1);
                    }
                    for &stage in module.fused_stage_slice(stages).iter().rev() {
                        let sr = match stage {
                            FusedStage::Map { region }
                            | FusedStage::ZipMap { region }
                            | FusedStage::Filter { region } => region,
                        };
                        push_safe_frame(&mut stack, sr, ctrl_u, module, policy, alloc)?;
                    }
                }

                NodeKind::Map { body_region, .. } => {
                    push_safe_frame(&mut stack, body_region, ctrl_u, module, policy, alloc)?;
                }
                NodeKind::Filter { pred_region, .. } => {
                    push_safe_frame(&mut stack, pred_region, ctrl_u, module, policy, alloc)?;
                }

                _ => {}
            }
        } else {
            stack.pop();
        }
    }

    // Account for any root `AddrSpace::Workgroup` buffer params not already sized by `Source`/`FusedPipeline`.
    for &p in module.region_params(func.root_region) {
        if let Some(HlirTy::Ptr { elem, space: AddrSpace::Workgroup }) = module.val_ty(p)
            && !wg_ptr_accounted.as_slice().get(p.index()).copied().unwrap_or(false)
        {
            shared_memory_bytes =
                shared_memory_bytes.saturating_add(256u32.saturating_mul(elem.byte_width()));
        }
    }

    if shared_memory_bytes > policy.max_shared_bytes {
        return Err(HlirVerifyError::SharedMemoryLimitExceeded {
            bytes: shared_memory_bytes,
            limit: policy.max_shared_bytes,
        });
    }
    if fuel_instrumented_loops > 0 && policy.loop_fuel == 0 {
        return Err(HlirVerifyError::ZeroLoopFuel);
    }

    let func_idx_u32 = usize_to_u32_sat(func_idx);
    let mut h = Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(b"blaze.hlir.safe_gpu.cert.v1");
    h.update(&verified.digest());
    h.update(&func_idx_u32.to_le_bytes());
    h.update(&policy.max_static_iters.to_le_bytes());
    h.update(&policy.loop_fuel.to_le_bytes());
    h.update(&policy.max_shared_bytes.to_le_bytes());
    h.update(&[u8::from(policy.require_pod)]);
    h.update(&uniform_barriers.to_le_bytes());
    h.update(&statically_bounded_loops.to_le_bytes());
    h.update(&fuel_instrumented_loops.to_le_bytes());
    h.update(&checked_memory_ops.to_le_bytes());
    h.update(&shared_memory_bytes.to_le_bytes());
    let digest = h.finalize();

    Ok(VerifiedSafeGpuHlir {
        verified: *verified,
        func_idx: func_idx_u32,
        cert: HlirGpuSafetyCert {
            digest,
            uniform_barriers,
            statically_bounded_loops,
            fuel_instrumented_loops,
            checked_memory_ops,
            shared_memory_bytes,
        },
    })
}

fn push_safe_frame<'id, A: Allocator>(
    stack: &mut UnmanagedVec<'id, SafeGpuFrame>,
    region: RegionId,
    ctrl_uniformity: Uniformity,
    module: &HlirModule<'id>,
    policy: GpuSafetyPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), HlirVerifyError> {
    if stack.len() >= MAX_REGION_DEPTH {
        return Err(HlirVerifyError::NestingTooDeep { limit: MAX_REGION_DEPTH });
    }
    if policy.require_pod {
        for &p in module.region_params(region) {
            check_val_pod(module, region, p)?;
        }
    }
    stack.push(alloc, SafeGpuFrame { region, next_node: 0, ctrl_uniformity });
    Ok(())
}

fn check_val_pod(module: &HlirModule<'_>, region: RegionId, val: ValId) -> Result<(), HlirVerifyError> {
    let Some(ty) = module.val_ty(val) else {
        return Ok(());
    };
    match ty {
        HlirTy::Scalar(ScalarTy::F64)
        | HlirTy::Ptr { elem: ScalarTy::F64, .. }
        | HlirTy::Stream { elem: ScalarTy::F64, .. }
        | HlirTy::Tile { elem: ScalarTy::F64, .. } => {
            Err(HlirVerifyError::NonPodGpuType { region, val, ty: ScalarTy::F64 })
        }
        HlirTy::ZippedStream { lhs, rhs, .. } => {
            if lhs == ScalarTy::F64 || rhs == ScalarTy::F64 {
                Err(HlirVerifyError::NonPodGpuType { region, val, ty: ScalarTy::F64 })
            } else {
                Ok(())
            }
        }
        _ => Ok(()),
    }
}

fn const_int_val(module: &HlirModule<'_>, v: ValId) -> Option<i128> {
    let ValDef::NodeOutput { node, output: 0 } = *module.val_defs().get(v.index())? else {
        return None;
    };
    match module.node_kind(node)? {
        NodeKind::ConstU32(x) => Some(i128::from(x)),
        NodeKind::ConstI32(x) => Some(i128::from(x)),
        NodeKind::ConstI64(x) => Some(i128::from(x)),
        _ => None,
    }
}

fn static_for_trip_count(
    module: &HlirModule<'_>,
    start: ValId,
    end: ValId,
    step: ValId,
) -> Option<u64> {
    let s = const_int_val(module, start)?;
    let e = const_int_val(module, end)?;
    let st = const_int_val(module, step)?;
    if st <= 0 {
        return None;
    }
    if e <= s {
        return Some(0);
    }
    let span = e - s;
    let iters = (span + st - 1) / st;
    let Ok(count) = u64::try_from(iters) else {
        return None;
    };
    Some(count)
}

/// Suppress unused import warnings for helper predicates referenced across crate modules.
const _: fn(BinaryOp) -> bool = BinaryOp::is_comparison;
const _: fn(EffectMask) -> bool = EffectMask::is_pure;
