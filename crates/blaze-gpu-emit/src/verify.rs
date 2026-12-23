//! Single-pass iterative RVSDG verifier for [`AirGpuModule`] (Rule 74: verify once).
//!
//! Checks:
//! 1. **Region-tree integrity:** every function root and child region is in bounds, visited at
//!    most once (strict tree, zero cycles or aliased regions), and within [`MAX_REGION_DEPTH`].
//! 2. **Lexical RVSDG scoping:** every operand [`ValId`] is in bounds and defined in an enclosing
//!    ancestor region or earlier in the current region.
//! 3. **Type & arity soundness:** every scalar, memory, control-flow (`If`/`Switch`/`For`/`While`),
//!    and combinator (`Source`/`Map`/`Filter`/`Zip`/`Reduce`/`Scan`/`Tile`/`FusedPipeline`) node
//!    matches its exact input/output types and region port signatures.
//! 4. **Linear state-edge discipline:** each [`AirGpuTy::State`] token is consumed at most once per
//!    region, forbidding implicit side-effect reordering.
//! 5. **GPU uniformity & barrier convergence:** [`NodeKind::Barrier`] is refused loudly if any
//!    enclosing conditional or `While` loop has a non-[`Uniformity::Uniform`] control predicate.
//! 6. **Cypress linear `EventArray` async verification:** every `Signal` must be awaited by at
//!    least one `Wait`, every `Wait` must reference a declared `Signal` in the same region scope,
//!    and the combined dataflow + `EventArray` dependency graph must be acyclic (deadlock-free).
//! 7. **Deterministic BLAKE3 proof token:** mints [`VerifiedGpuAir`] (private fields; cannot be
//!    forged outside this module).

use blaze_blake3::{Engine, Hasher, Mode};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::numeric::{u32_to_usize, usize_to_u32_sat};
use crate::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, CuteTileAnnotation, EventId,
    EventOp, FusedSink, FusedStage, GpuBuiltinKind, NodeId, NodeKind, ProcKind, RangeU32,
    RegionId, RegionKind, ScalarTy, Shape, UnaryOp, Uniformity, ValDef, ValId,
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
        Uniformity::Divergent => 1,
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
        ScalarTy::I8 => 7,
        ScalarTy::I16 => 8,
        ScalarTy::U8 => 9,
        ScalarTy::U16 => 10,
        ScalarTy::Fp8 => 11,
        ScalarTy::F16 => 12,
        ScalarTy::Bf16 => 13,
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

/// Maximum permitted RVSDG region nesting depth (Rule 18: bounded work).
pub const MAX_REGION_DEPTH: usize = 64;

/// Default hardware workgroup-shared SRAM budget in bytes (32 KiB for Apple Silicon / WGSL).
pub const DEFAULT_MAX_SHARED_BYTES: u32 = 32_768;

/// Default maximum static loop iteration count exempt from dynamic fuel instrumentation.
pub const DEFAULT_MAX_STATIC_ITERS: u64 = 1_048_576;

/// Default per-thread GPU loop fuel budget for dynamically bounded loops.
pub const DEFAULT_GPU_LOOP_FUEL: u32 = 65_536;

/// Typed error returned when [`verify_module`] rejects an [`AirGpuModule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuAirVerifyError {
    /// Verification stopped before a verdict because scratch storage was unavailable.
    ScratchAllocation(blaze_own::AllocFailure),
    /// Proof belongs to a different module or to an earlier module contents.
    ProofMismatch,
    /// A table range or expanded AIR type is malformed.
    InvalidTypeOrTable { what: &'static str },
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
    /// A linear [`AirGpuTy::State`] token was consumed more than once.
    DuplicateStateUse { region: RegionId, state: ValId },
    /// A [`NodeKind::Barrier`] appears inside a non-uniform (`Divergent`) control-flow region.
    NonUniformBarrier { region: RegionId, node: NodeId },
    /// A combinator (`Map`/`Filter`) body region performs side effects.
    ImpureCombinatorRegion { node: NodeId, region: RegionId },
    /// Invalid GPU thread axis (must be `0..=2`).
    InvalidAxis { node: NodeId, axis: u8 },
    /// A Cypress [`crate::gpu::EventArray`] op references an out-of-bounds or unreachable node.
    InvalidEventNode { event: EventId, node: NodeId },
    /// Two `EventOp::Signal` operations declared the same linear [`EventId`].
    DuplicateEventSignal { event: EventId },
    /// A linear `EventOp::Signal` token was never awaited by any `EventOp::Wait`.
    UnawaitedEventSignal { event: EventId, producer_node: NodeId },
    /// An `EventOp::Wait` references an undeclared [`EventId`] with no matching `Signal`.
    UndeclaredEventWait { event: EventId, consumer_node: NodeId },
    /// An `EventOp::Signal` and its matching `EventOp::Wait` reside in different RVSDG regions.
    CrossRegionEvent { event: EventId, producer_region: RegionId, consumer_region: RegionId },
    /// The combined RVSDG dataflow + [`crate::gpu::EventArray`] graph contains a deadlock cycle.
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

impl GpuAirVerifyError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::ScratchAllocation(_) => "GPU AIR verifier could not allocate graph scratch space",
            Self::ProofMismatch => "GPU AIR proof does not match module contents",
            Self::InvalidTypeOrTable { what } => what,
            Self::EmptyModule => "GPU AIR module has no functions",
            Self::InvalidRegion { .. } => "GPU AIR invalid region",
            Self::InvalidNode { .. } => "GPU AIR invalid node",
            Self::OutOfScopeValue { .. } => "GPU AIR value is out of lexical scope",
            Self::SharedRegion { .. } => "GPU AIR region is referenced by more than one parent",
            Self::NestingTooDeep { .. } => "GPU AIR region nesting exceeded limit",
            Self::TypeMismatch { what, .. } | Self::ArityMismatch { what, .. } => what,
            Self::DuplicateStateUse { .. } => "GPU AIR linear state token consumed twice",
            Self::NonUniformBarrier { .. } => {
                "GPU AIR barrier executes inside non-uniform divergent control flow"
            }
            Self::ImpureCombinatorRegion { .. } => {
                "GPU AIR combinator requires pure body region, but region has effects"
            }
            Self::InvalidAxis { .. } => "GPU AIR GpuThreadId/GpuBuiltin has invalid axis",
            Self::InvalidFuncIndex { .. } => "GPU AIR GPU safety: invalid function index",
            Self::NonPodGpuType { .. } => {
                "GPU AIR GPU safety: value has non-Pod/unsupported GPU scalar type"
            }
            Self::SharedMemoryLimitExceeded { .. } => {
                "GPU AIR GPU safety: shared memory exceeds policy limit"
            }
            Self::ZeroLoopFuel => {
                "GPU AIR GPU safety: dynamic loop requires non-zero loop_fuel budget"
            }
            Self::InvalidEventNode { .. } => "GPU AIR event references invalid or unreachable node",
            Self::DuplicateEventSignal { .. } => "GPU AIR linear event signaled more than once",
            Self::UnawaitedEventSignal { .. } => {
                "GPU AIR linear event signaled with no matching Wait"
            }
            Self::UndeclaredEventWait { .. } => "GPU AIR event Wait references undeclared event",
            Self::CrossRegionEvent { .. } => "GPU AIR event crosses regions",
            Self::EventDeadlockCycle { .. } => {
                "GPU AIR combined dataflow + EventArray graph has an async deadlock cycle"
            }
        }
    }
}

impl core::fmt::Display for GpuAirVerifyError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())?;
        if let Self::ScratchAllocation(error) = self {
            write!(f, ": {error}")?;
        }
        Ok(())
    }
}

/// Unforgeable Rule-74 proof token witnessing that an [`AirGpuModule`] passed full RVSDG
/// structural, lexical-scoping, type, state-linearity, and GPU uniformity verification.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedGpuAir {
    func_count: u32,
    region_count: u32,
    node_count: u32,
    val_count: u32,
    digest: [u8; 32],
}

impl VerifiedGpuAir {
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

    /// Checks the complete module identity, including side tables and scheduling metadata.
    pub fn matches_module(&self, module: &AirGpuModule) -> bool {
        table_lengths_fit(module)
            && self.func_count == usize_to_u32_sat(module.func_count())
            && self.region_count == usize_to_u32_sat(module.region_count())
            && self.node_count == usize_to_u32_sat(module.node_count())
            && self.val_count == usize_to_u32_sat(module.val_count())
            && self.digest == compute_digest(module)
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
    /// Outputs become visible only after all of their producer's child regions finish.
    pending_outputs: Option<NodeId>,
}

/// Verifies `module` once and mints a [`VerifiedGpuAir`] proof token.
pub fn verify_module(
    module: &AirGpuModule,
) -> Result<VerifiedGpuAir, GpuAirVerifyError> using alloc: Alloc<'_> {
    if module.func_count() == 0 {
        return Err(GpuAirVerifyError::EmptyModule);
    }
    verify_tables(module)?;

    let r_count = module.region_count();
    let v_count = module.val_count();
    let n_count = module.node_count();

    let mut region_seen = LinearGuard::new(CompactVec::<bool>::new(), |v| v.drop_with(alloc));
    region_seen.try_resize(r_count, false).map_err(GpuAirVerifyError::ScratchAllocation)?;

    let mut in_scope = LinearGuard::new(CompactVec::<u8>::new(), |v| v.drop_with(alloc));
    in_scope.try_resize(v_count, 0).map_err(GpuAirVerifyError::ScratchAllocation)?;

    let mut state_consumed = LinearGuard::new(CompactVec::<bool>::new(), |v| v.drop_with(alloc));
    state_consumed.try_resize(v_count, false).map_err(GpuAirVerifyError::ScratchAllocation)?;

    let mut node_region = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    node_region.try_resize(n_count, u32::MAX).map_err(GpuAirVerifyError::ScratchAllocation)?;

    let mut scope_stack = LinearGuard::new(CompactVec::<ValId>::new(), |v| v.drop_with(alloc));
    let mut stack = LinearGuard::new(CompactVec::<VerifyFrame>::new(), |v| v.drop_with(alloc));

    for func in module.funcs.as_slice() {
        push_region_frame(
            module,
            func.root_region,
            Uniformity::Uniform,
            false,
            region_seen.as_mut_slice(),
            &mut stack,
        )?;

        while let Some(frame) = stack.as_mut_slice().last_mut() {
            let rid = frame.region;
            if !frame.entered {
                frame.entered = true;
                frame.scope_mark = scope_stack.len();
                for (position, &p) in module.region_params(rid).iter().enumerate() {
                    if !matches!(module.val_defs().get(p.index()),
                        Some(ValDef::RegionParam { region, index })
                            if *region == rid && usize::from(*index) == position)
                    {
                        return Err(GpuAirVerifyError::OutOfScopeValue { region: rid, val: p });
                    }
                    let Some(slot) = in_scope.as_mut_slice().get_mut(p.index()) else {
                        return Err(GpuAirVerifyError::OutOfScopeValue { region: rid, val: p });
                    };
                    *slot = slot.saturating_add(1);
                    scope_stack.try_push(p).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
                }
            }

            let nodes = module.region_nodes(rid);
            let ctrl_unif = frame.ctrl_uniformity;
            let require_pure = frame.require_pure;

            if let Some(nid) = frame.pending_outputs.take() {
                for &out_v in module.node_outputs(nid) {
                    let Some(slot) = in_scope.as_mut_slice().get_mut(out_v.index()) else {
                        return Err(GpuAirVerifyError::OutOfScopeValue { region: rid, val: out_v });
                    };
                    *slot = slot.saturating_add(1);
                    scope_stack.try_push(out_v).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
                }
            }

            if let Some(&nid) = nodes.get(frame.next_node) {
                frame.next_node = frame.next_node.strict_add(1);

                let Some(nr_slot) = node_region.as_mut_slice().get_mut(nid.index()) else {
                    return Err(GpuAirVerifyError::InvalidNode { node: nid });
                };
                if *nr_slot != u32::MAX {
                    return Err(GpuAirVerifyError::InvalidNode { node: nid });
                }
                *nr_slot = rid.0;

                let (Some(&kind), Some(&effects)) =
                    (module.node_kinds().get(nid.index()), module.node_effects().get(nid.index()))
                else {
                    return Err(GpuAirVerifyError::InvalidNode { node: nid });
                };
                let outputs = module.node_outputs(nid);
                for (index, &out) in outputs.iter().enumerate() {
                    if !matches!(module.val_defs().get(out.index()),
                        Some(ValDef::NodeOutput { node, output })
                            if *node == nid && usize::from(*output) == index)
                    {
                        return Err(GpuAirVerifyError::OutOfScopeValue { region: rid, val: out });
                    }
                }

                if require_pure && !effects.is_pure() {
                    return Err(GpuAirVerifyError::ImpureCombinatorRegion {
                        node: nid,
                        region: rid,
                    });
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

                frame.pending_outputs = Some(nid);

                // Push child regions in reverse order so they verify in source order.
                if let Some(children) = child_regions.get(..child_count) {
                    for &(child_r, child_u, child_pure) in children.iter().rev() {
                        push_region_frame(
                            module,
                            child_r,
                            child_u,
                            require_pure || child_pure,
                            region_seen.as_mut_slice(),
                            &mut stack,
                        )?;
                    }
                }
            } else {
                // Finished all nodes in `rid`: verify every region result is in scope.
                for &rv in module.region_results(rid) {
                    if in_scope.as_slice().get(rv.index()).copied().unwrap_or(0) == 0 {
                        return Err(GpuAirVerifyError::OutOfScopeValue { region: rid, val: rv });
                    }
                }
                let mark = frame.scope_mark;
                stack.pop();
                while scope_stack.len() > mark {
                    if let Some(v) = scope_stack.pop() {
                        if let Some(slot) = in_scope.as_mut_slice().get_mut(v.index()) {
                            *slot = slot.saturating_sub(1);
                        }
                    }
                }
            }
        }
    }

    verify_events(module, node_region.as_slice())?;

    let digest = compute_digest(module);
    Ok(VerifiedGpuAir {
        func_count: usize_to_u32_sat(module.func_count()),
        region_count: usize_to_u32_sat(r_count),
        node_count: usize_to_u32_sat(n_count),
        val_count: usize_to_u32_sat(v_count),
        digest,
    })
}

fn checked_range(
    range: RangeU32,
    len: usize,
) -> Result<core::ops::Range<usize>, GpuAirVerifyError> {
    let start = u32_to_usize(range.start);
    let Some(end) = start.checked_add(u32_to_usize(range.len)) else {
        return Err(GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR table range overflows",
        });
    };
    if end > len {
        return Err(GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR table range out of bounds",
        });
    }
    Ok(start..end)
}

fn type_elem(ty: AirGpuTy) -> Option<ScalarTy> {
    match ty {
        AirGpuTy::Scalar(elem)
        | AirGpuTy::VecN { elem, .. }
        | AirGpuTy::Tensor { elem, .. }
        | AirGpuTy::Ptr { elem, .. }
        | AirGpuTy::Stream { elem, .. }
        | AirGpuTy::Tile { elem, .. } => Some(elem),
        AirGpuTy::Unit
        | AirGpuTy::State
        | AirGpuTy::Tuple { .. }
        | AirGpuTy::ZippedStream { .. } => None,
    }
}

/// Validates the storage contract with checked arithmetic; saturating cosize cannot prove bounds.
fn verify_tile_annotation(
    tile: Option<CuteTileAnnotation>,
    elem: ScalarTy,
) -> Result<(), GpuAirVerifyError> {
    let Some(tile) = tile else { return Ok(()) };
    let bad = || GpuAirVerifyError::InvalidTypeOrTable {
        what: "GPU AIR invalid CuTe tile storage annotation",
    };
    let rank = usize::from(tile.layout.rank);
    if rank > 4 {
        return Err(bad());
    }
    let mut max_offset = 0u32;
    let mut empty = false;
    for (i, (&extent, &stride)) in tile.layout.shape.iter().zip(&tile.layout.stride).enumerate() {
        if i >= rank {
            if extent != 1 || stride != 0 {
                return Err(bad());
            }
        } else if extent == 0 {
            empty = true;
        } else {
            max_offset = max_offset
                .checked_add((extent - 1).checked_mul(stride).ok_or_else(bad)?)
                .ok_or_else(bad)?;
        }
    }
    if let Some(s) = tile.swizzle {
        let bits = u32::from(s.bits);
        let base = u32::from(s.base);
        let shift = u32::from(s.shift);
        if bits >= 32 || base >= 32 || shift >= 32 || base.strict_add(shift).strict_add(bits) > 32 {
            return Err(bad());
        }
        if bits != 0 && shift != 0 {
            // Maximize the swizzled offset over the interval [0, max_offset]. The source
            // bits are higher than their destinations, so a descending greedy walk is exact
            // for that interval and conservatively covers strided layouts with holes.
            let mask = (!u32::MAX.strict_shl(bits)).strict_shl(base);
            let mut input = 0u32;
            let mut output = 0u32;
            let mut tight = true;
            for bit in (0..32u32).rev() {
                let source =
                    if mask & (1u32.strict_shl(bit)) != 0 { input.strict_shr(bit.strict_add(shift)) & 1 } else { 0 };
                let limit_bit = (max_offset.strict_shr(bit)) & 1;
                let preferred = 1 ^ source;
                let chosen = if tight && preferred > limit_bit { limit_bit } else { preferred };
                input |= chosen.strict_shl(bit);
                output |= (chosen ^ source).strict_shl(bit);
                tight &= chosen == limit_bit;
            }
            max_offset = output;
        }
    }
    let bytes = if empty {
        0
    } else {
        max_offset.checked_add(1).and_then(|n| n.checked_mul(elem.byte_width())).ok_or_else(bad)?
    };
    if tile.shared_bytes < bytes || !tile.shared_bytes.is_multiple_of(elem.byte_width()) {
        return Err(bad());
    }
    Ok(())
}

fn verify_type(module: &AirGpuModule, ty: AirGpuTy) -> Result<(), GpuAirVerifyError> {
    let bad = || GpuAirVerifyError::InvalidTypeOrTable { what: "GPU AIR malformed value type" };
    match ty {
        AirGpuTy::VecN { lanes, .. } if !matches!(lanes, 2 | 3 | 4 | 8 | 16) => return Err(bad()),
        AirGpuTy::Tensor { elem, shape, tile } => {
            let rank = usize::from(shape.rank);
            if shape.dims.get(rank..).ok_or_else(bad)?.iter().any(|&d| d != 1) {
                return Err(bad());
            }
            let mut count = 1u64;
            for &dim in shape.dims.iter().take(rank) {
                count = count.checked_mul(u64::from(dim)).ok_or_else(bad)?;
            }
            let _bytes = count.checked_mul(u64::from(elem.byte_width())).ok_or_else(bad)?;
            verify_tile_annotation(tile, elem)?;
        }
        AirGpuTy::Tuple { fields } => {
            checked_range(fields, module.type_pool.len())?;
        }
        AirGpuTy::Tile { rows: 0, .. } | AirGpuTy::Tile { cols: 0, .. } => return Err(bad()),
        AirGpuTy::Unit
        | AirGpuTy::Scalar(_)
        | AirGpuTy::VecN { .. }
        | AirGpuTy::State
        | AirGpuTy::Ptr { .. }
        | AirGpuTy::Stream { .. }
        | AirGpuTy::ZippedStream { .. }
        | AirGpuTy::Tile { .. } => {}
    }
    Ok(())
}

// All table counts in the proof digest, range endpoints and IDs are encoded as u32.
fn table_lengths_fit(module: &AirGpuModule) -> bool {
    [
        module.func_count(),
        module.region_count(),
        module.node_count(),
        module.val_count(),
        module.names.len(),
        module.shared_tiles.len(),
        module.val_pool.len(),
        module.type_pool.len(),
        module.node_pool.len(),
        module.switch_arms.len(),
        module.fused_stages.len(),
        module.events.len(),
    ]
    .iter()
    .all(|&len| u32::try_from(len).is_ok())
}

fn verify_tables(module: &AirGpuModule) -> Result<(), GpuAirVerifyError> using alloc: Alloc<'_> {
    if !table_lengths_fit(module) {
        return Err(GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR table exceeds the 32-bit ID space",
        });
    }
    for func in module.funcs.as_slice() {
        if func.is_gpu_kernel {
            let [x, y, z] = func.workgroup_size;
            if !x.checked_mul(y).and_then(|xy| xy.checked_mul(z)).is_some_and(|n| n != 0) {
                return Err(GpuAirVerifyError::InvalidTypeOrTable {
                    what: "GPU AIR workgroup size must be nonzero and fit in u32",
                });
            }
        }
        let range = checked_range(func.name, module.names.len())?;
        if module.names.as_str().get(range).is_none() {
            return Err(GpuAirVerifyError::InvalidTypeOrTable {
                what: "GPU AIR invalid function name range",
            });
        }
        if module.region_kinds().get(func.root_region.index()) != Some(&RegionKind::FuncRoot) {
            return Err(GpuAirVerifyError::InvalidRegion { region: func.root_region });
        }
    }
    // ValDef stores zero-based port numbers in u16, including those of detached nodes.
    let max_ports = 1u32 << u16::BITS;
    for (&_, &params, &nodes, &results) in module.regions.iter() {
        if params.len > max_ports {
            return Err(GpuAirVerifyError::InvalidTypeOrTable {
                what: "GPU AIR parameter index exceeds u16",
            });
        }
        checked_range(params, module.val_pool.len())?;
        checked_range(nodes, module.node_pool.len())?;
        checked_range(results, module.val_pool.len())?;
    }
    let mut previous_tile = None;
    for &(param, tile) in module.shared_tiles.as_slice() {
        let invalid = || GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR shared tile must name a unique shared-memory root parameter and have a nonempty element-aligned allocation",
        };
        let Some(AirGpuTy::Ptr { elem, space: AddrSpace::Shared }) = module.val_ty(param) else {
            return Err(invalid());
        };
        let Some(&ValDef::RegionParam { region, .. }) = module.val_defs().get(param.index()) else {
            return Err(invalid());
        };
        if !module.funcs.as_slice().iter().any(|f| f.root_region == region)
            || previous_tile.is_some_and(|id| id >= param.0)
            || tile.shared_bytes == 0
        {
            return Err(invalid());
        }
        verify_tile_annotation(Some(tile), elem)?;
        previous_tile = Some(param.0);
    }
    for (&kind, &outputs, ..) in module.nodes.iter() {
        if outputs.len > max_ports {
            return Err(GpuAirVerifyError::InvalidTypeOrTable {
                what: "GPU AIR output index exceeds u16",
            });
        }
        checked_range(outputs, module.val_pool.len())?;
        match kind {
            NodeKind::If { inputs, .. } => {
                checked_range(inputs, module.val_pool.len())?;
            }
            NodeKind::Switch { inputs, arms, .. } => {
                checked_range(inputs, module.val_pool.len())?;
                checked_range(arms, module.switch_arms.len())?;
            }
            NodeKind::For { init_vals, .. } | NodeKind::While { init_vals, .. } => {
                checked_range(init_vals, module.val_pool.len())?;
            }
            NodeKind::FusedPipeline { stages, .. } => {
                checked_range(stages, module.fused_stages.len())?;
            }
            NodeKind::ConstI32(_)
            | NodeKind::ConstU32(_)
            | NodeKind::ConstI64(_)
            | NodeKind::ConstF32(_)
            | NodeKind::ConstBool(_)
            | NodeKind::Unary { .. }
            | NodeKind::Binary { .. }
            | NodeKind::Select { .. }
            | NodeKind::Load { .. }
            | NodeKind::Store { .. }
            | NodeKind::AtomicAddU32 { .. }
            | NodeKind::AtomicMinU32 { .. }
            | NodeKind::AtomicAddU64 { .. }
            | NodeKind::AtomicMinU64 { .. }
            | NodeKind::AtomicCasU32 { .. }
            | NodeKind::SoaField { .. }
            | NodeKind::GpuThreadId { .. }
            | NodeKind::GpuBuiltin { .. }
            | NodeKind::Barrier { .. }
            | NodeKind::Source { .. }
            | NodeKind::Map { .. }
            | NodeKind::Filter { .. }
            | NodeKind::Zip { .. }
            | NodeKind::Reduce { .. }
            | NodeKind::Scan { .. }
            | NodeKind::Tile { .. }
            | NodeKind::MatMulTile { .. }
            | NodeKind::AttentionTile { .. } => {}
        }
    }
    for &ty in module.val_tys().iter().chain(module.type_pool.as_slice()) {
        verify_type(module, ty)?;
    }
    // Each tuple-pool entry is checked once. Grey entries detect recursive tuple types;
    // the explicit DFS stack bounds nesting without recursion or exponential revisits.
    let mut marks = LinearGuard::new(CompactVec::<u8>::new(), |v| v.drop_with(alloc));
    marks.try_resize(module.type_pool.len(), 0).map_err(GpuAirVerifyError::ScratchAllocation)?;
    let mut stack = LinearGuard::new(CompactVec::<(usize, usize)>::new(), |v| v.drop_with(alloc));
    let bad_index = GpuAirVerifyError::InvalidTypeOrTable { what: "GPU AIR invalid tuple index" };
    for root in 0..module.type_pool.len() {
        let mark = marks.as_mut_slice().get_mut(root).ok_or(bad_index)?;
        if *mark == 2 {
            continue;
        }
        *mark = 1;
        stack.try_push((root, 0)).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
        while let Some((index, next)) = stack.as_mut_slice().last_mut() {
            let ty = *module.type_pool.as_slice().get(*index).ok_or(bad_index)?;
            let AirGpuTy::Tuple { fields } = ty else {
                *marks.as_mut_slice().get_mut(*index).ok_or(bad_index)? = 2;
                stack.pop();
                continue;
            };
            let range = checked_range(fields, module.type_pool.len())?;
            if *next >= range.len() {
                *marks.as_mut_slice().get_mut(*index).ok_or(bad_index)? = 2;
                stack.pop();
                continue;
            }
            let child = range.start.checked_add(*next).ok_or(bad_index)?;
            *next = next.checked_add(1).ok_or(bad_index)?;
            let mark = marks.as_mut_slice().get_mut(child).ok_or(bad_index)?;
            match *mark {
                1 => {
                    return Err(GpuAirVerifyError::InvalidTypeOrTable {
                        what: "GPU AIR recursive tuple type",
                    });
                }
                2 => continue,
                _ => {}
            }
            if stack.len() >= MAX_REGION_DEPTH {
                return Err(GpuAirVerifyError::NestingTooDeep { limit: MAX_REGION_DEPTH });
            }
            *mark = 1;
            stack.try_push((child, 0)).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
        }
    }
    Ok(())
}

fn push_region_frame(
    module: &AirGpuModule,
    region: RegionId,
    ctrl_uniformity: Uniformity,
    require_pure: bool,
    region_seen: &mut [bool],
    stack: &mut CompactVec<VerifyFrame>,
) -> Result<(), GpuAirVerifyError> using alloc: Alloc<'_> {
    if region.index() >= module.region_count() {
        return Err(GpuAirVerifyError::InvalidRegion { region });
    }
    let Some(seen_slot) = region_seen.get_mut(region.index()) else {
        return Err(GpuAirVerifyError::InvalidRegion { region });
    };
    if *seen_slot {
        return Err(GpuAirVerifyError::SharedRegion { region });
    }
    if stack.len() >= MAX_REGION_DEPTH {
        return Err(GpuAirVerifyError::NestingTooDeep { limit: MAX_REGION_DEPTH });
    }
    *seen_slot = true;
    stack.try_push(
        VerifyFrame {
            region,
            next_node: 0,
            scope_mark: 0,
            ctrl_uniformity,
            require_pure,
            entered: false,
            pending_outputs: None,
        },
    ).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
    Ok(())
}

#[inline]
fn require_val(
    module: &AirGpuModule,
    region: RegionId,
    in_scope: &[u8],
    val: ValId,
) -> Result<AirGpuTy, GpuAirVerifyError> {
    if in_scope.get(val.index()).copied().unwrap_or(0) == 0 {
        return Err(GpuAirVerifyError::OutOfScopeValue { region, val });
    }
    module.val_ty(val).ok_or(GpuAirVerifyError::OutOfScopeValue { region, val })
}

#[inline]
fn consume_state(
    module: &AirGpuModule,
    region: RegionId,
    node: NodeId,
    in_scope: &[u8],
    state_consumed: &mut [bool],
    state: ValId,
) -> Result<(), GpuAirVerifyError> {
    let ty = require_val(module, region, in_scope, state)?;
    if !ty.is_state() {
        return Err(GpuAirVerifyError::TypeMismatch {
            region,
            node: Some(node),
            what: "expected State token",
        });
    }
    let Some(slot) = state_consumed.get_mut(state.index()) else {
        return Err(GpuAirVerifyError::OutOfScopeValue { region, val: state });
    };
    if *slot {
        return Err(GpuAirVerifyError::DuplicateStateUse { region, state });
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
) -> Result<(), GpuAirVerifyError> {
    let Some(slot) = children.get_mut(*count) else {
        return Err(GpuAirVerifyError::NestingTooDeep { limit: children.len() });
    };
    *slot = (region, unif, require_pure);
    *count = count.strict_add(1);
    Ok(())
}

fn verify_node(
    module: &AirGpuModule,
    region: RegionId,
    node: NodeId,
    kind: NodeKind,
    outputs: &[ValId],
    ctrl_unif: Uniformity,
    in_scope: &[u8],
    state_consumed: &mut [bool],
    children: &mut [(RegionId, Uniformity, bool); 16],
    child_count: &mut usize,
) -> Result<(), GpuAirVerifyError> {
    let expected_arity = match kind {
        NodeKind::If { .. }
        | NodeKind::Switch { .. }
        | NodeKind::For { .. }
        | NodeKind::While { .. }
        | NodeKind::Tile { .. } => None,
        NodeKind::Load { .. }
        | NodeKind::SoaField { .. }
        | NodeKind::AtomicAddU32 { .. }
        | NodeKind::AtomicMinU32 { .. }
        | NodeKind::AtomicAddU64 { .. }
        | NodeKind::AtomicMinU64 { .. }
        | NodeKind::AtomicCasU32 { .. }
        | NodeKind::Source { .. }
        | NodeKind::FusedPipeline { .. } => Some(2),
        NodeKind::ConstI32(_)
        | NodeKind::ConstU32(_)
        | NodeKind::ConstI64(_)
        | NodeKind::ConstF32(_)
        | NodeKind::ConstBool(_)
        | NodeKind::Unary { .. }
        | NodeKind::Binary { .. }
        | NodeKind::Select { .. }
        | NodeKind::Store { .. }
        | NodeKind::GpuThreadId { .. }
        | NodeKind::GpuBuiltin { .. }
        | NodeKind::Barrier { .. }
        | NodeKind::Map { .. }
        | NodeKind::Filter { .. }
        | NodeKind::Zip { .. }
        | NodeKind::Reduce { .. }
        | NodeKind::Scan { .. }
        | NodeKind::MatMulTile { .. }
        | NodeKind::AttentionTile { .. } => Some(1),
    };
    if expected_arity.is_some_and(|arity| outputs.len() != arity) {
        return Err(GpuAirVerifyError::ArityMismatch {
            region,
            node: Some(node),
            what: "GPU AIR node output arity mismatch",
        });
    }
    let port_ty = |ports: &[ValId], index: usize| ports.get(index).and_then(|&v| module.val_ty(v));
    let expect_out =
        |idx: usize, expected: AirGpuTy, what: &'static str| -> Result<(), GpuAirVerifyError> {
            let Some(&v) = outputs.get(idx) else {
                return Err(GpuAirVerifyError::ArityMismatch { region, node: Some(node), what });
            };
            if module.val_ty(v) != Some(expected) {
                return Err(GpuAirVerifyError::TypeMismatch { region, node: Some(node), what });
            }
            Ok(())
        };

    let writable_elem = |buf| {
        let AirGpuTy::Ptr { elem, space: AddrSpace::Global | AddrSpace::Shared | AddrSpace::Private } =
            require_val(module, region, in_scope, buf)?
        else {
            return Err(GpuAirVerifyError::TypeMismatch {
                region,
                node: Some(node),
                what: "Output buffer must be a writable pointer",
            });
        };
        Ok(elem)
    };

    // A literal index can be checked against the declared allocation before any
    // backend narrows it or scales it to a byte address.
    let checked_index = |buf: ValId, idx: ValId| {
        let ty = require_val(module, region, in_scope, idx)?;
        if let Some(AirGpuTy::Ptr { elem, space: AddrSpace::Shared }) = module.val_ty(buf) {
            if let (Some(tile), Some(index)) = (module.shared_tile(buf), const_int_val(module, idx)) {
                if index < 0 || index >= i128::from(tile.shared_bytes.strict_div(elem.byte_width())) {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "Constant shared-memory index outside allocation",
                    });
                }
            }
        }
        Ok(ty)
    };

    // Stream loops use the declared length directly, including zipped inputs and scan outputs.
    let check_extent = |buf, len: u32| {
        if let Some(AirGpuTy::Ptr { elem, space: AddrSpace::Shared }) = module.val_ty(buf) {
            let capacity = module.shared_tile(buf).map(|tile| tile.shared_bytes.strict_div(elem.byte_width()));
            if !capacity.is_some_and(|n| len <= n) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Stream requires a shared tile covering its full length",
                });
            }
        }
        Ok(())
    };

    match kind {
        NodeKind::ConstI32(_) => expect_out(0, AirGpuTy::I32, "ConstI32 output must be i32")?,
        NodeKind::ConstU32(_) => expect_out(0, AirGpuTy::U32, "ConstU32 output must be u32")?,
        NodeKind::ConstI64(_) => expect_out(0, AirGpuTy::I64, "ConstI64 output must be i64")?,
        NodeKind::ConstF32(_) => expect_out(0, AirGpuTy::F32, "ConstF32 output must be f32")?,
        NodeKind::ConstBool(_) => expect_out(0, AirGpuTy::BOOL, "ConstBool output must be bool")?,

        NodeKind::Unary { op, arg } => {
            let arg_ty = require_val(module, region, in_scope, arg)?;
            let Some(scalar) = arg_ty.scalar() else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Unary operand must be scalar",
                });
            };
            let supported = match op {
                UnaryOp::Cast(_) => true,
                UnaryOp::Not => scalar == ScalarTy::Bool || scalar.is_int(),
                UnaryOp::Neg | UnaryOp::Abs => scalar.is_float() || scalar.is_signed_int(),
                UnaryOp::Sqrt
                | UnaryOp::Exp
                | UnaryOp::Sin
                | UnaryOp::Cos
                | UnaryOp::Floor
                | UnaryOp::Fract
                | UnaryOp::Rsqrt => scalar.is_float(),
            };
            if !supported {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "GPU AIR unary operation does not accept its operand type",
                });
            }
            let out_ty = match op {
                UnaryOp::Cast(dst) => AirGpuTy::Scalar(dst),
                UnaryOp::Neg
                | UnaryOp::Not
                | UnaryOp::Abs
                | UnaryOp::Sqrt
                | UnaryOp::Exp
                | UnaryOp::Sin
                | UnaryOp::Cos
                | UnaryOp::Floor
                | UnaryOp::Fract
                | UnaryOp::Rsqrt => AirGpuTy::Scalar(scalar),
            };
            expect_out(0, out_ty, "Unary output type mismatch")?;
        }

        NodeKind::Binary { op, lhs, rhs } => {
            let lt = require_val(module, region, in_scope, lhs)?;
            let rt = require_val(module, region, in_scope, rhs)?;
            let supported = lt.scalar().is_some_and(|scalar| match op {
                BinaryOp::Eq | BinaryOp::Ne => true,
                BinaryOp::And | BinaryOp::Or | BinaryOp::Xor => {
                    scalar == ScalarTy::Bool || scalar.is_int()
                }
                BinaryOp::Shl | BinaryOp::Shr => scalar.is_int(),
                BinaryOp::Pow | BinaryOp::Atan2 => scalar.is_float(),
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Rem
                | BinaryOp::Min
                | BinaryOp::Max
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge => scalar.is_int() || scalar.is_float(),
            });
            if lt != rt || !supported {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Binary operands must be matching scalars accepted by the operation",
                });
            }
            if matches!(op, BinaryOp::Div | BinaryOp::Rem) {
                let divisor = const_int_val(module, rhs);
                let overflow = divisor == Some(-1)
                    && const_int_val(module, lhs).is_some_and(|x| {
                        (lt == AirGpuTy::I32 && x == i128::from(i32::MIN))
                            || (lt == AirGpuTy::I64 && x == i128::from(i64::MIN))
                    });
                if divisor == Some(0) || overflow {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "Integer division or remainder by zero or with overflowing quotient",
                    });
                }
            }
            let out_ty = if op.is_comparison() { AirGpuTy::BOOL } else { lt };
            expect_out(0, out_ty, "Binary output type mismatch")?;
        }

        NodeKind::Select { cond, if_true, if_false } => {
            if require_val(module, region, in_scope, cond)? != AirGpuTy::BOOL {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Select condition must be bool",
                });
            }
            let tt = require_val(module, region, in_scope, if_true)?;
            let ft = require_val(module, region, in_scope, if_false)?;
            if tt != ft {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Select arms must match in type",
                });
            }
            expect_out(0, tt, "Select output must match arm type")?;
        }

        NodeKind::Load { buf, idx, state } | NodeKind::SoaField { base: buf, idx, state, .. } => {
            let base_ty = require_val(module, region, in_scope, buf)?;
            let idx_ty = checked_index(buf, idx)?;
            let elem = if let AirGpuTy::Ptr { elem, .. } = base_ty {
                idx_ty.scalar().is_some_and(ScalarTy::is_int).then_some(elem)
            } else if let AirGpuTy::Tensor { elem, shape, .. } = base_ty {
                // Tensor loads index the logical shape before lowering applies any tile padding.
                if let Some(index) = const_int_val(module, idx) {
                    if index < 0 || index >= i128::from(shape.elem_count()) {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "Constant tensor index outside logical shape",
                        });
                    }
                }
                (matches!(kind, NodeKind::Load { .. }) && idx_ty == AirGpuTy::U32).then_some(elem)
            } else {
                None
            };
            let elem = elem.ok_or(GpuAirVerifyError::TypeMismatch {
                region,
                node: Some(node),
                what: "Load requires an integer-indexed pointer or a u32-indexed tensor",
            })?;
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::Scalar(elem), "Load/SoaField elem output mismatch")?;
            expect_out(1, AirGpuTy::State, "Load/SoaField state output must be State")?;
        }

        NodeKind::Store { buf, idx, val, state } => {
            let elem = writable_elem(buf)?;
            let idx_ty = checked_index(buf, idx)?;
            if !idx_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Store index must be integer",
                });
            }
            if require_val(module, region, in_scope, val)? != AirGpuTy::Scalar(elem) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Store value must match Ptr elem type",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::State, "Store output must be State")?;
        }

        NodeKind::AtomicAddU32 { buf, idx, val, state }
        | NodeKind::AtomicMinU32 { buf, idx, val, state } => {
            let AirGpuTy::Ptr {
                elem: ScalarTy::U32,
                space: AddrSpace::Global | AddrSpace::Shared,
            } = require_val(module, region, in_scope, buf)?
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Atomic*U32 base must be Global/Shared Ptr<u32>",
                });
            };
            let idx_ty = checked_index(buf, idx)?;
            if !idx_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Atomic*U32 index must be integer",
                });
            }
            if require_val(module, region, in_scope, val)? != AirGpuTy::U32 {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Atomic*U32 operand must be u32",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::U32, "Atomic*U32 old-value output must be u32")?;
            expect_out(1, AirGpuTy::State, "Atomic*U32 state output must be State")?;
        }

        NodeKind::AtomicAddU64 { buf, idx, val, state }
        | NodeKind::AtomicMinU64 { buf, idx, val, state } => {
            let AirGpuTy::Ptr {
                elem: ScalarTy::U64,
                space: AddrSpace::Global | AddrSpace::Shared,
            } = require_val(module, region, in_scope, buf)?
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Atomic*U64 base must be Global/Shared Ptr<u64>",
                });
            };
            let idx_ty = checked_index(buf, idx)?;
            if !idx_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Atomic*U64 index must be integer",
                });
            }
            if require_val(module, region, in_scope, val)? != AirGpuTy::U64 {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Atomic*U64 operand must be u64",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::U64, "Atomic*U64 old-value output must be u64")?;
            expect_out(1, AirGpuTy::State, "Atomic*U64 state output must be State")?;
        }

        NodeKind::AtomicCasU32 { buf, idx, expected, desired, state } => {
            let AirGpuTy::Ptr {
                elem: ScalarTy::U32,
                space: AddrSpace::Global | AddrSpace::Shared,
            } = require_val(module, region, in_scope, buf)?
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AtomicCasU32 base must be Global/Shared Ptr<u32>",
                });
            };
            let idx_ty = checked_index(buf, idx)?;
            if !idx_ty.scalar().is_some_and(ScalarTy::is_int) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AtomicCasU32 index must be integer",
                });
            }
            if require_val(module, region, in_scope, expected)? != AirGpuTy::U32
                || require_val(module, region, in_scope, desired)? != AirGpuTy::U32
            {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AtomicCasU32 expected and desired operands must be u32",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::U32, "AtomicCasU32 old-value output must be u32")?;
            expect_out(1, AirGpuTy::State, "AtomicCasU32 state output must be State")?;
        }

        NodeKind::GpuThreadId { axis } => {
            if axis > 2 {
                return Err(GpuAirVerifyError::InvalidAxis { node, axis });
            }
            expect_out(0, AirGpuTy::U32, "GpuThreadId output must be u32")?;
        }

        NodeKind::GpuBuiltin { axis, .. } => {
            if axis > 2 {
                return Err(GpuAirVerifyError::InvalidAxis { node, axis });
            }
            expect_out(0, AirGpuTy::U32, "GpuBuiltin output must be u32")?;
        }

        NodeKind::Barrier { state, .. } => {
            if ctrl_unif != Uniformity::Uniform {
                return Err(GpuAirVerifyError::NonUniformBarrier { region, node });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::State, "Barrier output must be State")?;
        }

        NodeKind::If { cond, inputs, then_region, else_region } => {
            if require_val(module, region, in_scope, cond)? != AirGpuTy::BOOL {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "If condition must be bool",
                });
            }
            let cond_u = module.val_uniformity(cond).unwrap_or(Uniformity::Divergent);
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
            let Some(selector) = sc_ty.scalar().filter(|ty| ty.is_int()) else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Switch scrutinee must be integer",
                });
            };
            let sc_u = module.val_uniformity(scrutinee).unwrap_or(Uniformity::Divergent);
            let arm_u = ctrl_unif.join(sc_u);

            let in_vals = module.val_slice(inputs);
            for &iv in in_vals {
                let ty = require_val(module, region, in_scope, iv)?;
                if ty.is_state() {
                    consume_state(module, region, node, in_scope, state_consumed, iv)?;
                }
            }
            // The child cap bounds this prefix scan. Case values are raw selector bits.
            let mask = u64::MAX.strict_shr(u64::BITS.strict_sub(selector.bit_width()));
            let cases = module.switch_arm_slice(arms);
            for (i, &arm) in cases.iter().enumerate() {
                if cases.iter().take(i).any(|prev| (prev.value ^ arm.value) & mask == 0) {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "Duplicate Switch case at scrutinee width",
                    });
                }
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
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "For start/end/step must be matching integers",
                });
            }
            let loop_u = ctrl_unif
                .join(module.val_uniformity(start).unwrap_or(Uniformity::Divergent))
                .join(module.val_uniformity(end).unwrap_or(Uniformity::Divergent))
                .join(module.val_uniformity(step).unwrap_or(Uniformity::Divergent));

            let inits = module.val_slice(init_vals);
            if inits.len() != outputs.len() {
                return Err(GpuAirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "For init_vals and outputs must have same arity",
                });
            }
            let body_params = module.region_params(body_region);
            let body_results = module.region_results(body_region);
            let Some((&induction, carried)) = body_params.split_first() else {
                return Err(GpuAirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "For body requires an induction parameter",
                });
            };
            if carried.len() != inits.len() || body_results.len() != inits.len() {
                return Err(GpuAirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "For body params must be (iv, carried...) and results (carried...)",
                });
            }
            if module.val_ty(induction) != Some(st_ty) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "For body iv parameter must match start/end type",
                });
            }
            for (((&iv, &bp), &br), &ov) in inits
                .iter()
                .zip(carried.iter())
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
                    return Err(GpuAirVerifyError::TypeMismatch {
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
                return Err(GpuAirVerifyError::ArityMismatch {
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
            let [condition] = cond_results else {
                return Err(GpuAirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "While cond_region must take carried vals and yield 1 bool",
                });
            };
            if cond_params.len() != inits.len() {
                return Err(GpuAirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "While condition must take all carried values",
                });
            }
            if module.val_ty(*condition) != Some(AirGpuTy::BOOL) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "While cond_region result must be bool",
                });
            }
            for (&param, &init) in cond_params.iter().zip(inits) {
                if module.val_ty(param) != module.val_ty(init) {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "While condition parameter type mismatch",
                    });
                }
            }
            verify_region_ports(module, region, node, body_region, inits, outputs)?;
            let cond_u = module.val_uniformity(*condition).unwrap_or(Uniformity::Divergent);
            // After the first iteration only lanes that continued re-enter the condition.
            let loop_u = ctrl_unif.join(cond_u);
            push_child(children, child_count, cond_region, loop_u, false)?;
            push_child(children, child_count, body_region, loop_u, false)?;
        }

        NodeKind::Source { buf, len, elem, state } => {
            let AirGpuTy::Ptr { elem: ptr_elem, .. } = require_val(module, region, in_scope, buf)?
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Source buffer must be Ptr",
                });
            };
            check_extent(buf, len)?;
            if ptr_elem != elem {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Source elem type must match Ptr elem",
                });
            }
            consume_state(module, region, node, in_scope, state_consumed, state)?;
            expect_out(0, AirGpuTy::Stream { elem, len }, "Source output 0 must be Stream")?;
            expect_out(1, AirGpuTy::State, "Source output 1 must be State")?;
        }

        NodeKind::Map { input, body_region } => {
            let in_ty = require_val(module, region, in_scope, input)?;
            let body_params = module.region_params(body_region);
            let body_results = module.region_results(body_region);
            let len = match in_ty {
                AirGpuTy::Stream { elem, len } => {
                    if body_params.len() != 1
                        || port_ty(body_params, 0) != Some(AirGpuTy::Scalar(elem))
                    {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "Map body param must match Stream elem",
                        });
                    }
                    len
                }
                AirGpuTy::ZippedStream { lhs, rhs, len } => {
                    if body_params.len() != 2
                        || port_ty(body_params, 0) != Some(AirGpuTy::Scalar(lhs))
                        || port_ty(body_params, 1) != Some(AirGpuTy::Scalar(rhs))
                    {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "Map body params must match ZippedStream (lhs, rhs)",
                        });
                    }
                    len
                }
                AirGpuTy::Unit
                | AirGpuTy::Scalar(_)
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Ptr { .. }
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Tile { .. } => {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "Map input must be Stream or ZippedStream",
                    });
                }
            };
            let [res_v] = body_results else {
                return Err(GpuAirVerifyError::ArityMismatch {
                    region,
                    node: Some(node),
                    what: "Map body must yield 1 scalar",
                });
            };
            let Some(out_elem) = module.val_ty(*res_v).and_then(AirGpuTy::scalar) else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Map body result must be scalar",
                });
            };
            expect_out(0, AirGpuTy::Stream { elem: out_elem, len }, "Map output stream mismatch")?;
            push_child(children, child_count, body_region, ctrl_unif, true)?;
        }

        NodeKind::Filter { input, pred_region } => {
            let Some((elem, len)) =
                require_val(module, region, in_scope, input)?.stream_elem_and_len()
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Filter input must be Stream",
                });
            };
            let pred_params = module.region_params(pred_region);
            let pred_results = module.region_results(pred_region);
            if pred_params.len() != 1
                || port_ty(pred_params, 0) != Some(AirGpuTy::Scalar(elem))
                || pred_results.len() != 1
                || port_ty(pred_results, 0) != Some(AirGpuTy::BOOL)
            {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Filter pred_region must be (elem) -> bool",
                });
            }
            expect_out(0, AirGpuTy::Stream { elem, len }, "Filter output stream mismatch")?;
            push_child(children, child_count, pred_region, ctrl_unif, true)?;
        }

        NodeKind::Zip { lhs, rhs } => {
            let Some((le, llen)) =
                require_val(module, region, in_scope, lhs)?.stream_elem_and_len()
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Zip lhs must be Stream",
                });
            };
            let Some((re, rlen)) =
                require_val(module, region, in_scope, rhs)?.stream_elem_and_len()
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Zip rhs must be Stream",
                });
            };
            if llen != rlen {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Zip stream lengths must match",
                });
            }
            expect_out(
                0,
                AirGpuTy::ZippedStream { lhs: le, rhs: re, len: llen },
                "Zip output must be ZippedStream",
            )?;
        }

        NodeKind::Reduce { input, init, .. } => {
            let Some((elem, _)) =
                require_val(module, region, in_scope, input)?.stream_elem_and_len()
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Reduce input must be Stream",
                });
            };
            let init_ty = require_val(module, region, in_scope, init)?;
            if init_ty != AirGpuTy::Scalar(elem) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Reduce init must match Stream elem",
                });
            }
            expect_out(0, init_ty, "Reduce output must match init type")?;
        }

        NodeKind::Scan { input, init, out_buf, .. } => {
            let Some((elem, len)) =
                require_val(module, region, in_scope, input)?.stream_elem_and_len()
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan input must be Stream",
                });
            };
            let init_ty = require_val(module, region, in_scope, init)?;
            if init_ty != AirGpuTy::Scalar(elem) {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan init must match Stream elem",
                });
            }
            let out_elem = writable_elem(out_buf)?;
            check_extent(out_buf, len)?;
            if out_elem != elem {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Scan out_buf elem must match Stream elem",
                });
            }
            expect_out(0, init_ty, "Scan output must match elem scalar")?;
        }

        NodeKind::Tile { input, tile_m, tile_n, tile_k, body_region, cute_tile } => {
            let input_ty = require_val(module, region, in_scope, input)?;
            if tile_m == 0 || tile_n == 0 || tile_k == 0 {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Tile dimensions must be nonzero",
                });
            }
            let Some(elem) = type_elem(input_ty) else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "Tile input must have a scalar element type",
                });
            };
            verify_tile_annotation(cute_tile, elem)?;
            push_child(children, child_count, body_region, ctrl_unif, false)?;
        }

        NodeKind::MatMulTile {
            lhs,
            rhs,
            m,
            n,
            k,
            transpose_rhs,
            tile_m,
            tile_n,
            tile_k,
            cute_tile,
        } => {
            let lt = require_val(module, region, in_scope, lhs)?;
            let rt = require_val(module, region, in_scope, rhs)?;
            let (
                AirGpuTy::Tensor { elem: le, shape: ls, .. },
                AirGpuTy::Tensor { elem: re, shape: rs, .. },
            ) = (lt, rt)
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "MatMulTile operands must be tensors",
                });
            };
            let rhs_shape = if transpose_rhs { Shape::d2(n, k) } else { Shape::d2(k, n) };
            if m == 0
                || n == 0
                || k == 0
                || tile_m == 0
                || tile_n == 0
                || tile_k == 0
                || ls != Shape::d2(m, k)
                || rs != rhs_shape
                || le != re
                || !(le.is_float() || le.is_int())
            {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "MatMulTile dimensions or element types mismatch",
                });
            }
            let Some(AirGpuTy::Tensor { elem, shape, .. }) = port_ty(outputs, 0) else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "MatMulTile output must be a tensor",
                });
            };
            let policy = module.node_policies().get(node.index())
                .ok_or(GpuAirVerifyError::InvalidNode { node })?;
            if shape != Shape::d2(m, n)
                || (elem != le && elem != policy.accum)
                || (le.is_float() && !elem.is_float())
                || (le.is_int() && !elem.is_int())
            {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "MatMulTile output shape or accumulation type mismatch",
                });
            }
            verify_tile_annotation(cute_tile, le)?;
        }

        NodeKind::AttentionTile {
            q,
            k,
            v,
            seq_len,
            head_dim,
            tile_k,
            scale_bits,
            cute_tile,
            ..
        } => {
            let qt = require_val(module, region, in_scope, q)?;
            let kt = require_val(module, region, in_scope, k)?;
            let vt = require_val(module, region, in_scope, v)?;
            let AirGpuTy::Tensor { elem, shape, .. } = qt else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AttentionTile operands must be tensors",
                });
            };
            let same_tensor = |ty| {
                matches!(ty, AirGpuTy::Tensor { elem: e, shape: s, .. }
                if e == elem && s == shape)
            };
            let policy = module.node_policies().get(node.index())
                .ok_or(GpuAirVerifyError::InvalidNode { node })?;
            if seq_len == 0
                || head_dim == 0
                || tile_k == 0
                || !elem.is_float()
                || shape != Shape::d2(seq_len, head_dim)
                || !same_tensor(kt)
                || !same_tensor(vt)
                || !f32::from_bits(scale_bits).is_finite()
                || !policy.allows_online_fusion()
            {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AttentionTile requires matching tensors and an online-softmax numeric policy",
                });
            }
            let Some(AirGpuTy::Tensor { elem: oe, shape: os, .. }) = port_ty(outputs, 0)
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AttentionTile output must be a tensor",
                });
            };
            if os != shape
                || (oe != elem && oe != policy.accum)
                || !oe.is_float()
            {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "AttentionTile output shape or accumulation type mismatch",
                });
            }
            verify_tile_annotation(cute_tile, elem)?;
        }

        NodeKind::FusedPipeline { source_buf, rhs_buf, len, elem, state, stages, sink } => {
            let AirGpuTy::Ptr { elem: src_elem, .. } =
                require_val(module, region, in_scope, source_buf)?
            else {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "FusedPipeline source_buf must be Ptr",
                });
            };
            check_extent(source_buf, len)?;
            if src_elem != elem {
                return Err(GpuAirVerifyError::TypeMismatch {
                    region,
                    node: Some(node),
                    what: "FusedPipeline source_buf elem mismatch",
                });
            }
            let rhs_elem = if let Some(rb) = rhs_buf {
                let AirGpuTy::Ptr { elem: re, .. } = require_val(module, region, in_scope, rb)?
                else {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region,
                        node: Some(node),
                        what: "FusedPipeline rhs_buf must be Ptr",
                    });
                };
                check_extent(rb, len)?;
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
                            || port_ty(ps, 0) != Some(AirGpuTy::Scalar(cur_elem))
                            || rs.len() != 1
                        {
                            return Err(GpuAirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::Map signature mismatch",
                            });
                        }
                        let Some(next_elem) = port_ty(rs, 0).and_then(AirGpuTy::scalar)
                        else {
                            return Err(GpuAirVerifyError::TypeMismatch {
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
                            return Err(GpuAirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::ZipMap requires rhs_buf",
                            });
                        };
                        let ps = module.region_params(sr);
                        let rs = module.region_results(sr);
                        if ps.len() != 2
                            || port_ty(ps, 0) != Some(AirGpuTy::Scalar(cur_elem))
                            || port_ty(ps, 1) != Some(AirGpuTy::Scalar(re))
                            || rs.len() != 1
                        {
                            return Err(GpuAirVerifyError::TypeMismatch {
                                region,
                                node: Some(node),
                                what: "FusedStage::ZipMap signature mismatch",
                            });
                        }
                        let Some(next_elem) = port_ty(rs, 0).and_then(AirGpuTy::scalar)
                        else {
                            return Err(GpuAirVerifyError::TypeMismatch {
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
                            || port_ty(ps, 0) != Some(AirGpuTy::Scalar(cur_elem))
                            || rs.len() != 1
                            || port_ty(rs, 0) != Some(AirGpuTy::BOOL)
                        {
                            return Err(GpuAirVerifyError::TypeMismatch {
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
                    if require_val(module, region, in_scope, init)? != AirGpuTy::Scalar(cur_elem) {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Reduce init must match final stage elem",
                        });
                    }
                    expect_out(
                        0,
                        AirGpuTy::Scalar(cur_elem),
                        "FusedPipeline Reduce output 0 mismatch",
                    )?;
                    expect_out(1, AirGpuTy::State, "FusedPipeline output 1 must be State")?;
                }
                FusedSink::Scan { init, out_buf, .. } => {
                    if require_val(module, region, in_scope, init)? != AirGpuTy::Scalar(cur_elem) {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Scan init mismatch",
                        });
                    }
                    let oe = writable_elem(out_buf)?;
                    check_extent(out_buf, len)?;
                    if oe != cur_elem {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Scan out_buf elem mismatch",
                        });
                    }
                    expect_out(
                        0,
                        AirGpuTy::Scalar(cur_elem),
                        "FusedPipeline Scan output 0 mismatch",
                    )?;
                    expect_out(1, AirGpuTy::State, "FusedPipeline output 1 must be State")?;
                }
                FusedSink::Store { out_buf } => {
                    let oe = writable_elem(out_buf)?;
                    check_extent(out_buf, len)?;
                    if oe != cur_elem {
                        return Err(GpuAirVerifyError::TypeMismatch {
                            region,
                            node: Some(node),
                            what: "FusedSink::Store out_buf elem mismatch",
                        });
                    }
                    expect_out(0, AirGpuTy::U32, "FusedPipeline Store output 0 must be u32 count")?;
                    expect_out(1, AirGpuTy::State, "FusedPipeline output 1 must be State")?;
                }
            }
        }
    }

    Ok(())
}

fn verify_region_ports(
    module: &AirGpuModule,
    parent: RegionId,
    node: NodeId,
    child: RegionId,
    in_vals: &[ValId],
    outputs: &[ValId],
) -> Result<(), GpuAirVerifyError> {
    if child.index() >= module.region_count() {
        return Err(GpuAirVerifyError::InvalidRegion { region: child });
    }
    let params = module.region_params(child);
    let results = module.region_results(child);
    if params.len() != in_vals.len() {
        return Err(GpuAirVerifyError::ArityMismatch {
            region: parent,
            node: Some(node),
            what: "child region param arity mismatch",
        });
    }
    if results.len() != outputs.len() {
        return Err(GpuAirVerifyError::ArityMismatch {
            region: parent,
            node: Some(node),
            what: "child region result arity mismatch",
        });
    }
    for (&iv, &p) in in_vals.iter().zip(params.iter()) {
        if module.val_ty(p) != module.val_ty(iv) {
            return Err(GpuAirVerifyError::TypeMismatch {
                region: parent,
                node: Some(node),
                what: "child region param type mismatch",
            });
        }
    }
    for (&ov, &res) in outputs.iter().zip(results.iter()) {
        if module.val_ty(res) != module.val_ty(ov) {
            return Err(GpuAirVerifyError::TypeMismatch {
                region: parent,
                node: Some(node),
                what: "child region result type mismatch",
            });
        }
    }
    Ok(())
}

fn compute_digest(module: &AirGpuModule) -> [u8; 32] {
    let mut h = Hasher::on(Engine::SCALAR, Mode::Hash);
    // Keep the original v1 domain bytes independent of the crate owning the IR.
    h.update(b"blaze-");
    h.update(b"air-gpu-rvsdg-v1");
    h.update(&usize_to_u32_sat(module.func_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.region_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.node_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.val_count()).to_le_bytes());
    h.update(&usize_to_u32_sat(module.names.len()).to_le_bytes());
    h.update(module.names.as_str().as_bytes());
    for f in module.funcs.as_slice() {
        hash_range(&mut h, f.name);
        h.update(&f.root_region.0.to_le_bytes());
        h.update(&[u8::from(f.is_gpu_kernel)]);
        for dim in f.workgroup_size {
            h.update(&dim.to_le_bytes());
        }
    }
    h.update(&usize_to_u32_sat(module.shared_tiles.len()).to_le_bytes());
    for &(param, tile) in module.shared_tiles.as_slice() {
        h.update(&param.0.to_le_bytes());
        hash_tile(&mut h, Some(tile));
    }
    for (&ty, &unif, &eff, &def) in module.vals.iter() {
        hash_ty(&mut h, ty);
        h.update(&[uniformity_tag(unif), eff.0]);
        match def {
            ValDef::RegionParam { region, index } => {
                h.update(&[0]).update(&region.0.to_le_bytes()).update(&index.to_le_bytes());
            }
            ValDef::NodeOutput { node, output } => {
                h.update(&[1]).update(&node.0.to_le_bytes()).update(&output.to_le_bytes());
            }
        }
    }
    for (&rk, &pr, &nr, &rr) in module.regions.iter() {
        h.update(&[region_kind_tag(rk)]);
        hash_range(&mut h, pr);
        hash_range(&mut h, nr);
        hash_range(&mut h, rr);
    }
    for (&kind, &outs, &eff, &unif, &pol) in module.nodes.iter() {
        h.update(&[eff.0, uniformity_tag(unif)]);
        h.update(&pol.to_bits().to_le_bytes());
        h.update(&[scalar_ty_tag(pol.accum)]);
        hash_range(&mut h, outs);
        hash_node_kind(&mut h, kind);
    }
    h.update(&usize_to_u32_sat(module.val_pool.len()).to_le_bytes());
    for v in module.val_pool.as_slice() {
        h.update(&v.0.to_le_bytes());
    }
    h.update(&usize_to_u32_sat(module.type_pool.len()).to_le_bytes());
    for &ty in module.type_pool.as_slice() {
        hash_ty(&mut h, ty);
    }
    h.update(&usize_to_u32_sat(module.node_pool.len()).to_le_bytes());
    for n in module.node_pool.as_slice() {
        h.update(&n.0.to_le_bytes());
    }
    h.update(&usize_to_u32_sat(module.switch_arms.len()).to_le_bytes());
    for arm in module.switch_arms.as_slice() {
        h.update(&arm.value.to_le_bytes()).update(&arm.region.0.to_le_bytes());
    }
    h.update(&usize_to_u32_sat(module.fused_stages.len()).to_le_bytes());
    for &stage in module.fused_stages.as_slice() {
        let (tag, region) = match stage {
            FusedStage::Map { region } => (0, region),
            FusedStage::ZipMap { region } => (1, region),
            FusedStage::Filter { region } => (2, region),
        };
        h.update(&[tag]).update(&region.0.to_le_bytes());
    }
    h.update(&module.events.event_count().to_le_bytes());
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

fn hash_range(h: &mut Hasher, range: RangeU32) {
    h.update(&range.start.to_le_bytes()).update(&range.len.to_le_bytes());
}

fn hash_tile(h: &mut Hasher, tile: Option<CuteTileAnnotation>) {
    let Some(tile) = tile else {
        h.update(&[0]);
        return;
    };
    h.update(&[1, tile.layout.rank]).update(&tile.shared_bytes.to_le_bytes());
    for (extent, stride) in tile.layout.shape.into_iter().zip(tile.layout.stride) {
        h.update(&extent.to_le_bytes()).update(&stride.to_le_bytes());
    }
    match tile.swizzle {
        None => {
            h.update(&[0]);
        }
        Some(s) => {
            h.update(&[1, s.bits, s.base, s.shift]);
        }
    }
}

fn hash_ty(h: &mut Hasher, ty: AirGpuTy) {
    match ty {
        AirGpuTy::Unit => {
            h.update(&[0]);
        }
        AirGpuTy::Scalar(elem) => {
            h.update(&[1, scalar_ty_tag(elem)]);
        }
        AirGpuTy::VecN { elem, lanes } => {
            h.update(&[2, scalar_ty_tag(elem), lanes]);
        }
        AirGpuTy::Tensor { elem, shape, tile } => {
            h.update(&[3, scalar_ty_tag(elem), shape.rank]);
            for dim in shape.dims {
                h.update(&dim.to_le_bytes());
            }
            hash_tile(h, tile);
        }
        AirGpuTy::State => {
            h.update(&[4]);
        }
        AirGpuTy::Ptr { elem, space } => {
            let space = match space {
                AddrSpace::Global => 0,
                AddrSpace::Shared => 1,
                AddrSpace::Private => 2,
                AddrSpace::Constant => 3,
                AddrSpace::Uniform => 4,
            };
            h.update(&[5, scalar_ty_tag(elem), space]);
        }
        AirGpuTy::Tuple { fields } => {
            h.update(&[6]);
            hash_range(h, fields);
        }
        AirGpuTy::Stream { elem, len } => {
            h.update(&[7, scalar_ty_tag(elem)]).update(&len.to_le_bytes());
        }
        AirGpuTy::ZippedStream { lhs, rhs, len } => {
            h.update(&[8, scalar_ty_tag(lhs), scalar_ty_tag(rhs)]).update(&len.to_le_bytes());
        }
        AirGpuTy::Tile { elem, rows, cols } => {
            h.update(&[9, scalar_ty_tag(elem)])
                .update(&rows.to_le_bytes())
                .update(&cols.to_le_bytes());
        }
    }
}

/// Recorded linear `Signal` entry during Cypress [`crate::gpu::EventArray`] verification.
#[derive(Clone, Copy)]
struct SignalEntry {
    event: EventId,
    producer_node: NodeId,
    region: RegionId,
    awaited: bool,
}

// Count and fill the same set of edges, retaining any failure from the operand callback.
fn visit_edges(
    module: &AirGpuModule,
    node_region: &[u32],
    events: &[(u32, u32)],
    mut visit: impl FnMut(usize, u32) -> Option<()>,
) -> Option<()> {
    for (index, &region) in node_region.iter().enumerate() {
        if region == u32::MAX {
            continue;
        }
        let kind = *module.node_kinds().get(index)?;
        let Ok(target) = u32::try_from(index) else { return None };
        let mut status = Some(());
        module.for_each_node_val(kind, |val| {
            if let Some(&ValDef::NodeOutput { node, .. }) = module.val_defs().get(val.index()) {
                let source = node.index();
                if source != index && node_region.get(source) == Some(&region) {
                    status = status.and_then(|()| visit(source, target));
                }
            }
        });
        status?;
    }
    for &(source, target) in events {
        visit(u32_to_usize(source), target)?;
    }
    Some(())
}

/// Verifies Cypress compile-time erased linear [`crate::gpu::EventArray`] invariants:
/// 1. Every `Signal` and `Wait` targets an in-bounds, reachable RVSDG node.
/// 2. Every `Signal` declares a unique `EventId` and has at least one matching `Wait`.
/// 3. Every `Wait` refers to a declared `Signal` in the exact same region scope.
/// 4. The combined RVSDG dataflow + `EventArray` dependency graph is strictly acyclic (Kahn's DAG).
fn verify_events(
    module: &AirGpuModule,
    node_region: &[u32],
) -> Result<(), GpuAirVerifyError> using alloc: Alloc<'_> {
    // Reject the reserved count even for a table supplied with no operations.
    if module.events.event_count() == u32::MAX {
        return Err(GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR event count is reserved",
        });
    }
    let ops = module.events.as_slice();
    if ops.is_empty() {
        return Ok(());
    }
    let n_count = module.node_count();

    // Pass 1: collect all Signal declarations and check producer node scope.
    let mut signals = LinearGuard::new(CompactVec::<SignalEntry>::new(), |v| v.drop_with(alloc));
    for &op in ops {
        if let EventOp::Signal { event, producer_node, .. } = op {
            let p_idx = producer_node.index();
            let p_reg = node_region.get(p_idx).copied().unwrap_or(u32::MAX);
            if p_idx >= n_count || p_reg == u32::MAX {
                return Err(GpuAirVerifyError::InvalidEventNode { event, node: producer_node });
            }
            signals.try_push(
                SignalEntry { event, producer_node, region: RegionId(p_reg), awaited: false },
            ).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
        }
    }

    // Sort by EventId for O(log S) Wait lookup and adjacent duplicate-Signal detection.
    signals.as_mut_slice().sort_unstable_by_key(|s| s.event.0);
    for (left, right) in signals.as_slice().iter().zip(signals.as_slice().iter().skip(1)) {
        if left.event == right.event {
            return Err(GpuAirVerifyError::DuplicateEventSignal { event: right.event });
        }
    }

    // Pass 2: verify every Wait references a declared Signal in the same region scope.
    let mut event_edges = LinearGuard::new(CompactVec::<(u32, u32)>::new(), |v| v.drop_with(alloc));
    for &op in ops {
        if let EventOp::Wait { event, consumer_node, .. } = op {
            let c_idx = consumer_node.index();
            let c_reg = node_region.get(c_idx).copied().unwrap_or(u32::MAX);
            if c_idx >= n_count || c_reg == u32::MAX {
                return Err(GpuAirVerifyError::InvalidEventNode { event, node: consumer_node });
            }
            let Ok(sig_idx) = signals.as_slice().binary_search_by_key(&event.0, |s| s.event.0)
            else {
                return Err(GpuAirVerifyError::UndeclaredEventWait { event, consumer_node });
            };
            let Some(sig) = signals.as_mut_slice().get_mut(sig_idx) else {
                return Err(GpuAirVerifyError::UndeclaredEventWait { event, consumer_node });
            };
            let consumer_region = RegionId(c_reg);
            if sig.region != consumer_region {
                return Err(GpuAirVerifyError::CrossRegionEvent {
                    event,
                    producer_region: sig.region,
                    consumer_region,
                });
            }
            if sig.producer_node == consumer_node {
                return Err(GpuAirVerifyError::EventDeadlockCycle {
                    region: consumer_region,
                    node: consumer_node,
                });
            }
            sig.awaited = true;
            event_edges.try_push((sig.producer_node.0, consumer_node.0))
                .map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
        }
    }

    // Pass 3: Cypress linear-token check — zero unawaited Signals permitted.
    for sig in signals.as_slice() {
        if !sig.awaited {
            return Err(GpuAirVerifyError::UnawaitedEventSignal {
                event: sig.event,
                producer_node: sig.producer_node,
            });
        }
    }

    // Pass 4: combined RVSDG dataflow + EventArray DAG check (CSR + Kahn topological sort).
    let mut out_deg = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    out_deg.try_resize(n_count, 0).map_err(GpuAirVerifyError::ScratchAllocation)?;
    let mut in_deg = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    in_deg.try_resize(n_count, 0).map_err(GpuAirVerifyError::ScratchAllocation)?;

    let invalid = GpuAirVerifyError::InvalidTypeOrTable {
        what: "GPU AIR event graph index or edge count exceeds its table",
    };
    let active_nodes = node_region.iter().filter(|&&r| r != u32::MAX).count();
    visit_edges(module, node_region, event_edges.as_slice(), |u, v| {
        let out = out_deg.as_mut_slice().get_mut(u)?;
        let input = in_deg.as_mut_slice().get_mut(u32_to_usize(v))?;
        *out = out.checked_add(1)?;
        *input = input.checked_add(1)?;
        Some(())
    }).ok_or(invalid)?;

    // Reuse the degree table for insertion cursors. After filling, each cursor is the
    // exclusive end of its own row, so there is no extra node-count sentinel slot.
    let mut out_off = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    out_off.try_resize(n_count, 0).map_err(GpuAirVerifyError::ScratchAllocation)?;
    let mut running = 0u32;
    for (slot, deg) in out_off.as_mut_slice().iter_mut().zip(out_deg.as_mut_slice().iter_mut()) {
        *slot = running;
        running = running.checked_add(*deg).ok_or(invalid)?;
        *deg = *slot;
    }
    let mut adj = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    adj.try_resize(u32_to_usize(running), 0).map_err(GpuAirVerifyError::ScratchAllocation)?;
    visit_edges(module, node_region, event_edges.as_slice(), |u, v| {
        let cursor = out_deg.as_mut_slice().get_mut(u)?;
        *adj.as_mut_slice().get_mut(u32_to_usize(*cursor))? = v;
        *cursor = cursor.checked_add(1)?;
        Some(())
    }).ok_or(invalid)?;

    let mut queue = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    for (v, (&v_reg, &deg)) in node_region.iter().zip(in_deg.as_slice().iter()).enumerate() {
        if v_reg != u32::MAX && deg == 0 {
            let Ok(node) = u32::try_from(v) else { return Err(invalid) };
            queue.try_push(node)
                .map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
        }
    }

    let mut visited = 0usize;
    while let Some(&u_raw) = queue.as_slice().get(visited) {
        let u = u32_to_usize(u_raw);
        visited = visited.checked_add(1).ok_or(invalid)?;
        let start = u32_to_usize(*out_off.as_slice().get(u).ok_or(invalid)?);
        let end = u32_to_usize(*out_deg.as_slice().get(u).ok_or(invalid)?);
        for &v_raw in adj.as_slice().get(start..end).ok_or(invalid)? {
            let slot = in_deg.as_mut_slice().get_mut(u32_to_usize(v_raw)).ok_or(invalid)?;
            *slot = slot.checked_sub(1).ok_or(invalid)?;
            if *slot == 0 {
                queue.try_push(v_raw).map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
            }
        }
    }

    if visited < active_nodes {
        for (v, (&v_reg, &deg)) in node_region.iter().zip(in_deg.as_slice().iter()).enumerate() {
            if v_reg != u32::MAX && deg > 0 {
                return Err(GpuAirVerifyError::EventDeadlockCycle {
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
                UnaryOp::Cast(s) => 16u8.strict_add(scalar_ty_tag(s)),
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
        NodeKind::AtomicAddU32 { buf, idx, val, state } => {
            h.update(&[28]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&val.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::AtomicMinU32 { buf, idx, val, state } => {
            h.update(&[29]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&val.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::AtomicAddU64 { buf, idx, val, state } => {
            h.update(&[30]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&val.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::AtomicMinU64 { buf, idx, val, state } => {
            h.update(&[31]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&val.0.to_le_bytes());
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::AtomicCasU32 { buf, idx, expected, desired, state } => {
            h.update(&[32]);
            h.update(&buf.0.to_le_bytes());
            h.update(&idx.0.to_le_bytes());
            h.update(&expected.0.to_le_bytes());
            h.update(&desired.0.to_le_bytes());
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
        NodeKind::Barrier { state, scope } => {
            h.update(&[12]);
            h.update(&[match scope {
                BarrierScope::Subgroup => 0,
                BarrierScope::Workgroup => 1,
            }]);
            h.update(&state.0.to_le_bytes());
        }
        NodeKind::If { cond, inputs, then_region, else_region } => {
            h.update(&[13]);
            hash_range(h, inputs);
            h.update(&cond.0.to_le_bytes());
            h.update(&then_region.0.to_le_bytes());
            h.update(&else_region.0.to_le_bytes());
        }
        NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
            h.update(&[14]);
            hash_range(h, inputs);
            h.update(&scrutinee.0.to_le_bytes());
            hash_range(h, arms);
            h.update(&default_region.0.to_le_bytes());
        }
        NodeKind::For { start, end, step, init_vals, body_region, unroll_hint } => {
            h.update(&[15, unroll_hint]);
            hash_range(h, init_vals);
            h.update(&start.0.to_le_bytes());
            h.update(&end.0.to_le_bytes());
            h.update(&step.0.to_le_bytes());
            h.update(&body_region.0.to_le_bytes());
        }
        NodeKind::While { init_vals, cond_region, body_region } => {
            h.update(&[16]);
            hash_range(h, init_vals);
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
            h.update(&[21, op.tag()]);
            h.update(&input.0.to_le_bytes());
            h.update(&init.0.to_le_bytes());
        }
        NodeKind::Scan { input, op, init, out_buf, inclusive } => {
            h.update(&[22, op.tag(), u8::from(inclusive)]);
            h.update(&input.0.to_le_bytes());
            h.update(&init.0.to_le_bytes());
            h.update(&out_buf.0.to_le_bytes());
        }
        NodeKind::Tile { input, tile_m, tile_n, tile_k, body_region, cute_tile } => {
            h.update(&[23]);
            h.update(&input.0.to_le_bytes());
            h.update(&tile_m.to_le_bytes());
            h.update(&tile_n.to_le_bytes());
            h.update(&tile_k.to_le_bytes());
            h.update(&body_region.0.to_le_bytes());
            hash_tile(h, cute_tile);
        }
        NodeKind::MatMulTile {
            lhs,
            rhs,
            m,
            n,
            k,
            transpose_rhs,
            tile_m,
            tile_n,
            tile_k,
            cute_tile,
        } => {
            h.update(&[26, u8::from(transpose_rhs)]);
            for value in [lhs.0, rhs.0, m, n, k] {
                h.update(&value.to_le_bytes());
            }
            for value in [tile_m, tile_n, tile_k] {
                h.update(&value.to_le_bytes());
            }
            hash_tile(h, cute_tile);
        }
        NodeKind::AttentionTile {
            q,
            k,
            v,
            seq_len,
            head_dim,
            causal,
            tile_k,
            scale_bits,
            cute_tile,
        } => {
            h.update(&[27, u8::from(causal)]);
            for value in [q.0, k.0, v.0, seq_len, head_dim, tile_k, scale_bits] {
                h.update(&value.to_le_bytes());
            }
            hash_tile(h, cute_tile);
        }
        NodeKind::FusedPipeline { source_buf, rhs_buf, len, elem, state, stages, sink } => {
            h.update(&[24, scalar_ty_tag(elem)]);
            h.update(&source_buf.0.to_le_bytes());
            h.update(&rhs_buf.map_or(u32::MAX, |v| v.0).to_le_bytes());
            h.update(&len.to_le_bytes());
            h.update(&state.0.to_le_bytes());
            hash_range(h, stages);
            match sink {
                FusedSink::Reduce { op, init } => {
                    h.update(&[0, op.tag()]);
                    h.update(&init.0.to_le_bytes());
                }
                FusedSink::Scan { op, init, out_buf, inclusive } => {
                    h.update(&[1, op.tag(), u8::from(inclusive)]);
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
// GPU AIR GPU Safety Verification & Deterministic BLAKE3 Certificate
// =================================================================================================

/// Policy governing GPU kernel safety verification over a verified RVSDG [`AirGpuModule`].
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
pub struct GpuSafetyPolicy {
    /// Maximum static iteration count classified as statically bounded (exempt from loop fuel).
    pub max_static_iters: u64,
    /// Per-thread fuel budget for dynamically bounded `For`/`While` loops.
    pub loop_fuel: u32,
    /// Maximum permitted workgroup-shared memory footprint in bytes.
    pub max_shared_bytes: u32,
    /// Rejects f64 and non-Pod buffer elements while allowing boolean SSA predicates.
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

/// Deterministic BLAKE3-digested GPU safety certificate for one GPU AIR function.
#[cfg_attr(not(blaze), derive(Copy, Clone, Debug, PartialEq, Eq))]
pub struct AirGpuSafetyCert {
    pub digest: [u8; 32],
    pub uniform_barriers: u32,
    pub statically_bounded_loops: u32,
    pub fuel_instrumented_loops: u32,
    pub checked_memory_ops: u32,
    pub shared_memory_bytes: u32,
    /// Certified per-thread budget when the kernel requires loop instrumentation.
    pub loop_fuel: Option<u32>,
}

/// Rule-74 unforgeable proof token witnessing that function `func_idx` of a [`VerifiedGpuAir`]
/// module satisfies [`GpuSafetyPolicy`].
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VerifiedSafeGpuAir {
    verified: VerifiedGpuAir,
    func_idx: u32,
    cert: AirGpuSafetyCert,
}

impl VerifiedSafeGpuAir {
    /// Checks that the module still has the identity certified by this proof.
    pub fn matches_module(&self, module: &AirGpuModule) -> bool {
        self.verified.matches_module(module)
    }
    /// Returns the deterministic GPU safety certificate.
    #[inline]
    pub const fn cert(&self) -> &AirGpuSafetyCert {
        &self.cert
    }

    /// Returns the underlying RVSDG module proof token.
    #[inline]
    pub const fn verified(&self) -> &VerifiedGpuAir {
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
/// mints a [`VerifiedSafeGpuAir`] proof token.
pub fn verify_safe_gpu_air(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    policy: GpuSafetyPolicy,
) -> Result<VerifiedSafeGpuAir, GpuAirVerifyError> using alloc: Alloc<'_> {
    if !verified.matches_module(module) {
        return Err(GpuAirVerifyError::ProofMismatch);
    }
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(GpuAirVerifyError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };

    let mut uniform_barriers = 0u32;
    let mut statically_bounded_loops = 0u32;
    let mut fuel_instrumented_loops = 0u32;
    // Each node contributes at most three memory operations and node IDs are u32.
    let mut checked_memory_ops = 0u64;
    let mut shared_memory_bytes = 0u32;

    // Lay out root arrays in declaration order before charging tile scratch.
    for &p in module.region_params(func.root_region) {
        if let Some(AirGpuTy::Ptr { space: AddrSpace::Shared, elem }) = module.val_ty(p) {
            let tile = module.shared_tile(p).ok_or(GpuAirVerifyError::InvalidTypeOrTable {
                what: "GPU AIR shared pointer requires an explicit allocation",
            })?;
            add_shared_bytes(
                &mut shared_memory_bytes,
                u64::from(tile.shared_bytes),
                elem.byte_width(),
                policy.max_shared_bytes,
            )?;
        }
        if let Some(AirGpuTy::Tensor { tile: Some(tile), elem, .. }) = module.val_ty(p) {
            add_shared_bytes(
                &mut shared_memory_bytes,
                u64::from(tile.shared_bytes),
                elem.byte_width(),
                policy.max_shared_bytes,
            )?;
        }
    }

    let mut stack = LinearGuard::new(CompactVec::<SafeGpuFrame>::new(), |v| v.drop_with(alloc));
    push_safe_frame(&mut stack, func.root_region, Uniformity::Uniform, module, policy)?;

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let ctrl_u = top.ctrl_uniformity;
        let nodes = module.region_nodes(rid);

        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node = top.next_node.strict_add(1);

            if policy.require_pod {
                let numeric = module.node_policies().get(nid.index())
                    .ok_or(GpuAirVerifyError::InvalidNode { node: nid })?;
                if numeric.accum == ScalarTy::F64 {
                    return Err(GpuAirVerifyError::TypeMismatch {
                        region: rid,
                        node: Some(nid),
                        what: "GPU AIR portable GPU policy rejects f64 accumulators",
                    });
                }
                for &ov in module.node_outputs(nid) {
                    check_val_pod(module, rid, ov)?;
                }
            }

            let kind = *module.node_kinds().get(nid.index())
                .ok_or(GpuAirVerifyError::InvalidNode { node: nid })?;
            match kind {
                NodeKind::Barrier { .. } => {
                    if ctrl_u != Uniformity::Uniform {
                        return Err(GpuAirVerifyError::NonUniformBarrier {
                            region: rid,
                            node: nid,
                        });
                    }
                    uniform_barriers = uniform_barriers.saturating_add(1);
                }

                NodeKind::Load { .. }
                | NodeKind::Store { .. }
                | NodeKind::AtomicAddU32 { .. }
                | NodeKind::AtomicMinU32 { .. }
                | NodeKind::AtomicAddU64 { .. }
                | NodeKind::AtomicMinU64 { .. }
                | NodeKind::AtomicCasU32 { .. }
                | NodeKind::SoaField { .. } => {
                    checked_memory_ops = checked_memory_ops.strict_add(1);
                }

                NodeKind::If { cond, then_region, else_region, .. } => {
                    let cond_u = module.val_uniformity(cond).unwrap_or(Uniformity::Divergent);
                    let branch_u = ctrl_u.join(cond_u);
                    push_safe_frame(&mut stack, else_region, branch_u, module, policy)?;
                    push_safe_frame(&mut stack, then_region, branch_u, module, policy)?;
                }

                NodeKind::Switch { scrutinee, arms, default_region, .. } => {
                    let sc_u = module.val_uniformity(scrutinee).unwrap_or(Uniformity::Divergent);
                    let arm_u = ctrl_u.join(sc_u);
                    push_safe_frame(&mut stack, default_region, arm_u, module, policy)?;
                    for &arm in module.switch_arm_slice(arms).iter().rev() {
                        push_safe_frame(&mut stack, arm.region, arm_u, module, policy)?;
                    }
                }

                NodeKind::For { start, end, step, body_region, .. } => {
                    if static_for_trip_count(module, start, end, step)
                        .is_some_and(|iters| iters <= policy.max_static_iters)
                    {
                        statically_bounded_loops = statically_bounded_loops.saturating_add(1);
                    } else {
                        fuel_instrumented_loops = fuel_instrumented_loops.saturating_add(1);
                    }
                    let loop_u = ctrl_u
                        .join(module.val_uniformity(start).unwrap_or(Uniformity::Divergent))
                        .join(module.val_uniformity(end).unwrap_or(Uniformity::Divergent))
                        .join(module.val_uniformity(step).unwrap_or(Uniformity::Divergent));
                    push_safe_frame(&mut stack, body_region, loop_u, module, policy)?;
                }

                NodeKind::While { cond_region, body_region, .. } => {
                    fuel_instrumented_loops = fuel_instrumented_loops.saturating_add(1);
                    let cond_u = module
                        .region_results(cond_region)
                        .first()
                        .and_then(|&v| module.val_uniformity(v))
                        .unwrap_or(Uniformity::Divergent);
                    let loop_u = ctrl_u.join(cond_u);
                    push_safe_frame(&mut stack, body_region, loop_u, module, policy)?;
                    push_safe_frame(&mut stack, cond_region, loop_u, module, policy)?;
                }

                NodeKind::Tile { input, tile_m, tile_n, body_region, cute_tile, .. } => {
                    let elem_bytes =
                        module.val_ty(input).and_then(type_elem).map_or(0, ScalarTy::byte_width);
                    let tile_bytes = if let Some(tile) = cute_tile {
                        u64::from(tile.shared_bytes)
                    } else {
                        tile_storage_bytes(
                            u64::from(tile_m), u32::from(tile_n), u64::from(elem_bytes), policy.max_shared_bytes,
                        )?
                    };
                    let (size, align) = tile_layout(module, nid, tile_bytes, elem_bytes);
                    add_shared_bytes(
                        &mut shared_memory_bytes,
                        size,
                        align,
                        policy.max_shared_bytes,
                    )?;
                    push_safe_frame(&mut stack, body_region, ctrl_u, module, policy)?;
                }

                NodeKind::MatMulTile { lhs, tile_m, tile_n, tile_k, cute_tile, .. } => {
                    let elem_bytes =
                        module.val_ty(lhs).and_then(type_elem).map_or(0, ScalarTy::byte_width);
                    let bytes = if let Some(tile) = cute_tile {
                        u64::from(tile.shared_bytes)
                    } else {
                        tile_storage_bytes(
                            u64::from(tile_m).strict_add(u64::from(tile_n)), u32::from(tile_k), u64::from(elem_bytes),
                            policy.max_shared_bytes,
                        )?
                    };
                    let (size, align) = tile_layout(module, nid, bytes, elem_bytes);
                    add_shared_bytes(
                        &mut shared_memory_bytes,
                        size,
                        align,
                        policy.max_shared_bytes,
                    )?;
                }

                NodeKind::AttentionTile { q, head_dim, tile_k, cute_tile, .. } => {
                    let elem_bytes =
                        module.val_ty(q).and_then(type_elem).map_or(0, ScalarTy::byte_width);
                    let bytes = if let Some(tile) = cute_tile {
                        u64::from(tile.shared_bytes)
                    } else {
                        tile_storage_bytes(
                            u64::from(head_dim), tile_k, u64::from(elem_bytes).strict_mul(2),
                            policy.max_shared_bytes,
                        )?
                    };
                    let (size, align) = tile_layout(module, nid, bytes, elem_bytes);
                    add_shared_bytes(
                        &mut shared_memory_bytes,
                        size,
                        align,
                        policy.max_shared_bytes,
                    )?;
                }

                NodeKind::FusedPipeline { rhs_buf, len, stages, sink, .. } => {
                    if u64::from(len) <= policy.max_static_iters {
                        statically_bounded_loops = statically_bounded_loops.saturating_add(1);
                    } else {
                        fuel_instrumented_loops = fuel_instrumented_loops.saturating_add(1);
                    }
                    // Each fused pipeline performs a checked load on `source_buf` (plus `rhs_buf`
                    // if zipped, plus a checked store for `Scan`/`Store` sinks).
                    checked_memory_ops = checked_memory_ops.strict_add(1);
                    if rhs_buf.is_some() {
                        checked_memory_ops = checked_memory_ops.strict_add(1);
                    }
                    if matches!(sink, FusedSink::Scan { .. } | FusedSink::Store { .. }) {
                        checked_memory_ops = checked_memory_ops.strict_add(1);
                    }
                    for &stage in module.fused_stage_slice(stages).iter().rev() {
                        let sr = match stage {
                            FusedStage::Map { region }
                            | FusedStage::ZipMap { region }
                            | FusedStage::Filter { region } => region,
                        };
                        push_safe_frame(&mut stack, sr, ctrl_u, module, policy)?;
                    }
                }

                NodeKind::Map { body_region, .. } => {
                    push_safe_frame(&mut stack, body_region, ctrl_u, module, policy)?;
                }
                NodeKind::Filter { pred_region, .. } => {
                    push_safe_frame(&mut stack, pred_region, ctrl_u, module, policy)?;
                }

                NodeKind::ConstI32(_)
                | NodeKind::ConstU32(_)
                | NodeKind::ConstI64(_)
                | NodeKind::ConstF32(_)
                | NodeKind::ConstBool(_)
                | NodeKind::Unary { .. }
                | NodeKind::Binary { .. }
                | NodeKind::Select { .. }
                | NodeKind::GpuThreadId { .. }
                | NodeKind::GpuBuiltin { .. }
                | NodeKind::Source { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. } => {}
            }
        } else {
            stack.pop();
        }
    }

    if fuel_instrumented_loops > 0 && policy.loop_fuel == 0 {
        return Err(GpuAirVerifyError::ZeroLoopFuel);
    }

    let Ok(checked_memory_ops) = u32::try_from(checked_memory_ops) else {
        return Err(GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR memory operation count exceeds certificate width",
        });
    };
    let func_idx_u32 = usize_to_u32_sat(func_idx);
    let mut h = Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(b"blaze.air.gpu.safe.cert.v1");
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

    Ok(VerifiedSafeGpuAir {
        verified: *verified,
        func_idx: func_idx_u32,
        cert: AirGpuSafetyCert {
            digest,
            uniform_barriers,
            statically_bounded_loops,
            fuel_instrumented_loops,
            checked_memory_ops,
            shared_memory_bytes,
            loop_fuel: (fuel_instrumented_loops != 0).then_some(policy.loop_fuel),
        },
    })
}

pub(crate) fn add_shared_bytes(
    total: &mut u32,
    bytes: u64,
    alignment: u32,
    limit: u32,
) -> Result<(), GpuAirVerifyError> {
    if !alignment.is_power_of_two() {
        return Err(GpuAirVerifyError::InvalidTypeOrTable {
            what: "GPU AIR shared allocation requires power-of-two scalar alignment",
        });
    }
    // Round the starting offset in u64 so padding cannot wrap a u32 certificate.
    let mask = u64::from(alignment.strict_sub(1));
    let offset = u64::from(*total).strict_add(mask) & !mask;
    let sum = offset
        .checked_add(bytes)
        .ok_or(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes: u32::MAX, limit })?;
    let Ok(sum) = u32::try_from(sum) else {
        return Err(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes: u32::MAX, limit });
    };
    if sum > limit {
        return Err(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes: sum, limit });
    }
    *total = sum;
    Ok(())
}

fn tile_storage_bytes(rows: u64, cols: u32, stride: u64, limit: u32) -> Result<u64, GpuAirVerifyError> {
    rows.checked_mul(u64::from(cols))
        .and_then(|n| n.checked_mul(stride))
        .ok_or(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes: u32::MAX, limit })
}

/// A reused tile must satisfy both input and output alignment, even when a
/// narrower input occupies more bytes than its wider accumulator.
fn tile_layout(module: &AirGpuModule, node: NodeId, bytes: u64, alignment: u32) -> (u64, u32) {
    module
        .node_outputs(node)
        .iter()
        .filter_map(|&val| match module.val_ty(val) {
            Some(AirGpuTy::Tensor { tile: Some(tile), elem, .. }) => {
                Some((u64::from(tile.shared_bytes), elem.byte_width()))
            }
            Some(
                AirGpuTy::Unit
                | AirGpuTy::Scalar(_)
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { tile: None, .. }
                | AirGpuTy::State
                | AirGpuTy::Ptr { .. }
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. },
            )
            | None => None,
        })
        .fold((bytes, alignment), |(size, align), (out_size, out_align)| {
            (size.max(out_size), align.max(out_align))
        })
}

fn push_safe_frame(
    stack: &mut CompactVec<SafeGpuFrame>,
    region: RegionId,
    ctrl_uniformity: Uniformity,
    module: &AirGpuModule,
    policy: GpuSafetyPolicy,
) -> Result<(), GpuAirVerifyError> using alloc: Alloc<'_> {
    if stack.len() >= MAX_REGION_DEPTH {
        return Err(GpuAirVerifyError::NestingTooDeep { limit: MAX_REGION_DEPTH });
    }
    if policy.require_pod {
        for &p in module.region_params(region) {
            check_val_pod(module, region, p)?;
        }
    }
    stack
        .try_push(SafeGpuFrame { region, next_node: 0, ctrl_uniformity })
        .map_err(|r| GpuAirVerifyError::ScratchAllocation(r.why))?;
    Ok(())
}

fn check_val_pod(
    module: &AirGpuModule,
    region: RegionId,
    val: ValId,
) -> Result<(), GpuAirVerifyError> using alloc: Alloc<'_> {
    let mut ty = module.val_ty(val).ok_or(GpuAirVerifyError::OutOfScopeValue { region, val })?;
    let mut seen = LinearGuard::new(CompactVec::<bool>::new(), |v| v.drop_with(alloc));
    if matches!(ty, AirGpuTy::Tuple { .. }) {
        seen.try_resize(module.type_pool.len(), false).map_err(GpuAirVerifyError::ScratchAllocation)?;
    }
    let mut stack = [RangeU32::EMPTY; MAX_REGION_DEPTH];
    let mut depth = 0usize;
    loop {
        if let AirGpuTy::Ptr { elem, .. } | AirGpuTy::Tensor { elem, .. } = ty {
            if !elem.is_pod_gpu() {
                return Err(GpuAirVerifyError::NonPodGpuType { region, val, ty: elem });
            }
        }
        if type_elem(ty) == Some(ScalarTy::F64)
            || matches!(
                ty,
                AirGpuTy::ZippedStream { lhs: ScalarTy::F64, .. }
                    | AirGpuTy::ZippedStream { rhs: ScalarTy::F64, .. }
            )
        {
            return Err(GpuAirVerifyError::NonPodGpuType { region, val, ty: ScalarTy::F64 });
        }
        if let AirGpuTy::Tuple { fields } = ty {
            checked_range(fields, module.type_pool.len())?;
            *stack.get_mut(depth).ok_or(GpuAirVerifyError::NestingTooDeep {
                limit: MAX_REGION_DEPTH,
            })? = fields;
            depth = depth.strict_add(1);
        }
        loop {
            let Some(top) = depth.checked_sub(1) else {
                return Ok(());
            };
            let range = stack.get_mut(top).ok_or(GpuAirVerifyError::NestingTooDeep {
                limit: MAX_REGION_DEPTH,
            })?;
            if range.len == 0 {
                depth = top;
                continue;
            }
            let invalid = GpuAirVerifyError::InvalidTypeOrTable {
                what: "GPU AIR invalid tuple field in Pod verification",
            };
            let index = u32_to_usize(range.start);
            range.start = range.start.checked_add(1).ok_or(invalid)?;
            range.len = range.len.checked_sub(1).ok_or(invalid)?;
            let mark = seen.as_mut_slice().get_mut(index).ok_or(invalid)?;
            if *mark {
                continue;
            }
            *mark = true;
            ty = *module.type_pool.as_slice().get(index).ok_or(invalid)?;
            break;
        }
    }
}

fn const_int_val(module: &AirGpuModule, v: ValId) -> Option<i128> {
    let ValDef::NodeOutput { node, output: 0 } = *module.val_defs().get(v.index())? else {
        return None;
    };
    match module.node_kind(node)? {
        NodeKind::ConstU32(x) => Some(i128::from(x)),
        NodeKind::ConstI32(x) => Some(i128::from(x)),
        NodeKind::ConstI64(x) => Some(i128::from(x)),
        NodeKind::ConstF32(_)
        | NodeKind::ConstBool(_)
        | NodeKind::Unary { .. }
        | NodeKind::Binary { .. }
        | NodeKind::Select { .. }
        | NodeKind::Load { .. }
        | NodeKind::Store { .. }
        | NodeKind::AtomicAddU32 { .. }
        | NodeKind::AtomicMinU32 { .. }
        | NodeKind::AtomicAddU64 { .. }
        | NodeKind::AtomicMinU64 { .. }
        | NodeKind::AtomicCasU32 { .. }
        | NodeKind::SoaField { .. }
        | NodeKind::GpuThreadId { .. }
        | NodeKind::GpuBuiltin { .. }
        | NodeKind::Barrier { .. }
        | NodeKind::If { .. }
        | NodeKind::Switch { .. }
        | NodeKind::For { .. }
        | NodeKind::While { .. }
        | NodeKind::Source { .. }
        | NodeKind::Map { .. }
        | NodeKind::Filter { .. }
        | NodeKind::Zip { .. }
        | NodeKind::Reduce { .. }
        | NodeKind::Scan { .. }
        | NodeKind::Tile { .. }
        | NodeKind::MatMulTile { .. }
        | NodeKind::AttentionTile { .. }
        | NodeKind::FusedPipeline { .. } => None,
    }
}

fn static_for_trip_count(
    module: &AirGpuModule,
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
    let span = e.checked_sub(s)?;
    let iters = span.checked_add(st.checked_sub(1)?)?.checked_div(st)?;
    let max = match module.val_ty(start)?.scalar()? {
        ScalarTy::I32 => i128::from(i32::MAX),
        ScalarTy::U32 => i128::from(u32::MAX),
        ScalarTy::I64 => i128::from(i64::MAX),
        ScalarTy::Bool
        | ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::U64
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16
        | ScalarTy::F32
        | ScalarTy::F64 => return None,
    };
    // Every lowering increments once more before rechecking the loop condition.
    if s.checked_add(iters.checked_mul(st)?)? > max {
        return None;
    }
    let Ok(count) = u64::try_from(iters) else {
        return None;
    };
    Some(count)
}

#[cfg(test)]
#[test]
fn constant_tensor_load_checks_logical_extent() {
    use crate::gpu::{EffectMask, NumericPolicy};
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for index in [5, 6, u32::MAX] {
            let mut m = AirGpuModule::new();
            let u = Uniformity::Uniform;
            let pure = EffectMask::PURE;
            let read = EffectMask::READ_MEM;
            let tensor = AirGpuTy::Tensor {
                elem: ScalarTy::F32,
                shape: Shape::d2(2, 3),
                tile: None,
            };
            let root = m.create_region(
                RegionKind::FuncRoot, &[(tensor, u, pure), (AirGpuTy::State, u, pure)],
            );
            let buf = m.region_params(root)[0];
            let state = m.region_params(root)[1];
            let literal = m.push_node(
                NodeKind::ConstU32(index), pure, u, NumericPolicy::STRICT, &[(AirGpuTy::U32, u, pure)],
            );
            let idx = m.node_outputs(literal)[0];
            let load = m.push_node(
                NodeKind::Load { buf, idx, state }, read, u, NumericPolicy::STRICT,
                &[(AirGpuTy::F32, u, pure), (AirGpuTy::State, u, read)],
            );
            m.seal_region(root, &[literal, load], &[]);
            m.push_func("tensor_load", root, true, [1, 1, 1]);
            assert_eq!(verify_module(&m).is_ok(), index < 6);
            m.free();
        }
    }
    counting.assert_empty();
}

#[cfg(test)]
#[test]
fn constant_integer_division_rejects_zero_and_signed_overflow() {
    use crate::gpu::{EffectMask, NumericPolicy};
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for op in [BinaryOp::Div, BinaryOp::Rem] {
            for divisor in [0, -1, 1] {
                let mut m = AirGpuModule::new();
                let root = m.create_region(RegionKind::FuncRoot, &[]);
                let u = Uniformity::Uniform;
                let pure = EffectMask::PURE;
                let ports = [(AirGpuTy::I64, u, pure)];
                let a = m.push_node(NodeKind::ConstI64(i64::MIN), pure, u, NumericPolicy::STRICT, &ports);
                let b = m.push_node(NodeKind::ConstI64(divisor), pure, u, NumericPolicy::STRICT, &ports);
                let lhs = m.node_outputs(a)[0];
                let rhs = m.node_outputs(b)[0];
                let c = m.push_node(
                    NodeKind::Binary { op, lhs, rhs }, pure, u, NumericPolicy::STRICT, &ports,
                );
                m.seal_region(root, &[a, b, c], &[]);
                m.push_func("division", root, true, [1, 1, 1]);
                assert_eq!(verify_module(&m).is_ok(), divisor == 1);
                m.free();
            }
        }
    }
    counting.assert_empty();
}

#[cfg(test)]
#[test]
fn shared_budget_includes_padding_before_each_allocation() {
    let mut total = 4;
    assert!(matches!(
        add_shared_bytes(&mut total, 8, 8, 15),
        Err(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes: 16, limit: 15 })
    ));
    assert_eq!(total, 4);
    assert!(add_shared_bytes(&mut total, 8, 8, 16).is_ok());
    assert_eq!(total, 16);
    assert!(add_shared_bytes(&mut total, 1, 3, 32).is_err());
    total = u32::MAX;
    assert!(add_shared_bytes(&mut total, 8, 8, u32::MAX).is_err());
    assert_eq!(total, u32::MAX);
}

#[cfg(test)]
#[test]
fn switch_cases_are_unique_at_selector_width() {
    use crate::gpu::{EffectMask, NumericPolicy, SwitchArm};
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        for ty in [AirGpuTy::I32, AirGpuTy::I64] {
            let mut m = AirGpuModule::new();
            let uniform = Uniformity::Uniform;
            let pure = EffectMask::PURE;
            let root = m.create_region(RegionKind::FuncRoot, &[(ty, uniform, pure)]);
            let first = m.create_region(RegionKind::SwitchArm, &[]);
            let second = m.create_region(RegionKind::SwitchArm, &[]);
            let default_region = m.create_region(RegionKind::SwitchArm, &[]);
            for region in [first, second, default_region] {
                m.seal_region(region, &[], &[]);
            }
            let arms = m.push_switch_arms(&[
                SwitchArm { value: u64::MAX, region: first },
                SwitchArm { value: u64::from(u32::MAX), region: second },
            ]);
            let scrutinee = m.region_params(root)[0];
            let switch = m.push_node(
                NodeKind::Switch { scrutinee, inputs: RangeU32::EMPTY, arms, default_region },
                pure, uniform, NumericPolicy::STRICT, &[],
            );
            m.seal_region(root, &[switch], &[]);
            m.push_func("cases", root, true, [1, 1, 1]);
            if ty == AirGpuTy::I32 {
                assert!(matches!(
                    verify_module(&m),
                    Err(GpuAirVerifyError::TypeMismatch {
                        what: "Duplicate Switch case at scrutinee width", ..
                    })
                ));
            } else {
                verify_module(&m).unwrap_or_else(|e| panic!("{}", e.describe()));
            }
            m.free();
        }
    }
    counting.assert_empty();
}
