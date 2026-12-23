//! Combines affine legality proofs with hardware verification of tile layouts.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_lir::polyhedral::{AffineBoundsProof, AffineIndependenceProof, PermutableBandProof};

use crate::layout::{BankConflict, ConflictFreeProof, CuteLayout, Swizzle};
use crate::schedule::{
    BoundKernel, LateConfig, LoopCursor, LoopNest, RewriteError, Schedule, ScheduleError,
    TargetModel, VerifiedSchedule, bind_config, verify_schedule,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolyhedralBridgeError {
    Schedule(ScheduleError),
    Rewrite(RewriteError),
    BankConflict(BankConflict),
    DepthMismatch { expected: u8, actual: u8 },
    AxisNotIndependent { axis: u8 },
    InvalidTileAxes { first: u8, second: u8, depth: u8 },
    BandNotPermutable { outer: u8, inner: u8 },
    TooManyBoundsProofs { max: u8, actual: usize },
    BoundsDepthMismatch { expected: u8, actual: u8 },
}

impl fmt::Display for PolyhedralBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Schedule(error) => write!(f, "schedule verification failed ({error:?})"),
            Self::Rewrite(error) => write!(f, "loop rewrite failed ({error:?})"),
            Self::BankConflict(conflict) => write!(
                f,
                "{}-way conflict on {:?} accesses at bank {}",
                conflict.worst_way, conflict.access_axis, conflict.bank,
            ),
            Self::DepthMismatch { expected, actual } => {
                write!(f, "independence proof depth {actual} differs from loop depth {expected}")
            }
            Self::AxisNotIndependent { axis } => {
                write!(f, "tile axis {axis} requires an independence proof")
            }
            Self::InvalidTileAxes { first, second, depth } => {
                write!(f, "tile axes {first} and {second} must be distinct and below depth {depth}")
            }
            Self::BandNotPermutable { outer, inner } => {
                write!(f, "loop band {outer} through {inner} requires a permutability proof")
            }
            Self::TooManyBoundsProofs { max, actual } => {
                write!(f, "received {actual} bounds proofs, with capacity {max}")
            }
            Self::BoundsDepthMismatch { expected, actual } => {
                write!(f, "bounds proof depth {actual} differs from tile proof depth {expected}")
            }
        }
    }
}

impl core::error::Error for PolyhedralBridgeError {}

/// Affine legality for the tiled axes. A permutable band may carry dependences.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TileProofKind {
    Independent(AffineIndependenceProof),
    Permutable(PermutableBandProof),
}

impl TileProofKind {
    fn depth(self) -> u8 {
        match self {
            Self::Independent(proof) => proof.depth(),
            Self::Permutable(proof) => proof.depth(),
        }
    }

    fn validate(self, [first, second]: [u8; 2]) -> Result<(), PolyhedralBridgeError> {
        let depth = self.depth();
        if first == second || first >= depth || second >= depth {
            return Err(PolyhedralBridgeError::InvalidTileAxes { first, second, depth });
        }
        match self {
            Self::Independent(proof) => {
                for axis in [first, second] {
                    if !proof.is_level_independent(axis) {
                        return Err(PolyhedralBridgeError::AxisNotIndependent { axis });
                    }
                }
                // Hoisting the inner tile can cross every intervening loop.
                for axis in first.min(second) + 1..first.max(second) {
                    if !proof.is_level_independent(axis) {
                        return Err(PolyhedralBridgeError::AxisNotIndependent { axis });
                    }
                }
            }
            Self::Permutable(proof) => {
                if !proof.covers(first, second) {
                    return Err(PolyhedralBridgeError::BandNotPermutable {
                        outer: first,
                        inner: second,
                    });
                }
            }
        }
        Ok(())
    }
}

const MAX_BOUNDS_PROOFS: u8 = 4;

/// A checked hardware schedule with affine legality and both operand bank proofs.
///
/// The affine tokens apply to the caller's modeled domain and accesses. The
/// caller must use this plan for that same computation and axis numbering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProvenTilePlan {
    verified_schedule: VerifiedSchedule,
    tile_a_layout: CuteLayout,
    tile_b_layout: CuteLayout,
    tile_a_conflict_free: ConflictFreeProof,
    tile_b_conflict_free: ConflictFreeProof,
    tile_proof: TileProofKind,
    tiled_axes: [u8; 2],
    swizzle: Swizzle,
    target: TargetModel,
    bounds_proofs: [Option<AffineBoundsProof>; crate::usize_from_u8(MAX_BOUNDS_PROOFS)],
    bounds_count: u8,
}

impl ProvenTilePlan {
    pub const fn verified_schedule(&self) -> VerifiedSchedule {
        self.verified_schedule
    }

    pub const fn tile_a_layout(&self) -> CuteLayout {
        self.tile_a_layout
    }

    pub const fn tile_b_layout(&self) -> CuteLayout {
        self.tile_b_layout
    }

    pub const fn tile_a_conflict_free(&self) -> ConflictFreeProof {
        self.tile_a_conflict_free
    }

    pub const fn tile_b_conflict_free(&self) -> ConflictFreeProof {
        self.tile_b_conflict_free
    }

    pub const fn tile_proof(&self) -> TileProofKind {
        self.tile_proof
    }

    pub const fn tiled_axes(&self) -> [u8; 2] {
        self.tiled_axes
    }

    pub const fn swizzle(&self) -> Swizzle {
        self.swizzle
    }

    pub const fn target(&self) -> TargetModel {
        self.target
    }

    pub const fn bounds_proofs(&self) -> &[Option<AffineBoundsProof>; crate::usize_from_u8(MAX_BOUNDS_PROOFS)] {
        &self.bounds_proofs
    }

    pub const fn bounds_count(&self) -> u8 {
        self.bounds_count
    }

    /// Searches tensor rewrites using this plan's verified target and tile metadata.
    pub fn superoptimize_mugraph(
        &self,
        graph: &crate::mugraph::MuGraph,
        budget: crate::mugraph::SuperoptBudget,
    ) -> Result<crate::mugraph::VerifiedMuGraph, crate::mugraph::MuGraphError>
    using alloc: blaze_own::Alloc<'_> {
        crate::mugraph::superoptimize_mugraph_with_tile(
            graph,
            &self.target,
            self.verified_schedule.schedule(),
            self.swizzle,
            budget,
        )
    }
}

/// Clears the dependence flag for every certified level of the modeled nest.
///
/// The caller supplies the proof for this nest's domain and accesses, using its current axis order.
pub fn apply_independence_proof_to_nest(
    nest: &mut LoopNest,
    proof: &AffineIndependenceProof,
) -> Result<(), PolyhedralBridgeError> {
    if nest.num_loops != proof.depth() {
        return Err(PolyhedralBridgeError::DepthMismatch {
            expected: nest.num_loops,
            actual: proof.depth(),
        });
    }
    let active = nest
        .loops
        .get_mut(..usize::from(nest.num_loops))
        .ok_or(PolyhedralBridgeError::Rewrite(RewriteError::TooManyLoops))?;
    if let Some((missing, _)) = (0..nest.num_loops).zip(active.iter()).find(|(_, slot)| slot.is_none()) {
        return Err(PolyhedralBridgeError::Rewrite(RewriteError::InvalidCursor(LoopCursor(
            missing,
        ))));
    }
    for (level, axis) in (0..nest.num_loops).zip(active.iter_mut().flatten()) {
        if proof.is_level_independent(level) {
            axis.carries_dep = false;
        }
    }
    Ok(())
}

fn schedule_error(error: ScheduleError) -> PolyhedralBridgeError {
    match error {
        ScheduleError::BankConflict(conflict) => PolyhedralBridgeError::BankConflict(conflict),
        ScheduleError::ZeroTileDim
        | ScheduleError::SharedMemExceeded { .. }
        | ScheduleError::AsyncCopyUnsupported
        | ScheduleError::WarpSpecializationUnsupported
        | ScheduleError::InvalidPipelineStages
        | ScheduleError::UnalignedToWarp
        | ScheduleError::ExceedsMaxThreads { .. }
        | ScheduleError::BufferTooSmall { .. } => PolyhedralBridgeError::Schedule(error),
    }
}

fn tile_plan(
    verified_schedule: VerifiedSchedule,
    target: &TargetModel,
    tile_proof: TileProofKind,
    tiled_axes: [u8; 2],
) -> Result<ProvenTilePlan, PolyhedralBridgeError> {
    let schedule = verified_schedule.schedule();
    let tile_a_layout = verified_schedule.tile_a_layout();
    let tile_b_layout = verified_schedule.tile_b_layout();
    // Swizzling can extend the backing span beyond the logical element count.
    let required = crate::u64_from_usize(tile_a_layout.span_elems())
        .saturating_add(crate::u64_from_usize(tile_b_layout.span_elems()))
        .saturating_mul(u64::from(schedule.elem_bytes))
        .saturating_mul(u64::from(schedule.pipeline_stages));
    if required > u64::from(target.shared_mem_bytes) {
        return Err(PolyhedralBridgeError::Schedule(ScheduleError::SharedMemExceeded {
            required,
            available: target.shared_mem_bytes,
        }));
    }
    let banks = target.bank_config();
    let tile_a_conflict_free = tile_a_layout
        .check_bank_conflicts(schedule.elem_bytes, banks)
        .map_err(PolyhedralBridgeError::BankConflict)?;
    let tile_b_conflict_free = tile_b_layout
        .check_bank_conflicts(schedule.elem_bytes, banks)
        .map_err(PolyhedralBridgeError::BankConflict)?;
    Ok(ProvenTilePlan {
        verified_schedule,
        tile_a_layout,
        tile_b_layout,
        tile_a_conflict_free,
        tile_b_conflict_free,
        tile_proof,
        tiled_axes,
        swizzle: schedule.swizzle,
        target: *target,
        bounds_proofs: [None; crate::usize_from_u8(MAX_BOUNDS_PROOFS)],
        bounds_count: 0,
    })
}

/// Verifies a hardware schedule for a band of independent levels, including both tiled axes.
pub fn prove_tiled_schedule(
    schedule: Schedule,
    target: &TargetModel,
    proof: AffineIndependenceProof,
    tiled_axes: [u8; 2],
) -> Result<ProvenTilePlan, PolyhedralBridgeError> {
    let tile_proof = TileProofKind::Independent(proof);
    tile_proof.validate(tiled_axes)?;
    let verified = verify_schedule(schedule, target).map_err(schedule_error)?;
    tile_plan(verified, target, tile_proof, tiled_axes)
}

/// Verifies a hardware schedule tiling the endpoints of the certified band.
pub fn prove_permutable_tiled_schedule(
    schedule: Schedule,
    target: &TargetModel,
    proof: PermutableBandProof,
) -> Result<ProvenTilePlan, PolyhedralBridgeError> {
    let tiled_axes = [proof.outer(), proof.inner()];
    let tile_proof = TileProofKind::Permutable(proof);
    tile_proof.validate(tiled_axes)?;
    let verified = verify_schedule(schedule, target).map_err(schedule_error)?;
    tile_plan(verified, target, tile_proof, tiled_axes)
}

/// Replaces the plan's bounds proofs with proofs for indices in the modeled domain.
pub fn attach_bounds_proofs(
    mut plan: ProvenTilePlan,
    bounds: &[AffineBoundsProof],
) -> Result<ProvenTilePlan, PolyhedralBridgeError> {
    if bounds.len() > usize::from(MAX_BOUNDS_PROOFS) {
        return Err(PolyhedralBridgeError::TooManyBoundsProofs {
            max: MAX_BOUNDS_PROOFS,
            actual: bounds.len(),
        });
    }
    let expected = plan.tile_proof.depth();
    plan.bounds_proofs.fill(None);
    plan.bounds_count = 0;
    for (slot, &proof) in plan.bounds_proofs.iter_mut().zip(bounds) {
        if proof.depth() != expected {
            return Err(PolyhedralBridgeError::BoundsDepthMismatch {
                expected,
                actual: proof.depth(),
            });
        }
        *slot = Some(proof);
        plan.bounds_count += 1;
    }
    Ok(plan)
}

/// Applies the modeled independence facts and binds a checked hardware configuration.
pub fn bind_proven_tile_nest(
    nest: &mut LoopNest,
    proof: &AffineIndependenceProof,
    target: &TargetModel,
    schedule: Schedule,
    tiled_axes: [u8; 2],
) -> Result<(ProvenTilePlan, BoundKernel), PolyhedralBridgeError> {
    let mut updated = *nest;
    apply_independence_proof_to_nest(&mut updated, proof)?;
    if usize::from(updated.num_buffers) > updated.buffers.len() {
        return Err(PolyhedralBridgeError::Rewrite(RewriteError::TooManyBuffers));
    }
    let tile_proof = TileProofKind::Independent(*proof);
    tile_proof.validate(tiled_axes)?;
    let bound = bind_config(&updated, LateConfig::from_schedule(schedule), target)
        .map_err(schedule_error)?;
    let plan = tile_plan(bound.verified(), target, tile_proof, tiled_axes)?;
    *nest = updated;
    Ok((plan, bound))
}
#[cfg(test)]
mod tests {
    use super::{
        PolyhedralBridgeError, TileProofKind, attach_bounds_proofs, bind_proven_tile_nest,
        prove_permutable_tiled_schedule, prove_tiled_schedule,
    };
    use alloc::boxed::Box;
    use crate::layout::{CuteLayout, Swizzle};
    use crate::schedule::{LoopAxis, LoopCursor, LoopNest, OptGoal, Schedule, ScheduleError, TargetModel};
    use blaze_lir::polyhedral::{
        AffineAccess, AffineExpr, LoopDomain, PolyhedralError, prove_bounds_in_range,
        prove_level_independence, prove_loop_independence, prove_permutable_band,
    };

    fn rectangular_domain(depth: u8, extent: i64) -> Result<LoopDomain, PolyhedralError> {
        let mut domain = LoopDomain::new(depth, 0)?;
        for axis in 0..usize::from(depth) {
            domain.add_rect_bound(axis, 0, extent)?;
        }
        Ok(domain)
    }

    fn schedule(swizzle: Swizzle) -> Schedule {
        Schedule {
            tile_m: 32,
            tile_n: 32,
            tile_k: 32,
            elem_bytes: 4,
            pipeline_stages: 1,
            async_copy: false,
            producer_warpgroups: 0,
            consumer_warpgroups: 1,
            vector_width: 1,
            swizzle,
            goal: OptGoal::MaxThroughput,
        }
    }

    #[test]
    fn proven_plan_fuses_attention_with_its_tile_and_swizzle() -> Result<(), Box<dyn core::error::Error>> {
        use crate::mugraph::{MemLevel, MuGraph, MuOp, SuperoptBudget, TensorShape};
        use blaze_own::{DropWith, LinearGuard};

        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        let domain = rectangular_domain(2, 32)?;
        let accesses = [AffineAccess::write_2d(0, AffineExpr::var(0), AffineExpr::var(1))];
        let proof = with alloc = alloc { prove_loop_independence(&domain, &accesses) }?;
        let swizzle = Swizzle::xor(5, 0, 5);
        let config = schedule(swizzle);
        let target = TargetModel::NVIDIA_SM90;
        let plan = prove_tiled_schedule(config, &target, proof, [0, 1])?;
        let shape = TensorShape { rows: 32, cols: 32 };
        let layout = CuteLayout::row_major(32, 32);
        let mut graph = LinearGuard::new(MuGraph::new(), move |graph: MuGraph| graph.drop_with(alloc));
        let output = with alloc = alloc {
            let qk = graph.push_node(MuOp::Input { slot: 0, shape }, MemLevel::Global, layout)?;
            let v = graph.push_node(MuOp::Input { slot: 1, shape }, MemLevel::Global, layout)?;
            let lhs = graph.push_node(MuOp::SoftMax { src: qk }, MemLevel::Global, layout)?;
            graph.push_node(MuOp::MatMul { lhs, rhs: v }, MemLevel::Global, layout)?
        };
        graph.set_output(output)?;
        let optimized = with alloc = alloc {
            plan.superoptimize_mugraph(&graph, SuperoptBudget::RELEASE_DEFAULT)
        }?;
        let actual_target = *optimized.target();
        let stats = optimized.stats();
        let cert = optimized.cert();
        let fused = optimized.graph();
        let output = fused.output().map(|id| {
            (fused.ops().get(crate::usize_from_u32(id.0)).copied(), fused.layout(id))
        });
        optimized.drop_with(alloc);

        assert_eq!(actual_target, target);
        assert_eq!(stats.global_mem_roundtrips_saved, 1);
        assert!(stats.verified_equivalences > 0);
        assert_eq!(stats.rejected_inequivalences, 0);
        let cert = cert.ok_or("missing certificate")?;
        assert_eq!(cert.trials, 3);
        assert_eq!(cert.sound_bits(), u16::MAX);
        let (op, layout) = output.ok_or("missing output")?;
        assert!(matches!(
            op,
            Some(MuOp::OnlineSoftMaxMatMul { tile_k, .. }) if tile_k == config.tile_k
        ));
        let layout = layout.ok_or("missing output layout")?;
        assert_eq!(layout.swizzle, swizzle);
        assert!(layout.check_bank_conflicts(config.elem_bytes, target.bank_config()).is_ok());
        Ok(())
    }

    #[test]
    fn gemm_tiles_bind_on_all_three_targets() -> Result<(), Box<dyn core::error::Error>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        let domain = rectangular_domain(3, 32)?;
        let [m, n, k] = [0, 1, 2].map(AffineExpr::var);
        let accesses = [
            AffineAccess::read_2d(0, m, k),
            AffineAccess::read_2d(1, k, n),
            AffineAccess::read_2d(2, m, n),
            AffineAccess::write_2d(2, m, n),
        ];
        let proof = with alloc = alloc { prove_level_independence(&domain, &accesses, 0b011) }?;
        assert_eq!(
            with alloc = alloc { prove_loop_independence(&domain, &accesses) },
            Err(PolyhedralError::DependenceFound { level: 2 }),
        );
        let mut nest = LoopNest::new();
        for name in ["m", "n", "k"] {
            nest.push_loop(LoopAxis::seq(name, 32, true)).map_err(PolyhedralBridgeError::Rewrite)?;
        }

        let swizzle = Swizzle::xor(5, 0, 5);
        let configured = schedule(swizzle);
        assert_eq!(
            prove_tiled_schedule(configured, &TargetModel::NVIDIA_SM90, proof, [0, 2]),
            Err(PolyhedralBridgeError::AxisNotIndependent { axis: 2 }),
        );
        let unswizzled = schedule(Swizzle::NONE);
        let original = nest;
        assert!(matches!(
            bind_proven_tile_nest(&mut nest, &proof, &TargetModel::NVIDIA_SM90, unswizzled, [0, 1]),
            Err(PolyhedralBridgeError::BankConflict(_)),
        ));
        assert_eq!(nest, original);

        nest.apply_independence_proof(&proof)?;
        assert_eq!(
            [0, 1, 2].map(|axis| nest.get(LoopCursor(axis)).map(|axis| axis.carries_dep)),
            [Some(false), Some(false), Some(true)],
        );

        let len = AffineExpr::constant(32);
        let bounds = with alloc = alloc { prove_bounds_in_range(&domain, &m, &len) }?;
        let wrong_domain = rectangular_domain(2, 32)?;
        let wrong_bounds =
            with alloc = alloc { prove_bounds_in_range(&wrong_domain, &m, &len) }?;
        for target in [TargetModel::NVIDIA_SM90, TargetModel::APPLE_M4, TargetModel::CPU_NEON_SME] {
            let (plan, bound) =
                bind_proven_tile_nest(&mut nest, &proof, &target, configured, [0, 1])?;
            assert_eq!(bound.nest(), &nest);
            assert_eq!(plan.verified_schedule(), bound.verified());
            assert_eq!(bound.verified().prove_polyhedral_tile(&target, proof, [0, 1]), Ok(plan));
            assert_eq!(plan.tile_proof(), TileProofKind::Independent(proof));
            assert_eq!(plan.tiled_axes(), [0, 1]);
            assert_eq!(plan.target(), target);
            assert_eq!(plan.swizzle(), swizzle);
            assert_eq!(plan.tile_a_layout(), bound.tile_a());
            assert_eq!(plan.tile_b_layout(), bound.tile_b());
            assert_eq!(
                plan.tile_a_layout().check_bank_conflicts(4, target.bank_config()),
                Ok(plan.tile_a_conflict_free()),
            );
            assert_eq!(
                plan.tile_b_layout().check_bank_conflicts(4, target.bank_config()),
                Ok(plan.tile_b_conflict_free()),
            );
            assert_eq!(
                attach_bounds_proofs(plan, &[wrong_bounds]),
                Err(PolyhedralBridgeError::BoundsDepthMismatch { expected: 3, actual: 2 }),
            );
            assert_eq!(
                attach_bounds_proofs(plan, &[bounds; 5]),
                Err(PolyhedralBridgeError::TooManyBoundsProofs { max: 4, actual: 5 }),
            );
            let plan = attach_bounds_proofs(plan, &[bounds])?;
            assert_eq!(plan.bounds_count(), 1);
            assert_eq!(plan.bounds_proofs(), &[Some(bounds), None, None, None]);
        }
        Ok(())
    }

    #[test]
    fn tile_plan_checks_b_layout_and_swizzled_backing_spans() -> Result<(), Box<dyn core::error::Error>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        let domain = rectangular_domain(2, 32)?;
        let proof = with alloc = alloc { prove_loop_independence(&domain, &[]) }?;

        let nvidia = TargetModel::NVIDIA_SM90;
        let b_conflict = Schedule { tile_m: 1, ..schedule(Swizzle::NONE) };
        assert!(CuteLayout::row_major(1, 32).check_bank_conflicts(4, nvidia.bank_config()).is_ok());
        assert!(matches!(
            prove_tiled_schedule(b_conflict, &nvidia, proof, [0, 1]),
            Err(PolyhedralBridgeError::BankConflict(_)),
        ));

        let cpu = TargetModel { shared_mem_bytes: 896, ..TargetModel::CPU_NEON_SME };
        let padded = Schedule {
            tile_m: 12,
            tile_n: 16,
            tile_k: 8,
            ..schedule(Swizzle::xor(6, 0, 1))
        };
        // The 96-element A tile needs 128 backing elements with this swizzle.
        let error = PolyhedralBridgeError::Schedule(ScheduleError::SharedMemExceeded {
            required: 1024,
            available: 896,
        });
        assert_eq!(prove_tiled_schedule(padded, &cpu, proof, [0, 1]), Err(error));

        let mut nest = LoopNest::new();
        nest.push_loop(LoopAxis::seq("m", 32, true)).map_err(PolyhedralBridgeError::Rewrite)?;
        nest.push_loop(LoopAxis::seq("n", 32, true)).map_err(PolyhedralBridgeError::Rewrite)?;
        let original = nest;
        assert_eq!(bind_proven_tile_nest(&mut nest, &proof, &cpu, padded, [0, 1]), Err(error));
        assert_eq!(nest, original);
        Ok(())
    }

    #[test]
    fn wavefront_tiles_require_permutability_instead_of_independence() -> Result<(), Box<dyn core::error::Error>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        let domain = rectangular_domain(2, 32)?;
        let i = AffineExpr::var(0);
        let j = AffineExpr::var(1);
        let one = AffineExpr::constant(1);
        let accesses = [
            AffineAccess::write_2d(0, i, j),
            AffineAccess::read_2d(0, i.checked_sub(one).ok_or(PolyhedralError::Overflow)?, j),
            AffineAccess::read_2d(0, i, j.checked_sub(one).ok_or(PolyhedralError::Overflow)?),
        ];
        let target = &TargetModel::NVIDIA_SM90;
        let schedule = schedule(Swizzle::xor(5, 0, 5));
        assert_eq!(
            with alloc = alloc { prove_loop_independence(&domain, &accesses) },
            Err(PolyhedralError::DependenceFound { level: 0 }),
        );
        let independence =
            with alloc = alloc { prove_level_independence(&domain, &accesses, 0) }?;
        assert_eq!(
            prove_tiled_schedule(schedule, target, independence, [0, 1]),
            Err(PolyhedralBridgeError::AxisNotIndependent { axis: 0 }),
        );
        let band = with alloc = alloc { prove_permutable_band(&domain, &accesses, 0, 1) }?;
        let plan = prove_permutable_tiled_schedule(schedule, target, band)?;
        assert_eq!(plan.tile_proof(), TileProofKind::Permutable(band));
        assert_eq!(plan.tiled_axes(), [0, 1]);
        Ok(())
    }

    #[test]
    fn independent_endpoints_cannot_cross_a_dependent_loop() -> Result<(), PolyhedralError> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        let domain = rectangular_domain(3, 32)?;
        let [i, j, k] = [0, 1, 2].map(AffineExpr::var);
        let accesses = [AffineAccess::write_2d(0, i, j.checked_add(k).ok_or(PolyhedralError::Overflow)?)];
        let endpoints =
            with alloc = alloc { prove_level_independence(&domain, &accesses, 0b101) }?;
        assert_eq!(
            prove_tiled_schedule(
                schedule(Swizzle::xor(5, 0, 5)),
                &TargetModel::NVIDIA_SM90,
                endpoints,
                [0, 2],
            ),
            Err(PolyhedralBridgeError::AxisNotIndependent { axis: 1 }),
        );
        Ok(())
    }
}
