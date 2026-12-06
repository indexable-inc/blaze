//! `blaze-cir`: Blaze's Structured Compute IR sitting above flat LIR.
//!
//! Preserves multi-dimensional index spaces, tensor shapes, algebraic monoid reductions,
//! worklists, and first-class numeric contracts ([`NumericPolicy`]) so bounded e-graph fusion
//! (map-reduce fusion, online-softmax FlashAttention) and automatic CPU/GPU roofline placement
//! operate on structured compute graphs without ever flattening to scalar pointer soup.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

pub mod diff;
pub mod egraph;
pub mod eval;
pub mod frontend;
pub mod hlir_bridge;
pub mod ir;
pub mod lower_ane;
pub mod lower_gpu;
pub mod lower_lir;
pub mod lower_ptx;
pub mod placement;

#[cfg(test)]
mod tests;

pub use diff::{
    AuxInput, AuxInputKind, CotangentSeed, DiffError, DiffMode, ForwardDiffResult,
    ForwardOutputEntry, GradEntry, ReverseDiffResult, TangentInputEntry, differentiate_forward,
    differentiate_reverse, fill_aux_matrix,
};
pub use egraph::{EClassId, EGraph, MAX_SATURATION_ROUNDS, RewriteStats, optimize_graph};
pub use eval::{EvalError, EvalOutputs, eval_f32, eval_f32_verified, exp_f32};
pub use frontend::{
    CompiledCompute, FrontendError, compile_end_to_end, cost_model_from_profile,
    parse_and_lower_compute, problem_spec_for_graph, synthesize_graph_schedule,
};
pub use hlir_bridge::{
    CirHlirError, emit_cir_msl_via_hlir, emit_cir_wgsl_via_hlir, lower_graph_to_hlir,
    lower_graph_via_hlir_to_lir,
};
pub use ir::{
    BoundaryMode, CirError, ComputeGraph, ComputeNode, ComputeOp, DeviceCap, ElemOp, IndexSpace,
    MonoidOp, NodeId, NumericPolicy, ScalarTy, Shape, VerifiedGraph,
};
pub use lower_ane::{
    ANE_IOSURFACE_ROW_ALIGN, AneEmitError, IoSurfaceSpec, NpuIneligibleReason, NpuProof,
    check_npu_eligible, emit_cir_mil, iosurface_nchw64_for,
};
pub use lower_gpu::{
    Msl41ElemMode, MslTarget, emit_cir_msl, emit_cir_msl_for_target, emit_cir_wgsl,
    msl_dispatch_grid, msl_dispatch_grid_for_target,
};
pub use lower_lir::{
    LirLowerError, LirLowerResult, lower_graph_to_lir, policy_to_lir_contract_mask,
};
pub use lower_ptx::{PtxEmitOptions, PtxTarget, emit_cir_ptx};
pub use placement::{
    APPLE_M4_ANE, DEFAULT_CPU_POWER_MW, DEFAULT_GPU_POWER_MW, DeviceCostModel, NpuCostModel,
    Placement, Placement3WayDecision, PlacementDecision, PlacementGoal, choose_placement,
    choose_placement_3way, estimate_device_ns, estimate_energy_nj, estimate_npu_ns,
};
