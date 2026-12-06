//! `blaze-hlir`: Blaze's Unified Structured High-Level IR (RVSDG) between `blaze-body` and `blaze-lir`.
//!
//! Models every function as a **Regionalized Value State Dependence Graph (RVSDG)** in
//! zero-stored-allocator Struct-of-Arrays (SoA) tables:
//! - Structured control-flow regions ([`NodeKind::If`], [`NodeKind::Switch`], [`NodeKind::For`],
//!   [`NodeKind::While`]) with explicit input/output ports and linear state/effect tokens.
//! - First-class functional & compute combinators ([`NodeKind::Source`], [`NodeKind::Map`],
//!   [`NodeKind::Filter`], [`NodeKind::Zip`], [`NodeKind::Reduce`], [`NodeKind::Scan`],
//!   [`NodeKind::Tile`], [`NodeKind::SoaField`]) with explicit uniformity and numeric contracts.
//! - **Tree-level Combinator Fusion** ([`fuse`]): collapses `Map ∘ Filter ∘ Map ∘ Reduce`/`Scan`/`Zip`
//!   chains into a single zero-allocation [`NodeKind::FusedPipeline`] loop + dead-node elimination.
//! - **`blaze-cir` Bridge** ([`cir_bridge`]): unifies `blaze-cir` compute graphs as a front-end view
//!   directly into `blaze-hlir` without duplicating backends.
//! - **Direct CPU LIR Lowering** ([`lower_lir`]): lowers verified RVSDG into verified [`blaze_lir::Func`].
//! - **Direct Structured GPU Lowering** ([`lower_gpu`]): emits structured **MSL** and **WGSL**
//!   directly from RVSDG regions with zero Relooper and zero `goto` state machines.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

pub mod cir_bridge;
pub mod fuse;
pub mod ir;
pub mod lower_gpu;
pub mod lower_lir;
pub mod lower_ptx;
pub mod lower_spirv;
pub mod verify;

#[cfg(test)]
mod tests;

pub use cir_bridge::{
    CirBridgeError, CirElemOp, CirGraphSource, CirMonoidOp, CirNodeDesc, CirNumericPolicy,
    CirOpDesc, CirScalarTy, CirShape, lower_cir_to_hlir,
};
pub use fuse::{FuseError, FusionStats, fuse_module};
pub use ir::{
    AddrSpace, BinaryOp, EffectMask, FusedSink, FusedStage, GpuBuiltinKind, HlirFunc, HlirModule,
    HlirTy, MonoidOp, NodeId, NodeKind, NumericPolicy, RangeU32, RegionId, RegionKind, ScalarTy,
    SwitchArm, UnaryOp, Uniformity, ValDef, ValId,
};
pub use lower_gpu::{GpuAbiMode, GpuEmitOpts, LowerGpuError, emit_msl, emit_wgsl};
pub use lower_lir::{LowerLirError, lower_func_to_lir};
pub use lower_ptx::{PtxEmitOpts, PtxTarget, emit_ptx};
pub use lower_spirv::{
    SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvModule, SpirvStats, SpirvValidationError, emit_spirv,
    validate_spirv,
};
pub use verify::{
    DEFAULT_GPU_LOOP_FUEL, DEFAULT_MAX_SHARED_BYTES, DEFAULT_MAX_STATIC_ITERS, GpuSafetyPolicy,
    HlirGpuSafetyCert, HlirVerifyError, VerifiedHlir, VerifiedSafeGpuHlir, verify_module,
    verify_safe_gpu_hlir,
};
