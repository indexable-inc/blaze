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

pub mod egraph;
pub mod eval;
pub mod ir;
pub mod placement;

#[cfg(test)]
mod tests;

pub use egraph::{EClassId, EGraph, MAX_SATURATION_ROUNDS, RewriteStats, optimize_graph};
pub use eval::{EvalError, EvalOutputs, eval_f32, eval_f32_verified, exp_f32};
pub use ir::{
    CirError, ComputeGraph, ComputeNode, ComputeOp, DeviceCap, ElemOp, IndexSpace, MonoidOp,
    NodeId, NumericPolicy, ScalarTy, Shape, VerifiedGraph,
};
pub use placement::{
    DeviceCostModel, Placement, PlacementDecision, choose_placement, estimate_device_ns,
};
