//! `blaze-whole-opt`: Whole-Program Cross-Boundary Data-Layout, Register-ABI, and Specialization
//! Synthesizer (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero third-party
//! dependencies).
//!
//! 1. **[`layout_synth`] (`synthesize_layout`)**: Whole-program telemetry-guided data-layout
//!    synthesizer computing field co-access affinity graphs across module/crate boundaries to emit
//!    Hot/Cold struct splits ([`HotColdPlan`]), automatic SoA column promotion ([`SoaPlan`]),
//!    range-driven bit-packing ([`BitPackPlan`]), and exact analytical cache-line traffic
//!    reduction ([`CacheTrafficReport`]).
//! 2. **[`abi_synth`] (`synthesize_custom_abis`)**: Weighted conflict/affinity graph-coloring
//!    custom internal register-ABI synthesizer for closed [`AbiBoundary::Internal`] call clusters,
//!    strictly preserving AAPCS64 / System V AMD64 / Windows x64 at every [`AbiBoundary::ExternC`]
//!    edge.
//! 3. **[`specialize`] (`specialize_whole_program` / `format_whole_opt_blaze_tab`)**: Whole-program
//!    priority worklist propagating constant arguments, [`ValidRange`] bounds, and static `using`
//!    capability witnesses across module and RPC boundaries under a strict `max_code_growth_bps`
//!    budget, plus a zero-allocation `blaze-tab` optimization report emitter.
//!
//! # Caller obligations
//!
//! These passes produce plans only. They neither remove symbols nor establish reachability.
//! * Supply all direct and possible indirect edges for an internal cluster. Use
//!   [`AbiBoundary::ExternC`] for exported, address-taken or otherwise open functions whose
//!   callers require the platform ABI.
//! * Prove that layout is unobservable before applying a transformation. [`TypeDecl`] carries
//!   no representation or alias metadata. Exclude FFI, `repr(C)`, escaped field references
//!   and unsafe code that depends on offsets or independent field storage.
//! * Model unknown incoming contexts explicitly with [`ENTRY_CALLER_ID`] and [`ArgFact::Unknown`].
//!   Retain generic bodies for calls outside the proven specialization bindings.
//! * [`ValidRange`] uses `i64` endpoints. Convert both endpoints of wider domains with
//!   `i64::try_from`. If either fails, use [`ArgFact::Unknown`] or leave [`FieldDecl::valid_range`]
//!   unset. Truncating or clamping could exclude possible values and invalidate the plan.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(
    blaze::sans_io_core,
    blaze::std_use,
    blaze::implicit_allocator,
    blaze::process_static,
    blaze::as_cast
)]

pub mod abi_synth;
pub mod layout_policy;
pub mod layout_synth;
pub mod specialize;

#[cfg(test)]
mod tests;

/// Round a ratio up without adding the denominator to a possibly maximal sum.
/// A nonzero remainder implies the quotient is strictly below u128::MAX.
#[blaze::pure]
fn ceil_ratio(sum: u128, divisor: core::num::NonZeroU128) -> u128 {
    sum / divisor.get() + u128::from(sum % divisor.get() != 0)
}

/// Resolve a function ID in a directory sorted by unique ID to its original input index.
#[blaze::pure]
fn function_index(directory: &[(u32, usize)], id: u32) -> Option<usize> {
    let slot = directory.partition_point(|entry| entry.0 < id);
    directory.get(slot).filter(|entry| entry.0 == id).map(|entry| entry.1)
}

/// Public plan counts can be modified after synthesis. An oversized count yields an
/// empty view so that inactive slots never become visible by clamping to capacity.
#[blaze::pure]
#[inline]
pub(crate) fn active_prefix<T>(entries: &[T], count: usize) -> &[T] {
    entries.get(..count).unwrap_or_default()
}

pub use abi_synth::{
    AbiBoundary, AbiError, AbiSynthesisResult, CallEdge, CustomAbiPlan, FuncAbiSpec, MAX_ABI_REGS,
    MAX_FUNCS, MAX_REG_COUNT, RegMask, TargetAbi, synthesize_custom_abis,
};
pub use layout_policy::{TableFieldProfile, TableLayoutChoice, choose_layout_from_pgo};
pub use layout_synth::{
    AffinityPair, BitPackPlan, BitPackedField, CACHE_LINE_64, CACHE_LINE_128, CacheTrafficReport,
    FieldAccessProfile, FieldDecl, HotColdPlan, LayoutConfig, LayoutError, LayoutPlan, MAX_FIELDS,
    MAX_LOOPS, PackedField, PackedWord, SoaColumn, SoaPlan, TypeDecl, ValidRange,
    synthesize_layout,
};
pub use specialize::{
    ArgFact, CallArgExpr, CallBoundary, CallSite, CapabilityWitness, ENTRY_CALLER_ID,
    FuncSpecDecl, GuardKind, GuardSpec, LayoutReportEntry, MAX_CALL_SITES, MAX_CLONES,
    MAX_PROPAGATION_HOPS, MAX_SPEC_FUNCS, MAX_SPEC_PARAMS, ReportBuf, SiteBinding,
    SpecializeConfig, SpecializeError, SpecializeResult, SpecializedClone, WholeOptReport,
    format_whole_opt_blaze_tab, specialize_whole_program,
};
