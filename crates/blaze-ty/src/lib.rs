//! blaze's types: one arena per type-checking task, the inference tables, relating and folding.
//! Canonicalization for the trait solver lives in blaze-solve (`canon`), the portable form in
//! blaze-typeck (`portable`).
//!
//! Layout: a term is a row of a column set (`kind: u8`, `a: u32`, `b: u32`, `flags: u16`) in
//! [`Tys`]. Typed handles store the row number. A [`Node`] packs the row and its class
//! (type, region, const, list) into four bytes, with the class in the low two bits.
//! Rows are hash-consed through an open-addressed index probed 24 tags at a time with
//! `core::simd`, so equal terms are equal ids and comparing types is comparing `u32`s. Every
//! walk (relate, fold, print) runs on an explicit stack: no recursion,
//! however deep a type. Everything is allocated in the `Alloc<'a>` the task names.
//!
//! The reference is the vendored rustc at this nightly: `vendor/rustc_type_ir` and
//! `vendor/rustc_next_trait_solver`; each module names the files it follows.
//!
//! What blaze-solve reads: the solver names terms by bare `u32`s and reads them through a
//! shared borrow (its canonicalizer, folds and prefilter walk with `&T`), so blaze-typeck's
//! context bridges it to this crate with four things:
//! 1. [`Tys::node_at`]: a node from its bits, checked against its class's row count (and
//!    [`Node::as_ty`], `as_region`, `as_const`, `as_list`); a handle is meaningful only for
//!    the arena that made it.
//! 2. [`TyCx::probe`] and [`TyCx::probe_const`]: `shallow_resolve` without a write.
//! 3. [`Vars::bindings`]: the binding log, each variable that stopped being an unbound root,
//!    truncated by a rollback; fulfillment wakes the obligations stalled on it.
//! 4. [`Vars::var_count`]: how many variables of each kind exist.

#![no_std]
#![feature(allocator_api, portable_simd, register_tool, custom_inner_attributes)]
// `core::hint::prefetch_read`: `Tys::intern_many` starts every home group's load before the
// first probe, so a batch's cache misses overlap.
#![feature(hint_prefetch)]
#![register_tool(blaze)]
// Simulation tests use std formatting for blaze-sim's owned failure diagnostics.
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

mod cx;
mod error;
mod flags;
mod fold;
mod guarded;
mod canonical;
mod impl_index;
mod properties;
mod snapshot;
mod hash;
mod ids;
mod index;
mod infer;
mod kind;
mod layout;
mod memo;
mod print;
mod relate;
pub mod comptime_arg;
pub mod context_ty;
pub mod effect_ty;
pub mod inline_closure;
pub mod lit_union;
pub mod mode_ty;
pub mod numeric_contract;
pub mod out_ref_ty;
pub mod pat_ty;
pub mod pod_ty;
pub mod product_row;
pub mod quant_ty;
pub mod record_ty;
pub mod region_lattice;
pub mod region_ty;
pub mod soa_ty;
pub mod syscall_ty;
pub mod type_desc;
pub mod type_set;
pub mod unified;
pub mod union_ty;
pub mod unsafe_cap;
pub mod view_ty;
mod tys;

#[cfg(test)]
mod tests;

pub use blaze_id::ItemKey;
pub use comptime_arg::{ComptimeArg, ComptimeValue, LinearConstError, LinearConstExpr, LinearConstTerm};
pub use cx::{Outlives, Snapshot, TyCx};
pub use effect_ty::{CallableCapture, CallableSpec};
pub use error::{FoldError, TypeError};
pub use flags::{Flags, markers};
pub use guarded::GuardedVec;
pub use infer::{VarId, VarSnapshot, Vars};
pub use layout::{PtrBytes, TargetLayout};
pub use lit_union::{
    LiteralAtom, LiteralAtomKind, LiteralUnionError, LiteralUnionLayout, LiteralUnionSet,
    LiteralUnionTagWidth, LiteralWidenPlan, MAX_LITERAL_UNION_ATOMS, MAX_U8_LITERAL_UNION_ATOMS,
};
pub use fold::{AllInvariant, BoundTo, VarianceOf};
pub use ids::{
    Arg, ArgKind, Const, Def, FloatTy, InferTy, IntTy, List, Mutability, Node, Pred, Region, Ty, TyId, TyListId, UintTy, Universe,
    VarKind, Variance,
};
pub use mode_ty::{
    Aliasing, Contention, FieldModality, Linearity, Locality, ModalKind, Mode, ModeCrossBlockReason,
    ModeCrossVerdict, Portability, can_cross_actor_spawn, can_escape_region,
    can_project_field_escape_region,
};
pub use numeric_contract::{
    AccumTy, MonoidKind, NumericContract, NumericContractError, NumericFlags, NumericProof, check_numeric_refinement,
};
pub use print::{DefaultNames, Names, Out, decimal, print};
pub use quant_ty::{CastKind, NumericTy, SmallFloat, SubByteInt, classify_cast};
pub use region_lattice::{
    ActorRegionAlias, ActorScopeId, EditionRegionLint, MAX_LATTICE_DEPTH, ModuleRegionAlias,
    ModuleScopeId, OwnedCheck, OwnershipClass, ParentRegion, RegionEscapeDiagnostic,
    RegionLattice, RegionLatticeError, RegionName, RegionParseError, RegionTier,
    StaticUsageContext,
};
pub use tys::{AliasKind, BoundVarsOverflow, ConstKind, FnHeader, PredKind, RegionKind, TyKind, Tys};
pub use canonical::TyRemap;
pub use impl_index::{
    FlatImplSlice, ImplId, ImplIds, ImplIndexError, ImplSlice, SelfShapeKey, TraitId,
    TraitImplIndex, TraitImplIndexBuilder, TraitImplIndexView,
};
pub use index::ShardedIndex;
pub use properties::{Prop, PropConflict, PropState, TyPropsView};
pub use snapshot::{SnapshotError, SnapshotWords, TySnapshot, TySnapshotView};
pub use unified::{
    ConstListId, ConstValId, ConstValRef, InternId, InternPool, InternPoolView, InternTag,
    MonoKeyId, MonoKeyRef, PoolSnapshotError, PoolTyId, PoolTyList, PoolTyListId, PoolTyRef,
};
/// Each worker owns one arena. Merge handles through the returned remapping.
pub type TyInterner<'a> = Tys<'a>;
