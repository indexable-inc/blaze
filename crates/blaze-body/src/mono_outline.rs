//! General MIR monomorphic region outlining (Phase 1A).
//!
//! Pure sans-IO analysis and outlining transform over any verified generic [`Body`] (`>= 1`
//! generic type or const parameter). Identifies maximal param-independent single-entry concrete
//! regions — with zero hardcoded trait names — and outlines each into a standalone, verified,
//! 100%-concrete monomorphic [`Body`] keyed by a deterministic, item-relative, content-addressed
//! [`ItemKey`] (Rule 21, Rule 25):
//!
//! - Post-conversion concrete suffixes (e.g. `AsRef<Path>`, `Into<String>`, `Borrow<str>`, custom
//!   wrappers): generic entry thunk performs the generic conversion, calls the shared monomorphic
//!   helper, and drops generic locals *after* the helper returns (and on unwind cleanup too),
//!   preserving exact Rust drop order.
//! - Cold / error / panic diverging suffixes inside generic containers (`Option<T>`, `Result<T, E>`,
//!   `Vec<T>`, `HashMap<K, V>`): concrete diverging blocks touching only concrete values (`usize`,
//!   `&str`, `Layout`, etc.) are outlined 1× across all generic instantiations.
//!
//! Every emitted thunk and outlined helper is verified by [`crate::verify`].
#![blaze::sans_io]

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, Erased, Vec};
use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy, PTys, StableHasher};
use core::alloc::Allocator;

use crate::body::{
    AggregateKind, BadRow, BinOp, Block, BlockKind, Body, BodyRef, BorrowKind, Callee, CastKind,
    Const, ConstDecl, ConstKind, Edge, Loan, Local, LocalDecl, LocalKind, NONE, Operand, Origin,
    Place, Proj, Span, Stmt, StmtKind, TyError, UnOp, Unwind, Value,
};
use crate::build::{BodyBuilder, BuildError};
use crate::guarded::{Guarded, guard};
use crate::verify::{Verified, VerifyError, verify};

/// Domain separator for the low 64 bits of a deterministic monomorphic outlined region `ItemKey`.
pub const MONO_OUTLINE_DOMAIN_LO: &str = "blaze-body.mono-outline.key.v1.lo";
/// Domain separator for the high 64 bits of a deterministic monomorphic outlined region `ItemKey`.
pub const MONO_OUTLINE_DOMAIN_HI: &str = "blaze-body.mono-outline.key.v1.hi";

/// Maximum type nodes visited in one iterative type walk (bounded work, zero recursion).
const MAX_TYPE_WALK_NODES: usize = 1 << 16;

/// Maximum backward liveness fixpoint iterations.
const MAX_LIVENESS_ITERS: u32 = 1024;

/// Configuration for [`outline_monomorphic_regions`].
#[derive(Clone, Copy, Debug)]
pub struct OutlineOpts<'a> {
    /// Number of generic type/const parameters on the owner item. If `0`, outlining is a no-op.
    pub generic_param_count: u32,
    /// Minimum MIR statements for a normal concrete region to be worth outlining.
    pub min_stmts: u32,
    /// Minimum basic blocks for a normal concrete region to be worth outlining.
    pub min_blocks: u32,
    /// Minimum MIR statements for a cold diverging concrete suffix (`!`) to be worth outlining.
    pub min_cold_stmts: u32,
    /// Minimum basic blocks for a cold diverging concrete suffix (`!`) to be worth outlining.
    pub min_cold_blocks: u32,
    /// Maximum number of concrete live-in arguments passed across the outlining boundary.
    pub max_live_ins: u32,
    /// True only for plain Rust-ABI functions (`extern "C"`, `rust-call`, `#[naked]` are skipped).
    pub is_rust_abi: bool,
    /// True if the body uses `inline for` templates (must stay specialized per instantiation).
    pub has_inline_for: bool,
    /// True if the function is `#[track_caller]` (implicit caller location must not shift).
    pub is_track_caller: bool,
    /// Optional known reflection/type-identity item keys (e.g. `TypeId::of`, `type_name`).
    /// Any callee whose generic arguments mention a `Param`/`ConstParam`/`Alias`/`Opaque` is
    /// already marked param-dependent automatically; this list additionally blocks parameterless
    /// or special reflection intrinsics.
    pub reflection_items: &'a [ItemKey],
}

impl OutlineOpts<'static> {
    /// Default profitability and soundness options for a generic function with `generic_param_count`
    /// type/const parameters.
    pub const fn for_generic(generic_param_count: u32) -> Self {
        Self {
            generic_param_count,
            min_stmts: 12,
            min_blocks: 3,
            min_cold_stmts: 4,
            min_cold_blocks: 2,
            max_live_ins: 16,
            is_rust_abi: true,
            has_inline_for: false,
            is_track_caller: false,
            reflection_items: &[],
        }
    }
}

/// Summary counters returned by [`outline_monomorphic_regions`] (used for telemetry and Rule 23
/// causal assertions).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct OutlineStats {
    pub outlined_regions: u32,
    pub cold_regions: u32,
    pub total_stmts_outlined: u32,
    pub total_blocks_outlined: u32,
    pub generic_locals: u32,
    pub concrete_locals: u32,
}

/// One standalone monomorphic region outlined from a generic function body.
pub struct OutlinedRegion<A: Allocator> {
    /// Deterministic, content-addressed, item-relative synthetic [`ItemKey`] (zero host paths,
    /// zero generic substs). Every monomorphization of `owner` calls this exact key.
    pub key: ItemKey,
    /// Region ordinal within `owner` (`0, 1, ...`).
    pub index: u32,
    /// Original entry block of this region in the input body.
    pub entry: Block,
    /// Standalone, verified, 100%-concrete monomorphic MIR body.
    pub body: Body<A>,
    /// Concrete parameter types of the outlined helper (`Local(1..=k)`).
    pub param_tys: Vec<PTy, A>,
    /// Concrete return type of the outlined helper (`Local(0)`).
    pub ret_ty: PTy,
    /// Original locals passed as arguments into this helper (in ascending `Local` order).
    pub live_ins: Vec<Local, A>,
    /// Original local receiving the helper's return value (`None` for diverging or unit regions).
    pub live_out: Option<Local>,
    /// Number of original MIR statements outlined into this helper.
    pub stmts_outlined: u32,
    /// Number of original basic blocks outlined into this helper.
    pub blocks_outlined: u32,
    /// True if this region is a diverging cold/error/panic suffix.
    pub is_cold_suffix: bool,
}

/// Output of [`outline_monomorphic_regions`].
pub struct OutlineResult<A: Allocator> {
    /// Rewritten generic entry body calling the outlined monomorphic helper(s), verified.
    /// When `regions.is_empty()`, this is a verified copy of the original body.
    pub thunk: Body<A>,
    /// All outlined standalone monomorphic helpers, each verified.
    pub regions: Vec<OutlinedRegion<A>, A>,
    /// Measured analysis & outlining statistics.
    pub stats: OutlineStats,
}

/// Errors returned by [`outline_monomorphic_regions`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutlineError {
    Ty(TyError),
    Build(BuildError),
    Verify(VerifyError),
    BadRow(BadRow),
    /// Type walk exceeded [`MAX_TYPE_WALK_NODES`].
    TypeWalkCap,
}

impl From<TyError> for OutlineError {
    fn from(e: TyError) -> Self {
        Self::Ty(e)
    }
}

impl From<BuildError> for OutlineError {
    fn from(e: BuildError) -> Self {
        Self::Build(e)
    }
}

impl From<VerifyError> for OutlineError {
    fn from(e: VerifyError) -> Self {
        Self::Verify(e)
    }
}

impl From<BadRow> for OutlineError {
    fn from(e: BadRow) -> Self {
        Self::BadRow(e)
    }
}

/// Returns `true` iff `ty` (in `tys`, optionally overlaid by `body`) is 100% concrete:
/// contains zero `Param`, `ConstParam`, unresolved `Alias`, `Opaque`, `Infer`, `Error`, `Future`,
/// and no `Closure`/`Coroutine` carrying generic args or belonging to `current_owner`.
pub fn is_concrete_ty_in_ptys<A: Allocator + Copy>(
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    ty: PTy,
    current_owner: Option<ItemKey>,
    alloc: A,
) -> Result<bool, OutlineError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    with alloc = cap_alloc {
        is_concrete_ty_in_ptys_in(body, tys, ty, current_owner)
    }
}

fn is_concrete_ty_in_ptys_in(
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    ty: PTy,
    current_owner: Option<ItemKey>,
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    let total_tys = match body {
        Some(b) if b.ty_base != NONE => (b.ty_base as usize).saturating_add(b.own_tys() as usize),
        _ => tys.len(),
    };
    let mut visited = guard(CapVec::<u8>::new(), alloc);
    visited.0.resize(total_tys.max(1), 0);
    let mut stack = guard(CapVec::<PTy>::new(), alloc);
    stack.0.push(ty);
    let mut steps = 0usize;

    while let Some(cur) = stack.0.pop() {
        let idx = cur.0 as usize;
        if idx < visited.0.len() {
            if visited.0[idx] != 0 {
                continue;
            }
            visited.0[idx] = 1;
        }
        steps += 1;
        if steps > MAX_TYPE_WALK_NODES {
            return Err(OutlineError::TypeWalkCap);
        }
        let node = resolve_ty(body, tys, cur)?;
        match node {
            PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Infer
            | PNode::Error
            | PNode::Future(..) => return Ok(false),
            PNode::Closure { owner, args, .. } | PNode::Coroutine { owner, args, .. } => {
                if args.len > 0 || current_owner == Some(owner) {
                    return Ok(false);
                }
            }
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_)
            | PNode::ExAuto(_) => {}
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) | PNode::Slice(inner) => {
                stack.0.push(inner);
            }
            PNode::Array(elem, len) => {
                stack.0.push(elem);
                stack.0.push(len);
            }
            PNode::ConstValue { ty: cty, .. } => {
                stack.0.push(cty);
            }
            PNode::Pat(base, ranges) => {
                stack.0.push(base);
                push_list(body, tys, ranges, &mut stack.0)?;
            }
            PNode::Tuple(list)
            | PNode::Record(_, list)
            | PNode::Union(list)
            | PNode::Adt(_, list)
            | PNode::FnDef(_, list)
            | PNode::FnPtr(list, _)
            | PNode::Dynamic(list)
            | PNode::ExTrait(_, list) => {
                push_list(body, tys, list, &mut stack.0)?;
            }
            PNode::ExProj { args, term, .. } => {
                stack.0.push(term);
                push_list(body, tys, args, &mut stack.0)?;
            }
        }
    }
    Ok(true)
}

/// Returns `true` iff concrete type `ty` is guaranteed `Copy` and `!needs_drop` purely from its
/// type shape (without trait solving): scalars, shared `&T`, raw pointers, fn items/pointers,
/// and tuples/arrays/patterns thereof.
pub fn is_trivially_copy_ty_in_ptys<A: Allocator + Copy>(
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    ty: PTy,
    alloc: A,
) -> Result<bool, OutlineError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    with alloc = cap_alloc {
        is_trivially_copy_ty_in_ptys_in(body, tys, ty)
    }
}

fn is_trivially_copy_ty_in_ptys_in(
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    ty: PTy,
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    let mut stack = guard(CapVec::<PTy>::new(), alloc);
    stack.0.push(ty);
    let mut steps = 0usize;

    while let Some(cur) = stack.0.pop() {
        steps += 1;
        if steps > MAX_TYPE_WALK_NODES {
            return Err(OutlineError::TypeWalkCap);
        }
        let node = resolve_ty(body, tys, cur)?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Never
            | PNode::Ref(Mutbl::Not, _)
            | PNode::Ptr(_, _)
            | PNode::FnDef(_, _)
            | PNode::FnPtr(_, _) => {}
            PNode::Tuple(list) => {
                push_list(body, tys, list, &mut stack.0)?;
            }
            PNode::Array(elem, _) => {
                stack.0.push(elem);
            }
            PNode::Pat(base, _) => {
                stack.0.push(base);
            }
            PNode::Ref(Mutbl::Mut, _)
            | PNode::OutRef(_)
            | PNode::Str
            | PNode::Slice(_)
            | PNode::Record(..)
            | PNode::Union(_)
            | PNode::Adt(..)
            | PNode::Closure { .. }
            | PNode::Future(..)
            | PNode::Coroutine { .. }
            | PNode::Param(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Infer
            | PNode::Error
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Dynamic(_)
            | PNode::ExTrait(..)
            | PNode::ExProj { .. }
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => return Ok(false),
        }
    }
    Ok(true)
}

/// Convenience wrapper for [`is_concrete_ty_in_ptys`] over a [`BodyRef`].
pub fn is_concrete_ty<A: Allocator + Copy>(
    body: BodyRef<'_>,
    tys: PTys<'_>,
    ty: PTy,
    alloc: A,
) -> Result<bool, OutlineError> {
    is_concrete_ty_in_ptys(Some(body), tys, ty, None, alloc)
}

/// Hashes a concrete type's structure (independent of type-table indices; Rule 25) into `h`.
pub fn hash_structural_ty<A: Allocator + Copy>(
    h: &mut StableHasher,
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    ty: PTy,
    alloc: A,
) -> Result<(), OutlineError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    with alloc = cap_alloc {
        hash_structural_ty_in(h, body, tys, ty)
    }
}

fn hash_structural_ty_in(
    h: &mut StableHasher,
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    ty: PTy,
) -> Result<(), OutlineError> using alloc: Alloc<'_> {
    let mut stack = guard(CapVec::<PTy>::new(), alloc);
    stack.0.push(ty);
    let mut steps = 0usize;
    while let Some(cur) = stack.0.pop() {
        steps += 1;
        if steps > MAX_TYPE_WALK_NODES {
            return Err(OutlineError::TypeWalkCap);
        }
        let node = resolve_ty(body, tys, cur)?;
        match node {
            PNode::Bool => h.tag(1),
            PNode::Char => h.tag(2),
            PNode::Int(i) => {
                h.tag(3);
                h.tag(i as u8);
            }
            PNode::Uint(u) => {
                h.tag(4);
                h.tag(u as u8);
            }
            PNode::Float(f) => {
                h.tag(5);
                h.tag(f as u8);
            }
            PNode::Str => h.tag(6),
            PNode::Never => h.tag(7),
            PNode::Tuple(l) => {
                h.tag(8);
                h.u32(l.len);
                push_list_rev(body, tys, l, &mut stack.0)?;
            }
            PNode::Record(schema, l) => {
                h.tag(9);
                h.u64(schema.0);
                h.u32(l.len);
                push_list_rev(body, tys, l, &mut stack.0)?;
            }
            PNode::Union(l) => {
                h.tag(10);
                h.u32(l.len);
                push_list_rev(body, tys, l, &mut stack.0)?;
            }
            PNode::Ref(m, t) => {
                h.tag(11);
                h.tag(m as u8);
                stack.0.push(t);
            }
            PNode::OutRef(t) => {
                h.tag(12);
                stack.0.push(t);
            }
            PNode::Ptr(m, t) => {
                h.tag(13);
                h.tag(m as u8);
                stack.0.push(t);
            }
            PNode::Array(elem, len) => {
                h.tag(14);
                stack.0.push(len);
                stack.0.push(elem);
            }
            PNode::Slice(t) => {
                h.tag(15);
                stack.0.push(t);
            }
            PNode::Pat(base, ranges) => {
                h.tag(16);
                h.u32(ranges.len);
                push_list_rev(body, tys, ranges, &mut stack.0)?;
                stack.0.push(base);
            }
            PNode::Adt(key, args) => {
                h.tag(17);
                h.u64(key.0 as u64);
                h.u64((key.0 >> 64) as u64);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::FnDef(key, args) => {
                h.tag(18);
                h.u64(key.0 as u64);
                h.u64((key.0 >> 64) as u64);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::FnPtr(l, hdr) => {
                h.tag(19);
                h.tag(hdr.abi as u8);
                h.tag(hdr.safety as u8);
                h.tag(u8::from(hdr.c_variadic));
                h.u32(l.len);
                push_list_rev(body, tys, l, &mut stack.0)?;
            }
            PNode::Closure { owner, ordinal, args } => {
                h.tag(20);
                h.u64(owner.0 as u64);
                h.u64((owner.0 >> 64) as u64);
                h.u32(ordinal);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::Future(expr, a, b) => {
                h.tag(21);
                h.u32(expr.0);
                stack.0.push(b);
                stack.0.push(a);
            }
            PNode::Coroutine { owner, ordinal, args } => {
                h.tag(22);
                h.u64(owner.0 as u64);
                h.u64((owner.0 >> 64) as u64);
                h.u32(ordinal);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::Param(idx) => {
                h.tag(23);
                h.u32(idx);
            }
            PNode::Alias { trait_, name, args } => {
                h.tag(24);
                h.u64(trait_.0 as u64);
                h.u64((trait_.0 >> 64) as u64);
                h.u64(name.0);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::Opaque(key, args) => {
                h.tag(25);
                h.u64(key.0 as u64);
                h.u64((key.0 >> 64) as u64);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::Infer => h.tag(26),
            PNode::Error => h.tag(27),
            PNode::ConstValue { ty: cty, bits } => {
                h.tag(28);
                h.u64(bits as u64);
                h.u64((bits >> 64) as u64);
                stack.0.push(cty);
            }
            PNode::ConstParam(idx) => {
                h.tag(29);
                h.u32(idx);
            }
            PNode::Dynamic(l) => {
                h.tag(30);
                h.u32(l.len);
                push_list_rev(body, tys, l, &mut stack.0)?;
            }
            PNode::ExTrait(key, args) => {
                h.tag(31);
                h.u64(key.0 as u64);
                h.u64((key.0 >> 64) as u64);
                h.u32(args.len);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::ExProj { trait_, name, args, term } => {
                h.tag(32);
                h.u64(trait_.0 as u64);
                h.u64((trait_.0 >> 64) as u64);
                h.u64(name.0);
                h.u32(args.len);
                stack.0.push(term);
                push_list_rev(body, tys, args, &mut stack.0)?;
            }
            PNode::ExAuto(key) => {
                h.tag(33);
                h.u64(key.0 as u64);
                h.u64((key.0 >> 64) as u64);
            }
            PNode::Foreign(key) => {
                h.tag(34);
                h.u64(key.0 as u64);
                h.u64((key.0 >> 64) as u64);
            }
        }
    }
    Ok(())
}

/// Computes the deterministic, item-relative, content-addressed [`ItemKey`] for an outlined
/// monomorphic MIR region (zero host paths, zero generic substs, independent of type-table
/// indices; Rule 21, Rule 25).
pub fn mono_region_key<A: Allocator + Copy>(
    owner: ItemKey,
    region_index: u32,
    region_body: BodyRef<'_>,
    tys: PTys<'_>,
    alloc: A,
) -> Result<ItemKey, OutlineError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    with alloc = cap_alloc {
        mono_region_key_in(owner, region_index, region_body, tys)
    }
}

fn mono_region_key_in(
    owner: ItemKey,
    region_index: u32,
    region_body: BodyRef<'_>,
    tys: PTys<'_>,
) -> Result<ItemKey, OutlineError> using alloc: Alloc<'_> {
    let mut lo = StableHasher::new(MONO_OUTLINE_DOMAIN_LO);
    let mut hi = StableHasher::new(MONO_OUTLINE_DOMAIN_HI);
    for h in [&mut lo, &mut hi] {
        h.u64(owner.0 as u64);
        h.u64((owner.0 >> 64) as u64);
        h.u32(region_index);

        // Locals (structural types + kind + mutability).
        h.u32(region_body.locals());
        for i in 0..region_body.locals() {
            let d = region_body.local(Local(i))?;
            hash_structural_ty_in(h, Some(region_body), tys, d.ty)?;
            h.tag(d.mutbl as u8);
            match d.kind {
                LocalKind::Return => h.tag(0),
                LocalKind::Arg(k) => {
                    h.tag(1);
                    h.u32(k);
                }
                LocalKind::Binding(p) => {
                    h.tag(2);
                    h.u32(p.0);
                }
                LocalKind::Temp(e, r) => {
                    h.tag(3);
                    h.u32(e.0);
                    h.tag(r as u8);
                }
                LocalKind::DropFlag(of) => {
                    h.tag(4);
                    h.u32(of.0);
                }
            }
        }

        // Places.
        h.u32(region_body.places());
        for i in 0..region_body.places() {
            let p = region_body.place(Place(i))?;
            h.u32(p.local.0);
            h.u32(p.parent.map_or(NONE, |x| x.0));
            h.u32(p.depth);
            h.tag(u8::from(p.of_drop_type));
            match p.proj {
                None => h.tag(0),
                Some(Proj::Field { index, ty }) => {
                    h.tag(1);
                    h.u32(index);
                    hash_structural_ty_in(h, Some(region_body), tys, ty)?;
                }
                Some(Proj::Deref) => h.tag(2),
                Some(Proj::DerefBox) => h.tag(3),
                Some(Proj::Index(l)) => {
                    h.tag(4);
                    h.u32(l.0);
                }
                Some(Proj::ConstIndex { offset, min_length, from_end }) => {
                    h.tag(5);
                    h.u32(offset);
                    h.u32(min_length);
                    h.tag(u8::from(from_end));
                }
                Some(Proj::Subslice { from, to, from_end }) => {
                    h.tag(6);
                    h.u32(from);
                    h.u32(to);
                    h.tag(u8::from(from_end));
                }
                Some(Proj::Downcast(v)) => {
                    h.tag(7);
                    h.u32(v);
                }
            }
        }

        // Constants.
        h.u32(region_body.consts());
        for i in 0..region_body.consts() {
            let c = region_body.konst(Const(i))?;
            hash_structural_ty_in(h, Some(region_body), tys, c.ty)?;
            match c.kind {
                ConstKind::Scalar { bits } => {
                    h.tag(0);
                    h.u64(bits as u64);
                    h.u64((bits >> 64) as u64);
                }
                ConstKind::Bytes { .. } => {
                    h.tag(1);
                    let bytes = region_body.bytes(Const(i))?;
                    *h = (*h).bytes(bytes);
                }
                ConstKind::Item { key, args } => {
                    h.tag(2);
                    h.u64(key.0 as u64);
                    h.u64((key.0 >> 64) as u64);
                    hash_structural_list(h, Some(region_body), tys, args)?;
                }
                ConstKind::Promoted(id) => {
                    h.tag(3);
                    h.u32(id);
                }
                ConstKind::FnItem { key, args } => {
                    h.tag(4);
                    h.u64(key.0 as u64);
                    h.u64((key.0 >> 64) as u64);
                    hash_structural_list(h, Some(region_body), tys, args)?;
                }
                ConstKind::StaticAddr(key) => {
                    h.tag(5);
                    h.u64(key.0 as u64);
                    h.u64((key.0 >> 64) as u64);
                }
                ConstKind::Anon(expr) => {
                    h.tag(6);
                    h.u32(expr.0);
                }
                ConstKind::Param(idx) => {
                    h.tag(7);
                    h.u32(idx);
                }
                ConstKind::CStr { .. } => {
                    h.tag(8);
                    let bytes = region_body.bytes(Const(i))?;
                    *h = (*h).bytes(bytes);
                }
            }
        }

        // Callees.
        h.u32(region_body.callees());
        for i in 0..region_body.callees() {
            match region_body.callee(crate::body::CalleeId(i))? {
                Callee::FnItem { key, args } => {
                    h.tag(0);
                    h.u64(key.0 as u64);
                    h.u64((key.0 >> 64) as u64);
                    hash_structural_list(h, Some(region_body), tys, args)?;
                }
                Callee::Method { key, args } => {
                    h.tag(1);
                    h.u64(key.0 as u64);
                    h.u64((key.0 >> 64) as u64);
                    hash_structural_list(h, Some(region_body), tys, args)?;
                }
                Callee::Value(op) => {
                    h.tag(2);
                    hash_operand(h, op);
                }
                Callee::Intrinsic { key, args } => {
                    h.tag(3);
                    h.u64(key.0 as u64);
                    h.u64((key.0 >> 64) as u64);
                    hash_structural_list(h, Some(region_body), tys, args)?;
                }
            }
        }

        // Blocks & statements (including item-relative spans).
        h.u32(region_body.blocks());
        for b in 0..region_body.blocks() {
            let br = region_body.block(Block(b))?;
            h.tag(br.kind as u8);
            h.u32(br.stmts.len());
            for s in br.stmts.start..br.stmts.end {
                let row = region_body.stmt(Stmt(s))?;
                h.u32(row.span.lo);
                h.u32(row.span.hi);
                hash_stmt_kind(h, region_body, tys, row.kind)?;
            }
        }
    }
    let key = u128::from(lo.finish()) | (u128::from(hi.finish()) << 64);
    Ok(ItemKey(key))
}

fn resolve_ty(body: Option<BodyRef<'_>>, tys: PTys<'_>, ty: PTy) -> Result<PNode, OutlineError> {
    match body {
        Some(b) => Ok(b.ty(&tys, ty)?),
        None => tys.node(ty).map_err(|_| OutlineError::Ty(TyError::NotInRecord(ty))),
    }
}

fn push_list(
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    list: List,
    stack: &mut CapVec<PTy>,
) -> Result<(), OutlineError> using alloc: Alloc<'_> {
    if list.len == 0 {
        return Ok(());
    }
    match body {
        Some(b) => {
            let r = b.ty_list(&tys, list)?;
            for t in r.iter() {
                stack.push(t);
            }
        }
        None => {
            let slice = tys.list(list).map_err(|_| OutlineError::Ty(TyError::ListNotInRecord(list)))?;
            for &t in slice {
                stack.push(t);
            }
        }
    }
    Ok(())
}

fn push_list_rev(
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    list: List,
    stack: &mut CapVec<PTy>,
) -> Result<(), OutlineError> using alloc: Alloc<'_> {
    if list.len == 0 {
        return Ok(());
    }
    match body {
        Some(b) => {
            let r = b.ty_list(&tys, list)?;
            for i in (0..r.len()).rev() {
                if let Some(t) = r.get(i) {
                    stack.push(t);
                }
            }
        }
        None => {
            let slice = tys.list(list).map_err(|_| OutlineError::Ty(TyError::ListNotInRecord(list)))?;
            for &t in slice.iter().rev() {
                stack.push(t);
            }
        }
    }
    Ok(())
}

fn hash_structural_list(
    h: &mut StableHasher,
    body: Option<BodyRef<'_>>,
    tys: PTys<'_>,
    list: List,
) -> Result<(), OutlineError> using alloc: Alloc<'_> {
    h.u32(list.len);
    if list.len == 0 {
        return Ok(());
    }
    match body {
        Some(b) => {
            let r = b.ty_list(&tys, list)?;
            for t in r.iter() {
                hash_structural_ty_in(h, body, tys, t)?;
            }
        }
        None => {
            let slice = tys.list(list).map_err(|_| OutlineError::Ty(TyError::ListNotInRecord(list)))?;
            for &t in slice {
                hash_structural_ty_in(h, body, tys, t)?;
            }
        }
    }
    Ok(())
}

fn hash_operand(h: &mut StableHasher, op: Operand) {
    match op {
        Operand::Copy(p) => {
            h.tag(0);
            h.u32(p.0);
        }
        Operand::Move(p) => {
            h.tag(1);
            h.u32(p.0);
        }
        Operand::Const(c) => {
            h.tag(2);
            h.u32(c.0);
        }
    }
}

fn hash_unwind(h: &mut StableHasher, u: Unwind) {
    match u {
        Unwind::Continue => h.tag(0),
        Unwind::Cleanup(b) => {
            h.tag(1);
            h.u32(b.0);
        }
        Unwind::Unreachable => h.tag(2),
        Unwind::Terminate => h.tag(3),
    }
}

fn hash_stmt_kind(
    h: &mut StableHasher,
    body: BodyRef<'_>,
    tys: PTys<'_>,
    kind: StmtKind,
) -> Result<(), OutlineError> using alloc: Alloc<'_> {
    match kind {
        StmtKind::Assign { dest, value } => {
            h.tag(1);
            h.u32(dest.0);
            match value {
                Value::Use(op) => {
                    h.tag(0);
                    hash_operand(h, op);
                }
                Value::Borrow { kind, place, loan } => {
                    h.tag(1);
                    h.tag(kind as u8);
                    h.u32(place.0);
                    h.u32(loan.0);
                }
                Value::RawAddr { mutbl, place } => {
                    h.tag(2);
                    h.tag(mutbl as u8);
                    h.u32(place.0);
                }
                Value::Binary { op, lhs, rhs } => {
                    h.tag(3);
                    h.tag(op as u8);
                    hash_operand(h, lhs);
                    hash_operand(h, rhs);
                }
                Value::CheckedBinary { op, lhs, rhs } => {
                    h.tag(4);
                    h.tag(op as u8);
                    hash_operand(h, lhs);
                    hash_operand(h, rhs);
                }
                Value::Unary { op, operand } => {
                    h.tag(5);
                    h.tag(op as u8);
                    hash_operand(h, operand);
                }
                Value::Cast { kind, operand, ty } => {
                    h.tag(6);
                    h.tag(kind as u8);
                    hash_operand(h, operand);
                    hash_structural_ty_in(h, Some(body), tys, ty)?;
                }
                Value::Aggregate { kind, ty, operands } => {
                    h.tag(7);
                    match kind {
                        AggregateKind::Tuple => h.tag(0),
                        AggregateKind::Array => h.tag(1),
                        AggregateKind::Adt(v) => {
                            h.tag(2);
                            h.u32(v);
                        }
                        AggregateKind::Closure => h.tag(3),
                        AggregateKind::Coroutine => h.tag(4),
                    }
                    hash_structural_ty_in(h, Some(body), tys, ty)?;
                    h.u32(operands.len());
                    for i in operands.start..operands.end {
                        hash_operand(h, body.operand(i)?);
                    }
                }
                Value::Repeat { operand, count } => {
                    h.tag(8);
                    hash_operand(h, operand);
                    h.u32(count.0);
                }
                Value::Len(p) => {
                    h.tag(9);
                    h.u32(p.0);
                }
                Value::Discriminant(p) => {
                    h.tag(10);
                    h.u32(p.0);
                }
                Value::SizeOf(ty) => {
                    h.tag(11);
                    hash_structural_ty_in(h, Some(body), tys, ty)?;
                }
                Value::AlignOf(ty) => {
                    h.tag(12);
                    hash_structural_ty_in(h, Some(body), tys, ty)?;
                }
                Value::ThreadLocalAddr(c) => {
                    h.tag(13);
                    h.u32(c.0);
                }
                Value::OffsetOf { ty, fields_start, fields_len } => {
                    h.tag(14);
                    hash_structural_ty_in(h, Some(body), tys, ty)?;
                    h.u32(fields_len);
                    for step in 0..fields_len {
                        let name = body.offset_of_field(fields_start, fields_len, step)?;
                        h.u64(name.0);
                    }
                }
                Value::FormatArgs { template, args } => {
                    h.tag(15);
                    h.u32(template);
                    h.u32(args.len());
                    for i in args.start..args.end {
                        hash_operand(h, body.operand(i)?);
                    }
                }
            }
        }
        StmtKind::StorageLive(l) => {
            h.tag(2);
            h.u32(l.0);
        }
        StmtKind::StorageDead(l) => {
            h.tag(3);
            h.u32(l.0);
        }
        StmtKind::Activate(loan) => {
            h.tag(4);
            h.u32(loan.0);
        }
        StmtKind::FakeRead(p) => {
            h.tag(5);
            h.u32(p.0);
        }
        StmtKind::SetDiscriminant { place, variant } => {
            h.tag(6);
            h.u32(place.0);
            h.u32(variant);
        }
        StmtKind::Deinit(p) => {
            h.tag(7);
            h.u32(p.0);
        }
        StmtKind::Defer(b) => {
            h.tag(8);
            h.u32(b.0);
        }
        StmtKind::Assume(op) => {
            h.tag(9);
            hash_operand(h, op);
        }
        StmtKind::Goto(b) => {
            h.tag(10);
            h.u32(b.0);
        }
        StmtKind::Switch { on, cases, otherwise } => {
            h.tag(11);
            hash_operand(h, on);
            h.u32(cases.len());
            for i in cases.start..cases.end {
                let (val, target) = body.case(i)?;
                h.u64(val as u64);
                h.u64((val >> 64) as u64);
                h.u32(target.0);
            }
            h.u32(otherwise.0);
        }
        StmtKind::Call { callee, args, dest, target, unwind } => {
            h.tag(12);
            h.u32(callee.0);
            h.u32(args.len());
            for i in args.start..args.end {
                hash_operand(h, body.operand(i)?);
            }
            h.u32(dest.map_or(NONE, |p| p.0));
            h.u32(target.map_or(NONE, |b| b.0));
            hash_unwind(h, unwind);
        }
        StmtKind::Drop { place, target, unwind } => {
            h.tag(13);
            h.u32(place.0);
            h.u32(target.0);
            hash_unwind(h, unwind);
        }
        StmtKind::Assert { cond, expected, kind, msg, target, unwind } => {
            h.tag(14);
            hash_operand(h, cond);
            h.tag(u8::from(expected));
            match kind {
                crate::body::AssertKind::Overflow(op) => {
                    h.tag(0);
                    h.tag(op as u8);
                }
                crate::body::AssertKind::OverflowNeg => h.tag(1),
                crate::body::AssertKind::Bounds => h.tag(2),
                crate::body::AssertKind::DivisionByZero => h.tag(3),
                crate::body::AssertKind::RemainderByZero => h.tag(4),
                crate::body::AssertKind::ResumedAfterReturn => h.tag(5),
                crate::body::AssertKind::ResumedAfterPanic => h.tag(6),
            }
            h.u32(msg.len());
            for i in msg.start..msg.end {
                hash_operand(h, body.operand(i)?);
            }
            h.u32(target.0);
            hash_unwind(h, unwind);
        }
        StmtKind::Suspend { resume, cancel } => {
            h.tag(15);
            h.u32(resume.0);
            h.u32(cancel.0);
        }
        StmtKind::Cancelled => h.tag(16),
        StmtKind::Return => h.tag(17),
        StmtKind::Unreachable => h.tag(18),
        StmtKind::Resume => h.tag(19),
        StmtKind::Terminate => h.tag(20),
        StmtKind::InlineAsm { asm, operands, target, unwind } => {
            h.tag(21);
            h.u32(asm);
            h.u32(operands.len());
            h.u32(target.map_or(NONE, |b| b.0));
            hash_unwind(h, unwind);
        }
        StmtKind::TailCall { callee, args } => {
            h.tag(22);
            h.u32(callee.0);
            h.u32(args.len());
        }
        StmtKind::Do { operand, dest, resume, cancel } => {
            h.tag(23);
            hash_operand(h, operand);
            h.u32(dest.0);
            h.u32(resume.0);
            h.u32(cancel.0);
        }
    }
    Ok(())
}

/// Bitset helpers over flat `u64` word arrays.
#[inline]
fn bit_set(words: &mut [u64], idx: usize) {
    words[idx >> 6] |= 1u64 << (idx & 63);
}

#[inline]
fn bit_get(words: &[u64], idx: usize) -> bool {
    (words[idx >> 6] & (1u64 << (idx & 63))) != 0
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ExitKind {
    /// Region diverges (no normal exit and no `Return`).
    Diverge,
    /// Region returns directly from the function (`Return`, no other normal exit).
    DirectReturn,
    /// Region exits normally to a single external block `X`.
    SingleExit(Block),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum UnwindExit {
    /// No unwinding path leaves the region (or only `Terminate`/`Unreachable`).
    None,
    /// Unwinds directly out of the enclosing function (`Unwind::Continue` / `Resume`).
    Continue,
    /// All external unwind edges target a single external cleanup block `C`.
    Cleanup(Block),
}

struct SelectedRegion<'a> {
    entry: Block,
    blocks: Guarded<'a, CapVec<Block>>,
    exit: ExitKind,
    unwind_exit: UnwindExit,
    live_ins: Guarded<'a, CapVec<(Local, bool)>>, // (local, pass_by_copy)
    live_out: Option<Local>,
    stmts_count: u32,
    is_cold_suffix: bool,
}

/// Analyzes verified generic MIR `body` (with type table `tys`) and outlines maximal
/// param-independent single-entry concrete regions into standalone monomorphic [`Body`] helpers
/// with deterministic content-addressed [`ItemKey`]s.
///
/// Always preserves exact Rust semantics, drop order, unwind cleanup, and item-relative spans.
pub fn outline_monomorphic_regions<A: Allocator + Copy>(
    owner: ItemKey,
    verified: Verified<'_>,
    tys: PTys<'_>,
    opts: &OutlineOpts<'_>,
    alloc: A,
) -> Result<OutlineResult<A>, OutlineError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    let backing = alloc;
    with alloc = cap_alloc {
        outline_monomorphic_regions_in(owner, verified, tys, opts, backing)
    }
}

fn outline_monomorphic_regions_in<A: Allocator + Copy>(
    owner: ItemKey,
    verified: Verified<'_>,
    tys: PTys<'_>,
    opts: &OutlineOpts<'_>,
    backing: A,
) -> Result<OutlineResult<A>, OutlineError> using alloc: Alloc<'_> {
    let body = verified.body();
    let n_locals = body.locals() as usize;
    let n_blocks = body.blocks() as usize;

    // 1. Compute local concreteness (always computed for stats, even if we bail out early).
    let mut local_concrete = guard(CapVec::<u8>::new(), alloc);
    local_concrete.0.resize(n_locals, 0);
    let mut local_copy = guard(CapVec::<u8>::new(), alloc);
    local_copy.0.resize(n_locals, 0);
    for i in 0..n_locals {
        let decl = verified.local(Local(i as u32));
        if is_concrete_ty_in_ptys_in(Some(body), tys, decl.ty, Some(owner))? {
            local_concrete.0[i] = 1;
            if is_trivially_copy_ty_in_ptys_in(Some(body), tys, decl.ty)? {
                local_copy.0[i] = 1;
            }
        }
    }
    // DropFlag(of) inherits param-dependence from `of` (and `verify` requires `of < i`).
    for i in 0..n_locals {
        if let LocalKind::DropFlag(of) = verified.local(Local(i as u32)).kind
            && local_concrete.0[of.index()] == 0
        {
            local_concrete.0[i] = 0;
            local_copy.0[i] = 0;
        }
    }

    let concrete_locals = local_concrete.0.iter().filter(|&&b| b != 0).count() as u32;
    let generic_locals = (n_locals as u32).saturating_sub(concrete_locals);

    let mut stats = OutlineStats {
        outlined_regions: 0,
        cold_regions: 0,
        total_stmts_outlined: 0,
        total_blocks_outlined: 0,
        generic_locals,
        concrete_locals,
    };

    // Fast bailouts: non-generic, non-Rust ABI, inline-for, #[track_caller], or empty.
    if opts.generic_param_count == 0
        || !opts.is_rust_abi
        || opts.has_inline_for
        || opts.is_track_caller
        || n_blocks == 0
    {
        let cloned = clone_body(verified, tys, backing)?;
        return Ok(OutlineResult { thunk: cloned, regions: Vec::new_in(backing), stats });
    }

    // 2. Constant, place, callee, and block concreteness.
    let n_consts = body.consts() as usize;
    let mut const_concrete = guard(CapVec::<u8>::new(), alloc);
    const_concrete.0.resize(n_consts, 0);
    for i in 0..n_consts {
        let decl = verified.konst(Const(i as u32));
        if is_concrete_ty_in_ptys_in(Some(body), tys, decl.ty, Some(owner))?
            && is_concrete_const_kind(body, tys, decl.kind, owner)?
        {
            const_concrete.0[i] = 1;
        }
    }

    let n_places = body.places() as usize;
    let mut place_concrete = guard(CapVec::<u8>::new(), alloc);
    place_concrete.0.resize(n_places, 0);
    for i in 0..n_places {
        let row = verified.place(Place(i as u32));
        let parent_ok = match row.parent {
            None => local_concrete.0[row.local.index()] != 0,
            Some(p) => place_concrete.0[p.index()] != 0,
        };
        let proj_ok = match row.proj {
            None | Some(Proj::Deref | Proj::DerefBox | Proj::ConstIndex { .. } | Proj::Subslice { .. } | Proj::Downcast(_)) => true,
            Some(Proj::Field { ty, .. }) => is_concrete_ty_in_ptys_in(Some(body), tys, ty, Some(owner))?,
            Some(Proj::Index(idx)) => local_concrete.0[idx.index()] != 0,
        };
        if parent_ok && proj_ok {
            place_concrete.0[i] = 1;
        }
    }

    let n_callees = body.callees() as usize;
    let mut callee_concrete = guard(CapVec::<u8>::new(), alloc);
    callee_concrete.0.resize(n_callees, 0);
    for i in 0..n_callees {
        let c = verified.callee(crate::body::CalleeId(i as u32));
        if is_concrete_callee(body, tys, c, owner, opts.reflection_items, &place_concrete.0, &const_concrete.0)? {
            callee_concrete.0[i] = 1;
        }
    }

    let mut block_concrete = guard(CapVec::<u8>::new(), alloc);
    block_concrete.0.resize(n_blocks, 1);
    for b in 0..n_blocks {
        let br = verified.block(Block(b as u32));
        for s in br.stmts.start..br.stmts.end {
            let row = verified.stmt(Stmt(s));
            if !is_stmt_concrete(
                verified,
                tys,
                row.kind,
                owner,
                &local_concrete.0,
                &place_concrete.0,
                &const_concrete.0,
                &callee_concrete.0,
            )? {
                block_concrete.0[b] = 0;
                break;
            }
        }
    }

    // 3. Build CFG edges (CSR flat tables) & per-block dataflow sets.
    let mut succ_off = guard(CapVec::<u32>::new(), alloc);
    let mut succ_dst = guard(CapVec::<(Block, Edge)>::new(), alloc);
    let mut pred_cnt = guard(CapVec::<u32>::new(), alloc);
    pred_cnt.0.resize(n_blocks, 0);

    for b in 0..n_blocks {
        succ_off.0.push(succ_dst.0.len() as u32);
        let br = verified.block(Block(b as u32));
        let term = verified.stmt(Stmt(br.stmts.end - 1)).kind;
        body.for_each_edge(&term, |dst, edge| {
            succ_dst.0.push((dst, edge));
            pred_cnt.0[dst.index()] += 1;
        })?;
    }
    succ_off.0.push(succ_dst.0.len() as u32);

    let mut pred_off = guard(CapVec::<u32>::new(), alloc);
    let mut total_preds = 0u32;
    for &c in pred_cnt.0.iter() {
        pred_off.0.push(total_preds);
        total_preds += c;
    }
    pred_off.0.push(total_preds);
    let mut pred_src = guard(CapVec::<(Block, Edge)>::new(), alloc);
    pred_src.0.resize(total_preds as usize, (Block(0), Edge::Normal));
    let mut pred_cur = guard(CapVec::<u32>::new(), alloc);
    pred_cur.0.extend_from_slice(&pred_off.0[..n_blocks]);
    for b in 0..n_blocks {
        for &(dst, edge) in &succ_dst.0[succ_off.0[b] as usize..succ_off.0[b + 1] as usize] {
            let slot = pred_cur.0[dst.index()] as usize;
            pred_src.0[slot] = (Block(b as u32), edge);
            pred_cur.0[dst.index()] += 1;
        }
    }

    // Per-block dataflow bitsets: `use_set`, `def_set`, `write_set`, `drop_set`, `addr_set`, `mut_or_move_set`.
    let words = n_locals.div_ceil(64).max(1);
    let mut blk_use = guard(CapVec::<u64>::new(), alloc);
    let mut blk_def = guard(CapVec::<u64>::new(), alloc);
    let mut blk_write = guard(CapVec::<u64>::new(), alloc);
    let mut blk_drop = guard(CapVec::<u64>::new(), alloc);
    let mut blk_addr = guard(CapVec::<u64>::new(), alloc);
    let mut blk_mut_or_move = guard(CapVec::<u64>::new(), alloc);
    let mut blk_any_ref = guard(CapVec::<u64>::new(), alloc);
    blk_use.0.resize(n_blocks * words, 0);
    blk_def.0.resize(n_blocks * words, 0);
    blk_write.0.resize(n_blocks * words, 0);
    blk_drop.0.resize(n_blocks * words, 0);
    blk_addr.0.resize(n_blocks * words, 0);
    blk_mut_or_move.0.resize(n_blocks * words, 0);
    blk_any_ref.0.resize(n_blocks * words, 0);

    for b in 0..n_blocks {
        let base = b * words;
        let br = verified.block(Block(b as u32));
        for s in br.stmts.start..br.stmts.end {
            let kind = verified.stmt(Stmt(s)).kind;
            collect_stmt_effects(
                verified,
                kind,
                &mut blk_use.0[base..base + words],
                &mut blk_def.0[base..base + words],
                &mut blk_write.0[base..base + words],
                &mut blk_drop.0[base..base + words],
                &mut blk_addr.0[base..base + words],
                &mut blk_mut_or_move.0[base..base + words],
                &mut blk_any_ref.0[base..base + words],
            );
        }
    }

    // Backward liveness across ALL edges (normal + unwind) to fixpoint.
    let mut live_in = guard(CapVec::<u64>::new(), alloc);
    let mut live_out = guard(CapVec::<u64>::new(), alloc);
    live_in.0.resize(n_blocks * words, 0);
    live_out.0.resize(n_blocks * words, 0);
    for _iter in 0..MAX_LIVENESS_ITERS {
        let mut changed = false;
        for b in (0..n_blocks).rev() {
            let base = b * words;
            for w in 0..words {
                let mut out_w = 0u64;
                for &(dst, _) in &succ_dst.0[succ_off.0[b] as usize..succ_off.0[b + 1] as usize] {
                    out_w |= live_in.0[dst.index() * words + w];
                }
                live_out.0[base + w] = out_w;
                let in_w = blk_use.0[base + w] | (out_w & !blk_def.0[base + w]);
                if in_w != live_in.0[base + w] {
                    live_in.0[base + w] = in_w;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 4. Discover disjoint maximal single-entry concrete regions.
    let mut claimed = guard(CapVec::<u8>::new(), alloc);
    claimed.0.resize(n_blocks, 0);
    let mut selected = guard(CapVec::<SelectedRegion<'_>>::new(), alloc);

    // Traverse blocks in RPO order from Block(0) so outer maximal regions are considered before
    // any nested sub-regions.
    let rpo = compute_rpo(n_blocks, &succ_off.0, &succ_dst.0);

    for &entry in rpo.0.iter() {
        let e_idx = entry.index();
        if claimed.0[e_idx] != 0
            || block_concrete.0[e_idx] == 0
            || verified.block(entry).kind != BlockKind::Normal
        {
            continue;
        }
        // Avoid trivial re-outlining of an entry block that is already a single call to a helper
        // followed by return.
        if e_idx == 0 && is_trivial_thunk(verified) {
            continue;
        }

        let Some(candidate) = try_build_region(
            verified,
            entry,
            &block_concrete.0,
            &claimed.0,
            &succ_off.0,
            &succ_dst.0,
            &pred_off.0,
            &pred_src.0,
            &live_in.0,
            &blk_write.0,
            &blk_drop.0,
            &blk_addr.0,
            &blk_mut_or_move.0,
            &blk_any_ref.0,
            &local_concrete.0,
            &local_copy.0,
            words,
            opts,
            tys,
        )?
        else {
            continue;
        };

        for &b in candidate.blocks.0.iter() {
            claimed.0[b.index()] = 1;
        }
        selected.0.push(candidate);
    }

    if selected.0.is_empty() {
        let cloned = clone_body(verified, tys, backing)?;
        return Ok(OutlineResult { thunk: cloned, regions: Vec::new_in(backing), stats });
    }

    // 5. Build each standalone verified monomorphic helper body + compute its deterministic key.
    let mut regions: Vec<OutlinedRegion<A>, A> = Vec::with_capacity_in(selected.0.len(), backing);
    for (idx, sel) in selected.0.iter().enumerate() {
        let region_index = idx as u32;
        let built = build_outlined_region(owner, region_index, verified, tys, sel, backing)?;
        stats.outlined_regions += 1;
        if built.is_cold_suffix {
            stats.cold_regions += 1;
        }
        stats.total_stmts_outlined += built.stmts_outlined;
        stats.total_blocks_outlined += built.blocks_outlined;
        regions.push(built);
    }

    // 6. Rewrite generic entry thunk calling each outlined helper by its deterministic `ItemKey`.
    let thunk = build_rewritten_thunk(verified, tys, &selected.0, &regions, backing)?;
    Ok(OutlineResult { thunk, regions, stats })
}

fn is_trivial_thunk(v: Verified<'_>) -> bool {
    let b0 = v.block(Block(0));
    if v.blocks() <= 2 && b0.stmts.len() <= 2 {
        let term = v.stmt(Stmt(b0.stmts.end - 1)).kind;
        if matches!(term, StmtKind::Call { .. }) {
            return true;
        }
    }
    false
}

fn compute_rpo<'a>(
    n_blocks: usize,
    succ_off: &[u32],
    succ_dst: &[(Block, Edge)],
) -> Guarded<'a, CapVec<Block>> using alloc: Alloc<'a> {
    let mut visited = guard(CapVec::<u8>::new(), alloc);
    visited.0.resize(n_blocks, 0);
    let mut post = guard(CapVec::<Block>::with_capacity(n_blocks), alloc);
    let mut stack = guard(CapVec::<(usize, usize)>::new(), alloc);
    if n_blocks > 0 {
        visited.0[0] = 1;
        stack.0.push((0, succ_off[0] as usize));
    }
    while let Some((b, edge_idx)) = stack.0.pop() {
        let end = succ_off[b + 1] as usize;
        if edge_idx < end {
            stack.0.push((b, edge_idx + 1));
            let next = succ_dst[edge_idx].0.index();
            if visited.0[next] == 0 {
                visited.0[next] = 1;
                stack.0.push((next, succ_off[next] as usize));
            }
        } else {
            post.0.push(Block(b as u32));
        }
    }
    post.0.reverse();
    post
}

#[expect(clippy::too_many_arguments, reason = "pure sans-IO region validator taking precomputed CFG and bitset slices")]
fn try_build_region<'a>(
    v: Verified<'_>,
    entry: Block,
    block_concrete: &[u8],
    claimed: &[u8],
    succ_off: &[u32],
    succ_dst: &[(Block, Edge)],
    pred_off: &[u32],
    pred_src: &[(Block, Edge)],
    live_in: &[u64],
    blk_write: &[u64],
    blk_drop: &[u64],
    blk_addr: &[u64],
    blk_mut_or_move: &[u64],
    blk_any_ref: &[u64],
    local_concrete: &[u8],
    local_copy: &[u8],
    words: usize,
    opts: &OutlineOpts<'_>,
    tys: PTys<'_>,
) -> Result<Option<SelectedRegion<'a>>, OutlineError> using alloc: Alloc<'a> {
    let n_blocks = v.blocks() as usize;
    let n_locals = v.locals() as usize;

    // Step A: Flood-fill concrete unclaimed blocks reachable from `entry`.
    let mut in_region = guard(CapVec::<u8>::new(), alloc);
    in_region.0.resize(n_blocks, 0);
    let mut queue = guard(CapVec::<Block>::new(), alloc);
    in_region.0[entry.index()] = 1;
    queue.0.push(entry);
    let mut q_head = 0usize;
    while q_head < queue.0.len() {
        let cur = queue.0[q_head];
        q_head += 1;
        for &(dst, _) in &succ_dst[succ_off[cur.index()] as usize..succ_off[cur.index() + 1] as usize] {
            let d = dst.index();
            if in_region.0[d] == 0 && block_concrete[d] != 0 && claimed[d] == 0 {
                in_region.0[d] = 1;
                queue.0.push(dst);
            }
        }
    }

    // Step B: Enforce Single-Entry (S1) by iteratively pruning any block `b != entry` that has a
    // predecessor outside `in_region`.
    loop {
        let mut pruned = false;
        for b in 0..n_blocks {
            if in_region.0[b] == 0 || b == entry.index() {
                continue;
            }
            let preds = &pred_src[pred_off[b] as usize..pred_off[b + 1] as usize];
            if preds.iter().any(|&(src, _)| in_region.0[src.index()] == 0) {
                in_region.0[b] = 0;
                pruned = true;
            }
        }
        if !pruned {
            break;
        }
    }

    // Prune blocks no longer reachable from `entry` after step B.
    let mut reach = guard(CapVec::<u8>::new(), alloc);
    reach.0.resize(n_blocks, 0);
    let mut blocks = guard(CapVec::<Block>::new(), alloc);
    reach.0[entry.index()] = 1;
    blocks.0.push(entry);
    let mut r_head = 0usize;
    while r_head < blocks.0.len() {
        let cur = blocks.0[r_head];
        r_head += 1;
        for &(dst, _) in &succ_dst[succ_off[cur.index()] as usize..succ_off[cur.index() + 1] as usize] {
            let d = dst.index();
            if in_region.0[d] != 0 && reach.0[d] == 0 {
                reach.0[d] = 1;
                blocks.0.push(dst);
            }
        }
    }
    in_region.0.clear();
    in_region.0.extend_from_slice(&reach.0);

    // Step C: Check normal exits (S3) & unwind exits (S4).
    let mut has_return = false;
    let mut normal_exit: Option<Block> = None;
    let mut unwind_exit = UnwindExit::None;
    let mut stmts_count = 0u32;

    for &b in blocks.0.iter() {
        let br = v.block(b);
        stmts_count += br.stmts.len();
        let term = v.stmt(Stmt(br.stmts.end - 1)).kind;
        if matches!(term, StmtKind::Return) {
            has_return = true;
        }
        if br.kind == BlockKind::Cleanup && matches!(term, StmtKind::Resume) {
            match unwind_exit {
                UnwindExit::None | UnwindExit::Continue => unwind_exit = UnwindExit::Continue,
                UnwindExit::Cleanup(_) => return Ok(None),
            }
        }
        if br.kind == BlockKind::Normal {
            let term_unwind = match term {
                StmtKind::Call { unwind, .. }
                | StmtKind::Drop { unwind, .. }
                | StmtKind::Assert { unwind, .. } => Some(unwind),
                _ => None,
            };
            if let Some(Unwind::Continue) = term_unwind {
                match unwind_exit {
                    UnwindExit::None | UnwindExit::Continue => unwind_exit = UnwindExit::Continue,
                    UnwindExit::Cleanup(_) => return Ok(None),
                }
            }
        }
        for &(dst, edge) in &succ_dst[succ_off[b.index()] as usize..succ_off[b.index() + 1] as usize] {
            if in_region.0[dst.index()] != 0 {
                continue;
            }
            if edge == Edge::Unwind || br.kind == BlockKind::Cleanup {
                match unwind_exit {
                    UnwindExit::None => unwind_exit = UnwindExit::Cleanup(dst),
                    UnwindExit::Cleanup(prev) if prev == dst => {}
                    _ => return Ok(None),
                }
            } else {
                match normal_exit {
                    None => normal_exit = Some(dst),
                    Some(prev) if prev == dst => {}
                    Some(_) => return Ok(None),
                }
            }
        }
    }

    let exit = match (has_return, normal_exit) {
        (false, None) => ExitKind::Diverge,
        (true, None) => {
            if local_concrete[0] == 0 {
                return Ok(None);
            }
            ExitKind::DirectReturn
        }
        (false, Some(x)) => ExitKind::SingleExit(x),
        (true, Some(_)) => return Ok(None),
    };

    let is_cold_suffix = matches!(exit, ExitKind::Diverge);
    let blocks_count = blocks.0.len() as u32;
    if is_cold_suffix {
        if stmts_count < opts.min_cold_stmts && blocks_count < opts.min_cold_blocks {
            return Ok(None);
        }
    } else if stmts_count < opts.min_stmts && blocks_count < opts.min_blocks {
        return Ok(None);
    }

    // Step D: Aggregate bitsets inside vs outside `R`.
    let mut reg_ref = guard(CapVec::<u64>::new(), alloc);
    let mut reg_write = guard(CapVec::<u64>::new(), alloc);
    let mut reg_drop = guard(CapVec::<u64>::new(), alloc);
    let mut reg_addr = guard(CapVec::<u64>::new(), alloc);
    let mut reg_mut_or_move = guard(CapVec::<u64>::new(), alloc);
    let mut out_addr = guard(CapVec::<u64>::new(), alloc);
    reg_ref.0.resize(words, 0);
    reg_write.0.resize(words, 0);
    reg_drop.0.resize(words, 0);
    reg_addr.0.resize(words, 0);
    reg_mut_or_move.0.resize(words, 0);
    out_addr.0.resize(words, 0);

    for b in 0..n_blocks {
        let base = b * words;
        if in_region.0[b] != 0 {
            for w in 0..words {
                reg_ref.0[w] |= blk_any_ref[base + w];
                reg_write.0[w] |= blk_write[base + w];
                reg_drop.0[w] |= blk_drop[base + w];
                reg_addr.0[w] |= blk_addr[base + w];
                reg_mut_or_move.0[w] |= blk_mut_or_move[base + w];
            }
        } else {
            for w in 0..words {
                out_addr.0[w] |= blk_addr[base + w];
            }
        }
    }

    // Step E: Loan containment check (no loan crosses the region boundary).
    for i in 0..v.loans() {
        let loan = v.loan(Loan(i));
        let loan_in = in_region.0[v.block_of(loan.at).index()] != 0;
        let place_local = v.place(loan.place).local.index();
        if loan_in && bit_get(&out_addr.0, place_local) {
            return Ok(None);
        }
    }
    for b in 0..n_blocks {
        let b_in = in_region.0[b] != 0;
        let br = v.block(Block(b as u32));
        for s in br.stmts.start..br.stmts.end {
            if let StmtKind::Activate(loan) = v.stmt(Stmt(s)).kind {
                let issued_in = in_region.0[v.block_of(v.loan(loan).at).index()] != 0;
                if b_in != issued_in {
                    return Ok(None);
                }
            }
        }
    }

    // Step F: Live-in and live-out soundness (S5).
    let entry_live = &live_in[entry.index() * words..(entry.index() + 1) * words];
    let exit_live: Option<&[u64]> = match exit {
        ExitKind::SingleExit(x) => Some(&live_in[x.index() * words..(x.index() + 1) * words]),
        ExitKind::Diverge | ExitKind::DirectReturn => None,
    };
    let unwind_live: Option<&[u64]> = match unwind_exit {
        UnwindExit::Cleanup(c) => Some(&live_in[c.index() * words..(c.index() + 1) * words]),
        UnwindExit::None | UnwindExit::Continue => None,
    };

    // No local written inside `R` may be live on unwind `C`.
    if let Some(ul) = unwind_live {
        for w in 0..words {
            if (reg_write.0[w] & ul[w]) != 0 {
                return Ok(None);
            }
        }
    }

    // No local whose address is taken outside `R` may be directly referenced inside `R`.
    for w in 0..words {
        if (reg_ref.0[w] & out_addr.0[w]) != 0 {
            return Ok(None);
        }
    }

    // Determine live-out local.
    let live_out = match exit {
        ExitKind::Diverge => None,
        ExitKind::DirectReturn => Some(Local(0)),
        ExitKind::SingleExit(_) => {
            let xl = exit_live.unwrap();
            let mut found_out: Option<Local> = None;
            for l in 0..n_locals {
                if bit_get(&reg_write.0, l) && bit_get(xl, l) {
                    if found_out.is_some() {
                        // Multiple live-out locals: reject to stay simple & sound.
                        return Ok(None);
                    }
                    if local_concrete[l] == 0 {
                        return Ok(None);
                    }
                    found_out = Some(Local(l as u32));
                }
            }
            found_out
        }
    };

    // Determine live-in locals (locals live at `entry` that are actually referenced in `R`).
    let mut live_ins = guard(CapVec::<(Local, bool)>::new(), alloc);
    for l in 0..n_locals {
        if !bit_get(entry_live, l) || !bit_get(&reg_ref.0, l) {
            continue;
        }
        if local_concrete[l] == 0 {
            return Ok(None);
        }
        if matches!(v.local(Local(l as u32)).kind, LocalKind::DropFlag(_)) {
            return Ok(None);
        }
        let live_after_normal = exit_live.is_some_and(|xl| bit_get(xl, l)) && live_out != Some(Local(l as u32));
        let live_after_unwind = unwind_live.is_some_and(|ul| bit_get(ul, l));
        let live_after = live_after_normal || live_after_unwind;

        let is_copy = local_copy[l] != 0;
        if live_after {
            // Caller still needs `l` after the helper returns or unwinds:
            // must be Copy and never mutated/moved/dropped inside `R`.
            if !is_copy || bit_get(&reg_mut_or_move.0, l) || bit_get(&reg_drop.0, l) {
                return Ok(None);
            }
            live_ins.0.push((Local(l as u32), true));
        } else {
            // Dead after `R`: Copy passes by Copy, non-Copy passes by Move.
            live_ins.0.push((Local(l as u32), is_copy));
        }
        if live_ins.0.len() as u32 > opts.max_live_ins {
            return Ok(None);
        }
    }

    // Reject if a region-internal local has its address taken AND `live_out` could hold a
    // reference/pointer (prevents returning a reference to a helper stack slot).
    if let Some(out_l) = live_out {
        let out_ty = v.local(out_l).ty;
        let out_may_hold_ref = !is_scalar_non_ref_ty(v.body(), tys, out_ty)?;
        if out_may_hold_ref {
            for l in 0..n_locals {
                if bit_get(&reg_addr.0, l) && !live_ins.0.iter().any(|&(li, _)| li.index() == l) {
                    return Ok(None);
                }
            }
        }
    }

    // Ensure every DropFlag referenced in `R` has its target local also inside `R`.
    for l in 0..n_locals {
        if bit_get(&reg_ref.0, l)
            && let LocalKind::DropFlag(of) = v.local(Local(l as u32)).kind
            && !bit_get(&reg_ref.0, of.index())
        {
            return Ok(None);
        }
    }

    Ok(Some(SelectedRegion {
        entry,
        blocks,
        exit,
        unwind_exit,
        live_ins,
        live_out,
        stmts_count,
        is_cold_suffix,
    }))
}

fn is_scalar_non_ref_ty(
    body: BodyRef<'_>,
    tys: PTys<'_>,
    ty: PTy,
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    let mut stack = guard(CapVec::<PTy>::new(), alloc);
    stack.0.push(ty);
    let mut steps = 0usize;
    while let Some(cur) = stack.0.pop() {
        steps += 1;
        if steps > MAX_TYPE_WALK_NODES {
            return Err(OutlineError::TypeWalkCap);
        }
        match body.ty(&tys, cur)? {
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Never => {}
            PNode::Tuple(l) => push_list(Some(body), tys, l, &mut stack.0)?,
            PNode::Array(elem, _) => stack.0.push(elem),
            PNode::Pat(base, _) => stack.0.push(base),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn is_concrete_const_kind(
    body: BodyRef<'_>,
    tys: PTys<'_>,
    kind: ConstKind,
    owner: ItemKey,
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    match kind {
        ConstKind::Scalar { .. } | ConstKind::Bytes { .. } | ConstKind::CStr { .. } | ConstKind::StaticAddr(_) => Ok(true),
        ConstKind::Item { args, .. } | ConstKind::FnItem { args, .. } => {
            list_is_concrete(body, tys, args, owner)
        }
        ConstKind::Param(_) | ConstKind::Promoted(_) | ConstKind::Anon(_) => Ok(false),
    }
}

fn list_is_concrete(
    body: BodyRef<'_>,
    tys: PTys<'_>,
    list: List,
    owner: ItemKey,
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    if list.len == 0 {
        return Ok(true);
    }
    let r = body.ty_list(&tys, list)?;
    for t in r.iter() {
        if !is_concrete_ty_in_ptys_in(Some(body), tys, t, Some(owner))? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[expect(clippy::too_many_arguments, reason = "pure sans-IO callee concreteness check")]
fn is_concrete_callee(
    body: BodyRef<'_>,
    tys: PTys<'_>,
    callee: Callee,
    owner: ItemKey,
    reflection_items: &[ItemKey],
    place_concrete: &[u8],
    const_concrete: &[u8],
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    match callee {
        Callee::FnItem { key, args } | Callee::Method { key, args } | Callee::Intrinsic { key, args } => {
            if reflection_items.contains(&key) {
                return Ok(false);
            }
            list_is_concrete(body, tys, args, owner)
        }
        Callee::Value(op) => Ok(operand_concrete(op, place_concrete, const_concrete)),
    }
}

#[inline]
fn operand_concrete(op: Operand, place_concrete: &[u8], const_concrete: &[u8]) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) => place_concrete[p.index()] != 0,
        Operand::Const(c) => const_concrete[c.index()] != 0,
    }
}

#[expect(clippy::too_many_arguments, reason = "pure sans-IO statement concreteness check")]
fn is_stmt_concrete(
    v: Verified<'_>,
    tys: PTys<'_>,
    kind: StmtKind,
    owner: ItemKey,
    local_concrete: &[u8],
    place_concrete: &[u8],
    const_concrete: &[u8],
    callee_concrete: &[u8],
) -> Result<bool, OutlineError> using alloc: Alloc<'_> {
    let body = v.body();
    match kind {
        StmtKind::Assign { dest, value } => {
            if place_concrete[dest.index()] == 0 {
                return Ok(false);
            }
            match value {
                Value::Use(op) | Value::Unary { operand: op, .. } => {
                    Ok(operand_concrete(op, place_concrete, const_concrete))
                }
                Value::Borrow { place, .. }
                | Value::RawAddr { place, .. }
                | Value::Len(place)
                | Value::Discriminant(place) => Ok(place_concrete[place.index()] != 0),
                Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                    Ok(operand_concrete(lhs, place_concrete, const_concrete)
                        && operand_concrete(rhs, place_concrete, const_concrete))
                }
                Value::Cast { operand, ty, .. } => {
                    Ok(operand_concrete(operand, place_concrete, const_concrete)
                        && is_concrete_ty_in_ptys_in(Some(body), tys, ty, Some(owner))?)
                }
                Value::Aggregate { kind, ty, operands } => {
                    if matches!(kind, AggregateKind::Closure | AggregateKind::Coroutine) {
                        return Ok(false);
                    }
                    if !is_concrete_ty_in_ptys_in(Some(body), tys, ty, Some(owner))? {
                        return Ok(false);
                    }
                    for op in v.ops(operands) {
                        if !operand_concrete(op, place_concrete, const_concrete) {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Value::Repeat { operand, count } => {
                    Ok(operand_concrete(operand, place_concrete, const_concrete)
                        && const_concrete[count.index()] != 0)
                }
                Value::SizeOf(ty) | Value::AlignOf(ty) | Value::OffsetOf { ty, .. } => {
                    is_concrete_ty_in_ptys_in(Some(body), tys, ty, Some(owner))
                }
                Value::ThreadLocalAddr(c) => Ok(const_concrete[c.index()] != 0),
                Value::FormatArgs { .. } => Ok(false),
            }
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => Ok(local_concrete[l.index()] != 0),
        StmtKind::Activate(loan) => Ok(place_concrete[v.loan(loan).place.index()] != 0),
        StmtKind::FakeRead(p) | StmtKind::SetDiscriminant { place: p, .. } | StmtKind::Deinit(p) => {
            Ok(place_concrete[p.index()] != 0)
        }
        StmtKind::Assume(op) | StmtKind::Switch { on: op, .. } => {
            Ok(operand_concrete(op, place_concrete, const_concrete))
        }
        StmtKind::Goto(_) | StmtKind::Unreachable | StmtKind::Resume | StmtKind::Terminate => Ok(true),
        StmtKind::Return => Ok(local_concrete[0] != 0),
        StmtKind::Call { callee, args, dest, .. } => {
            if callee_concrete[callee.index()] == 0 {
                return Ok(false);
            }
            if let Some(d) = dest
                && place_concrete[d.index()] == 0
            {
                return Ok(false);
            }
            for op in v.ops(args) {
                if !operand_concrete(op, place_concrete, const_concrete) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        StmtKind::Drop { place, .. } => Ok(place_concrete[place.index()] != 0),
        StmtKind::Assert { cond, msg, .. } => {
            if !operand_concrete(cond, place_concrete, const_concrete) {
                return Ok(false);
            }
            for op in v.ops(msg) {
                if !operand_concrete(op, place_concrete, const_concrete) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        StmtKind::Defer(_)
        | StmtKind::Suspend { .. }
        | StmtKind::Cancelled
        | StmtKind::InlineAsm { .. }
        | StmtKind::TailCall { .. }
        | StmtKind::Do { .. } => Ok(false),
    }
}

#[expect(clippy::too_many_arguments, reason = "pure dataflow effect collector writing disjoint bitset slices")]
fn collect_stmt_effects(
    v: Verified<'_>,
    kind: StmtKind,
    use_s: &mut [u64],
    def_s: &mut [u64],
    write_s: &mut [u64],
    drop_s: &mut [u64],
    addr_s: &mut [u64],
    mut_or_move_s: &mut [u64],
    any_ref_s: &mut [u64],
) {
    let mark_place_read = |p: Place, is_move: bool, use_s: &mut [u64], def_s: &[u64], mut_or_move_s: &mut [u64], any_ref_s: &mut [u64]| {
        let mut cur = p;
        loop {
            let row = v.place(cur);
            if let Some(Proj::Index(idx)) = row.proj {
                let i = idx.index();
                bit_set(any_ref_s, i);
                if !bit_get(def_s, i) {
                    bit_set(use_s, i);
                }
            }
            match row.parent {
                Some(up) => cur = up,
                None => {
                    let l = row.local.index();
                    bit_set(any_ref_s, l);
                    if !bit_get(def_s, l) {
                        bit_set(use_s, l);
                    }
                    if is_move {
                        bit_set(mut_or_move_s, l);
                    }
                    break;
                }
            }
        }
    };

    let mark_op = |op: Operand, use_s: &mut [u64], def_s: &[u64], mut_or_move_s: &mut [u64], any_ref_s: &mut [u64]| match op {
        Operand::Copy(p) => mark_place_read(p, false, use_s, def_s, mut_or_move_s, any_ref_s),
        Operand::Move(p) => mark_place_read(p, true, use_s, def_s, mut_or_move_s, any_ref_s),
        Operand::Const(_) => {}
    };

    let mark_place_write = |p: Place, use_s: &mut [u64], def_s: &mut [u64], write_s: &mut [u64], mut_or_move_s: &mut [u64], any_ref_s: &mut [u64]| {
        let row = v.place(p);
        let l = row.local.index();
        bit_set(any_ref_s, l);
        bit_set(write_s, l);
        bit_set(mut_or_move_s, l);
        if row.depth == 0 {
            bit_set(def_s, l);
        } else {
            // Projected write reads the base place (e.g. `(*p).f = x` or `a[i] = x`).
            mark_place_read(p, true, use_s, def_s, mut_or_move_s, any_ref_s);
        }
    };

    match kind {
        StmtKind::Assign { dest, value } => {
            // Evaluate RHS before LHS definition.
            match value {
                Value::Use(op) | Value::Unary { operand: op, .. } | Value::Cast { operand: op, .. } => {
                    mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
                }
                Value::Borrow { kind: bkind, place, .. } => {
                    let is_mut = matches!(bkind, BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out);
                    mark_place_read(place, is_mut, use_s, def_s, mut_or_move_s, any_ref_s);
                    let root = v.place(place).local.index();
                    bit_set(addr_s, root);
                    if is_mut {
                        bit_set(write_s, root);
                    }
                }
                Value::RawAddr { mutbl, place } => {
                    let is_mut = mutbl == Mutbl::Mut;
                    mark_place_read(place, is_mut, use_s, def_s, mut_or_move_s, any_ref_s);
                    let root = v.place(place).local.index();
                    bit_set(addr_s, root);
                    if is_mut {
                        bit_set(write_s, root);
                    }
                }
                Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                    mark_op(lhs, use_s, def_s, mut_or_move_s, any_ref_s);
                    mark_op(rhs, use_s, def_s, mut_or_move_s, any_ref_s);
                }
                Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                    for op in v.ops(operands) {
                        mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
                    }
                }
                Value::Repeat { operand, .. } => {
                    mark_op(operand, use_s, def_s, mut_or_move_s, any_ref_s);
                }
                Value::Len(p) | Value::Discriminant(p) => {
                    mark_place_read(p, false, use_s, def_s, mut_or_move_s, any_ref_s);
                }
                Value::SizeOf(_) | Value::AlignOf(_) | Value::ThreadLocalAddr(_) | Value::OffsetOf { .. } => {}
            }
            mark_place_write(dest, use_s, def_s, write_s, mut_or_move_s, any_ref_s);
        }
        StmtKind::StorageLive(_) => {}
        StmtKind::StorageDead(l) => {
            bit_set(def_s, l.index());
        }
        StmtKind::Activate(loan) => {
            let root = v.place(v.loan(loan).place).local.index();
            bit_set(any_ref_s, root);
            bit_set(addr_s, root);
            bit_set(mut_or_move_s, root);
        }
        StmtKind::FakeRead(p) => mark_place_read(p, false, use_s, def_s, mut_or_move_s, any_ref_s),
        StmtKind::SetDiscriminant { place, .. } | StmtKind::Deinit(place) => {
            mark_place_write(place, use_s, def_s, write_s, mut_or_move_s, any_ref_s);
        }
        StmtKind::Assume(op) | StmtKind::Switch { on: op, .. } => {
            mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
        }
        StmtKind::Call { callee, args, dest, .. } => {
            if let Callee::Value(op) = v.callee(callee) {
                mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
            }
            for op in v.ops(args) {
                mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
            }
            if let Some(d) = dest {
                mark_place_write(d, use_s, def_s, write_s, mut_or_move_s, any_ref_s);
            }
        }
        StmtKind::Drop { place, .. } => {
            mark_place_read(place, true, use_s, def_s, mut_or_move_s, any_ref_s);
            let root = v.place(place).local.index();
            bit_set(drop_s, root);
        }
        StmtKind::Assert { cond, msg, .. } => {
            mark_op(cond, use_s, def_s, mut_or_move_s, any_ref_s);
            for op in v.ops(msg) {
                mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
            }
        }
        StmtKind::Return => {
            bit_set(any_ref_s, 0);
            if !bit_get(def_s, 0) {
                bit_set(use_s, 0);
            }
        }
        StmtKind::Do { operand, dest, .. } => {
            mark_op(operand, use_s, def_s, mut_or_move_s, any_ref_s);
            mark_place_write(dest, use_s, def_s, write_s, mut_or_move_s, any_ref_s);
        }
        StmtKind::TailCall { callee, args } => {
            if let Callee::Value(op) = v.callee(callee) {
                mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
            }
            for op in v.ops(args) {
                mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
            }
        }
        StmtKind::InlineAsm { operands, .. } => {
            for op in v.ops(operands) {
                mark_op(op, use_s, def_s, mut_or_move_s, any_ref_s);
            }
        }
        StmtKind::Defer(_)
        | StmtKind::Goto(_)
        | StmtKind::Suspend { .. }
        | StmtKind::Cancelled
        | StmtKind::Unreachable
        | StmtKind::Resume
        | StmtKind::Terminate => {}
    }
}

/// Builds a standalone verified monomorphic [`OutlinedRegion`] for `sel`.
fn build_outlined_region<A: Allocator + Copy>(
    owner: ItemKey,
    region_index: u32,
    v: Verified<'_>,
    tys: PTys<'_>,
    sel: &SelectedRegion<'_>,
    backing: A,
) -> Result<OutlinedRegion<A>, OutlineError> using alloc: Alloc<'_> {
    let body = v.body();
    let mut b = BodyBuilder::new_with_types_and_overlay_in(tys, &body, backing);

    // 1. Return type & Local(0).
    let ret_ty = match sel.live_out {
        Some(out_l) => v.local(out_l).ty,
        None => match sel.exit {
            ExitKind::Diverge => b.intern_ty(PNode::Never)?,
            ExitKind::SingleExit(_) | ExitKind::DirectReturn => b.intern_ty(PNode::Tuple(List::EMPTY))?,
        },
    };
    let ret_local = b.new_local(LocalDecl { ty: ret_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });

    // 2. Map locals: live-ins -> Args (1..=k), live_out -> Local(0) (unless also live-in),
    //    other referenced concrete locals -> region-internal locals.
    let n_locals = v.locals() as usize;
    let mut local_map = guard(CapVec::<Option<Local>>::new(), alloc);
    local_map.0.resize(n_locals, None);

    let mut param_tys: Vec<PTy, A> = Vec::with_capacity_in(sel.live_ins.0.len(), backing);
    let mut live_in_locals: Vec<Local, A> = Vec::with_capacity_in(sel.live_ins.0.len(), backing);
    let mut live_in_also_out: Option<Local> = None;

    for (arg_idx, &(orig_l, _)) in sel.live_ins.0.iter().enumerate() {
        let orig_decl = v.local(orig_l);
        let new_l = b.new_local(LocalDecl {
            ty: orig_decl.ty,
            kind: LocalKind::Arg(arg_idx as u32),
            mutbl: orig_decl.mutbl,
        });
        local_map.0[orig_l.index()] = Some(new_l);
        param_tys.push(orig_decl.ty);
        live_in_locals.push(orig_l);
        if sel.live_out == Some(orig_l) {
            live_in_also_out = Some(new_l);
        }
    }

    if let Some(out_l) = sel.live_out
        && local_map.0[out_l.index()].is_none()
    {
        local_map.0[out_l.index()] = Some(ret_local);
    }

    // Collect every local referenced inside `sel.blocks.0` (including DropFlag targets).
    let mut needed = guard(CapVec::<u8>::new(), alloc);
    needed.0.resize(n_locals, 0);
    for &blk in sel.blocks.0.iter() {
        let br = v.block(blk);
        for s in br.stmts.start..br.stmts.end {
            mark_stmt_locals(v, v.stmt(Stmt(s)).kind, &mut needed.0);
        }
    }
    // Allocate non-DropFlag internal locals first, then DropFlag locals (order invariant: `of < l`).
    for i in 0..n_locals {
        if needed.0[i] == 0 || local_map.0[i].is_some() {
            continue;
        }
        let decl = v.local(Local(i as u32));
        if matches!(decl.kind, LocalKind::DropFlag(_)) {
            continue;
        }
        let kind = match decl.kind {
            LocalKind::Binding(pat) => LocalKind::Binding(pat),
            LocalKind::Temp(e, r) => LocalKind::Temp(e, r),
            LocalKind::Return | LocalKind::Arg(_) => LocalKind::Temp(blaze_typeck::ExprId(i as u32), crate::body::Role::Value),
            LocalKind::DropFlag(_) => unreachable!(),
        };
        let new_l = b.new_local(LocalDecl { ty: decl.ty, kind, mutbl: decl.mutbl });
        if v.place(v.local_place(Local(i as u32))).of_drop_type {
            b.mark_local_drop_type(new_l);
        }
        local_map.0[i] = Some(new_l);
    }
    for i in 0..n_locals {
        if needed.0[i] == 0 || local_map.0[i].is_some() {
            continue;
        }
        let decl = v.local(Local(i as u32));
        if let LocalKind::DropFlag(of) = decl.kind {
            let mapped_of = local_map.0[of.index()].expect("drop-flag target was validated inside region");
            let new_l = b.new_local(LocalDecl {
                ty: decl.ty,
                kind: LocalKind::DropFlag(mapped_of),
                mutbl: decl.mutbl,
            });
            local_map.0[i] = Some(new_l);
        }
    }

    // 3. Origins (copy all origins so borrows/subsets stay valid).
    let mut origin_map = guard(CapVec::<Origin>::with_capacity(v.origins() as usize), alloc);
    for o in 0..v.origins() {
        origin_map.0.push(b.origin(v.placeholder(Origin(o))));
    }

    // 4. Blocks: `sel.blocks.0[0]` is `sel.entry` -> becomes helper's `Block(0)`.
    let n_blocks = v.blocks() as usize;
    let mut block_map = guard(CapVec::<Option<Block>>::new(), alloc);
    block_map.0.resize(n_blocks, None);
    for &orig_b in sel.blocks.0.iter() {
        let nb = b.new_block(v.block(orig_b).kind);
        block_map.0[orig_b.index()] = Some(nb);
    }

    // If `SingleExit(X)`, allocate one helper return block so any edge to `X` jumps there and returns.
    let exit_ret_block = match sel.exit {
        ExitKind::SingleExit(_) => Some(b.new_block(BlockKind::Normal)),
        ExitKind::Diverge | ExitKind::DirectReturn => None,
    };
    // If cleanup block inside `R` has `Goto(C)` (external cleanup), allocate a `Resume` cleanup block.
    let mut needs_resume_block = false;
    if let UnwindExit::Cleanup(c) = sel.unwind_exit {
        for &orig_b in sel.blocks.0.iter() {
            if v.block(orig_b).kind == BlockKind::Cleanup {
                let br = v.block(orig_b);
                let term = v.stmt(Stmt(br.stmts.end - 1)).kind;
                let mut exits_to_c = false;
                body.for_each_edge(&term, |dst, _| {
                    if dst == c {
                        exits_to_c = true;
                    }
                })?;
                if exits_to_c {
                    needs_resume_block = true;
                    break;
                }
            }
        }
    }
    let resume_block = if needs_resume_block {
        Some(b.new_block(BlockKind::Cleanup))
    } else {
        None
    };

    // Loan map (old loan -> new loan).
    let mut loan_map = guard(CapVec::<Option<Loan>>::new(), alloc);
    loan_map.0.resize(v.loans() as usize, None);

    // 5. Fill each block in `sel.blocks.0`.
    let mut op_buf = guard(CapVec::<Operand>::new(), alloc);
    let mut case_buf = guard(CapVec::<(u128, Block)>::new(), alloc);
    let mut last_span = Span::default();

    for &orig_b in sel.blocks.0.iter() {
        let br = v.block(orig_b);
        let nb = block_map.0[orig_b.index()].unwrap();
        b.start(nb);
        for s in br.stmts.start..br.stmts.end {
            let row = v.stmt(Stmt(s));
            last_span = row.span;
            // Skip StorageLive/StorageDead for args & return place in helper.
            match row.kind {
                StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                    if let Some(nl) = local_map.0[l.index()]
                        && nl.0 <= sel.live_ins.0.len() as u32
                    {
                        continue;
                    }
                }
                _ => {}
            }
            emit_remapped_stmt(
                &mut b,
                v,
                row.kind,
                row.span,
                br.kind,
                &local_map.0,
                &block_map.0,
                &origin_map.0,
                &mut loan_map.0,
                exit_ret_block,
                resume_block,
                sel.exit,
                sel.unwind_exit,
                &mut op_buf.0,
                &mut case_buf.0,
            )?;
        }
    }

    if let Some(rb) = exit_ret_block {
        b.start(rb);
        if let Some(arg_l) = live_in_also_out {
            let src = b.local_place(arg_l);
            let dst = b.local_place(ret_local);
            b.assign(dst, Value::Use(Operand::Move(src)), last_span);
        }
        b.terminate(StmtKind::Return, last_span);
    }
    if let Some(res_b) = resume_block {
        b.start(res_b);
        b.terminate(StmtKind::Resume, last_span);
    }

    let region_body = b.finish()?;
    let _ = verify(&region_body)?;
    let key = mono_region_key_in(owner, region_index, region_body.view(), tys)?;

    Ok(OutlinedRegion {
        key,
        index: region_index,
        entry: sel.entry,
        body: region_body,
        param_tys,
        ret_ty,
        live_ins: live_in_locals,
        live_out: sel.live_out,
        stmts_outlined: sel.stmts_count,
        blocks_outlined: sel.blocks.0.len() as u32,
        is_cold_suffix: sel.is_cold_suffix,
    })
}

/// Builds the rewritten generic entry thunk calling each outlined monomorphic region by its
/// deterministic `ItemKey`, preserving exact drop order and unwind cleanup.
fn build_rewritten_thunk<A: Allocator + Copy>(
    v: Verified<'_>,
    tys: PTys<'_>,
    selected: &[SelectedRegion<'_>],
    regions: &[OutlinedRegion<A>],
    backing: A,
) -> Result<Body<A>, OutlineError> using alloc: Alloc<'_> {
    let body = v.body();
    let n_blocks = v.blocks() as usize;
    let n_locals = v.locals() as usize;
    let mut b = BodyBuilder::new_with_types_and_overlay_in(tys, &body, backing);

    // Map blocks: keep all non-outlined blocks + each region's entry block (which becomes the call
    // block).
    let mut is_in_any = guard(CapVec::<u8>::new(), alloc);
    is_in_any.0.resize(n_blocks, 0);
    let mut entry_of = guard(CapVec::<Option<usize>>::new(), alloc);
    entry_of.0.resize(n_blocks, None);
    for (r_idx, sel) in selected.iter().enumerate() {
        for &blk in sel.blocks.0.iter() {
            is_in_any.0[blk.index()] = 1;
        }
        entry_of.0[sel.entry.index()] = Some(r_idx);
    }

    // Keep all original locals (preserves exact local kinds, DropFlags, and arg numbering).
    let mut local_map = guard(CapVec::<Option<Local>>::with_capacity(n_locals), alloc);
    for i in 0..n_locals {
        let decl = v.local(Local(i as u32));
        let new_l = b.new_local(decl);
        if v.place(v.local_place(Local(i as u32))).of_drop_type {
            b.mark_local_drop_type(new_l);
        }
        local_map.0.push(Some(new_l));
    }

    // Allocate a unit temp local if any `SingleExit` region has `live_out == None`.
    let needs_unit_dest = selected.iter().any(|s| matches!(s.exit, ExitKind::SingleExit(_)) && s.live_out.is_none());
    let unit_dest = if needs_unit_dest {
        let unit_ty = b.intern_ty(PNode::Tuple(List::EMPTY))?;
        Some(b.new_local(LocalDecl {
            ty: unit_ty,
            kind: LocalKind::Temp(blaze_typeck::ExprId(u32::MAX - 1), crate::body::Role::Value),
            mutbl: Mutbl::Mut,
        }))
    } else {
        None
    };

    // Copy origins & known bounds.
    let mut origin_map = guard(CapVec::<Origin>::with_capacity(v.origins() as usize), alloc);
    for o in 0..v.origins() {
        origin_map.0.push(b.origin(v.placeholder(Origin(o))));
    }
    for (l, o) in body.local_origins() {
        b.mentions(local_map.0[l.index()].unwrap(), origin_map.0[o.index()]);
    }
    for (from, into) in body.known() {
        b.known(origin_map.0[from.index()], origin_map.0[into.index()]);
    }

    // Allocate blocks for the thunk: Block(0) first!
    let mut block_map = guard(CapVec::<Option<Block>>::new(), alloc);
    block_map.0.resize(n_blocks, None);
    for blk in 0..n_blocks {
        if is_in_any.0[blk] == 0 || entry_of.0[blk].is_some() {
            let nb = b.new_block(v.block(Block(blk as u32)).kind);
            block_map.0[blk] = Some(nb);
        }
    }

    // Allocate synthetic return blocks for any `DirectReturn` region.
    let mut direct_ret_blocks = guard(CapVec::<Option<Block>>::new(), alloc);
    direct_ret_blocks.0.resize(selected.len(), None);
    for (r_idx, sel) in selected.iter().enumerate() {
        if matches!(sel.exit, ExitKind::DirectReturn) {
            direct_ret_blocks.0[r_idx] = Some(b.new_block(BlockKind::Normal));
        }
    }

    let mut loan_map = guard(CapVec::<Option<Loan>>::new(), alloc);
    loan_map.0.resize(v.loans() as usize, None);
    let mut op_buf = guard(CapVec::<Operand>::new(), alloc);
    let mut case_buf = guard(CapVec::<(u128, Block)>::new(), alloc);

    for blk in 0..n_blocks {
        if let Some(r_idx) = entry_of.0[blk] {
            let sel = &selected[r_idx];
            let reg = &regions[r_idx];
            let nb = block_map.0[blk].unwrap();
            let orig_br = v.block(Block(blk as u32));
            let call_span = v.stmt(Stmt(orig_br.stmts.start)).span;

            b.start(nb);
            let callee = b.callee(Callee::FnItem { key: reg.key, args: List::EMPTY });
            op_buf.0.clear();
            for &(li, by_copy) in sel.live_ins.0.iter() {
                let p = b.local_place(local_map.0[li.index()].unwrap());
                op_buf.0.push(if by_copy { Operand::Copy(p) } else { Operand::Move(p) });
            }
            let args = b.operands(&op_buf.0);
            let unwind = match sel.unwind_exit {
                UnwindExit::None | UnwindExit::Continue => Unwind::Continue,
                UnwindExit::Cleanup(c) => Unwind::Cleanup(block_map.0[c.index()].unwrap()),
            };
            let (dest, target) = match sel.exit {
                ExitKind::Diverge => (None, None),
                ExitKind::DirectReturn => (
                    Some(b.local_place(Local(0))),
                    direct_ret_blocks.0[r_idx],
                ),
                ExitKind::SingleExit(x) => {
                    let dst_l = sel.live_out.unwrap_or_else(|| unit_dest.unwrap());
                    (Some(b.local_place(dst_l)), Some(block_map.0[x.index()].unwrap()))
                }
            };
            b.terminate(StmtKind::Call { callee, args, dest, target, unwind }, call_span);
            if let Some(rb) = direct_ret_blocks.0[r_idx] {
                b.start(rb);
                b.terminate(StmtKind::Return, call_span);
            }
            continue;
        }
        if is_in_any.0[blk] != 0 {
            continue;
        }
        let br = v.block(Block(blk as u32));
        let nb = block_map.0[blk].unwrap();
        b.start(nb);
        for s in br.stmts.start..br.stmts.end {
            let row = v.stmt(Stmt(s));
            emit_remapped_stmt(
                &mut b,
                v,
                row.kind,
                row.span,
                br.kind,
                &local_map.0,
                &block_map.0,
                &origin_map.0,
                &mut loan_map.0,
                None,
                None,
                ExitKind::DirectReturn,
                UnwindExit::None,
                &mut op_buf.0,
                &mut case_buf.0,
            )?;
        }
    }

    let thunk = b.finish()?;
    let _ = verify(&thunk)?;
    Ok(thunk)
}

/// Clones `verified` cleanly when no region is outlined.
fn clone_body<A: Allocator + Copy>(
    v: Verified<'_>,
    tys: PTys<'_>,
    backing: A,
) -> Result<Body<A>, OutlineError> using alloc: Alloc<'_> {
    let empty_sel: [SelectedRegion<'_>; 0] = [];
    let empty_reg: [OutlinedRegion<A>; 0] = [];
    build_rewritten_thunk(v, tys, &empty_sel, &empty_reg, backing)
}

fn mark_stmt_locals(v: Verified<'_>, kind: StmtKind, needed: &mut [u8]) {
    let mark_place = |p: Place, needed: &mut [u8]| {
        let mut cur = p;
        loop {
            let row = v.place(cur);
            needed[row.local.index()] = 1;
            if let Some(Proj::Index(idx)) = row.proj {
                needed[idx.index()] = 1;
            }
            match row.parent {
                Some(up) => cur = up,
                None => break,
            }
        }
    };
    let mark_op = |op: Operand, needed: &mut [u8]| match op {
        Operand::Copy(p) | Operand::Move(p) => mark_place(p, needed),
        Operand::Const(_) => {}
    };
    match kind {
        StmtKind::Assign { dest, value } => {
            mark_place(dest, needed);
            match value {
                Value::Use(op) | Value::Unary { operand: op, .. } | Value::Cast { operand: op, .. } => mark_op(op, needed),
                Value::Borrow { place, .. }
                | Value::RawAddr { place, .. }
                | Value::Len(place)
                | Value::Discriminant(place) => mark_place(place, needed),
                Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                    mark_op(lhs, needed);
                    mark_op(rhs, needed);
                }
                Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                    for op in v.ops(operands) {
                        mark_op(op, needed);
                    }
                }
                Value::Repeat { operand, .. } => mark_op(operand, needed),
                Value::SizeOf(_) | Value::AlignOf(_) | Value::ThreadLocalAddr(_) | Value::OffsetOf { .. } => {}
            }
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => needed[l.index()] = 1,
        StmtKind::Activate(loan) => mark_place(v.loan(loan).place, needed),
        StmtKind::FakeRead(p) | StmtKind::SetDiscriminant { place: p, .. } | StmtKind::Deinit(p) | StmtKind::Drop { place: p, .. } => {
            mark_place(p, needed);
        }
        StmtKind::Assume(op) | StmtKind::Switch { on: op, .. } => mark_op(op, needed),
        StmtKind::Call { callee, args, dest, .. } => {
            if let Callee::Value(op) = v.callee(callee) {
                mark_op(op, needed);
            }
            for op in v.ops(args) {
                mark_op(op, needed);
            }
            if let Some(d) = dest {
                mark_place(d, needed);
            }
        }
        StmtKind::Assert { cond, msg, .. } => {
            mark_op(cond, needed);
            for op in v.ops(msg) {
                mark_op(op, needed);
            }
        }
        StmtKind::Return => needed[0] = 1,
        StmtKind::Do { operand, dest, .. } => {
            mark_op(operand, needed);
            mark_place(dest, needed);
        }
        StmtKind::TailCall { callee, args } => {
            if let Callee::Value(op) = v.callee(callee) {
                mark_op(op, needed);
            }
            for op in v.ops(args) {
                mark_op(op, needed);
            }
        }
        StmtKind::InlineAsm { operands, .. } => {
            for op in v.ops(operands) {
                mark_op(op, needed);
            }
        }
        StmtKind::Defer(_)
        | StmtKind::Goto(_)
        | StmtKind::Suspend { .. }
        | StmtKind::Cancelled
        | StmtKind::Unreachable
        | StmtKind::Resume
        | StmtKind::Terminate => {}
    }
}

fn remap_place<A: Allocator + Copy>(
    b: &mut BodyBuilder<A>,
    v: Verified<'_>,
    p: Place,
    local_map: &[Option<Local>],
) -> Place using alloc: Alloc<'_> {
    let mut chain = guard(CapVec::<Place>::new(), alloc);
    let mut cur = p;
    loop {
        chain.0.push(cur);
        match v.place(cur).parent {
            Some(up) => cur = up,
            None => break,
        }
    }
    let root_row = v.place(*chain.0.last().unwrap());
    let mut out = b.local_place(local_map[root_row.local.index()].unwrap());
    for &step in chain.0.iter().rev().skip(1) {
        let row = v.place(step);
        let proj = match row.proj.unwrap() {
            Proj::Index(idx) => Proj::Index(local_map[idx.index()].unwrap()),
            other => other,
        };
        out = b.project_marked(out, proj, row.of_drop_type);
    }
    out
}

fn remap_const<A: Allocator + Copy>(
    b: &mut BodyBuilder<A>,
    v: Verified<'_>,
    c: Const,
) -> Result<Const, OutlineError> {
    let decl = v.konst(c);
    Ok(match decl.kind {
        ConstKind::Bytes { .. } => {
            let bytes = v.body().bytes(c)?;
            b.new_bytes(bytes, decl.ty)
        }
        ConstKind::CStr { .. } => {
            let bytes = v.body().bytes(c)?;
            b.new_c_str(bytes, decl.ty)
        }
        _ => b.new_const(decl),
    })
}

fn remap_operand<A: Allocator + Copy>(
    b: &mut BodyBuilder<A>,
    v: Verified<'_>,
    op: Operand,
    local_map: &[Option<Local>],
) -> Result<Operand, OutlineError> using alloc: Alloc<'_> {
    Ok(match op {
        Operand::Copy(p) => Operand::Copy(remap_place(b, v, p, local_map)),
        Operand::Move(p) => Operand::Move(remap_place(b, v, p, local_map)),
        Operand::Const(c) => Operand::Const(remap_const(b, v, c)?),
    })
}

fn remap_target(
    dst: Block,
    block_kind: BlockKind,
    block_map: &[Option<Block>],
    exit_ret_block: Option<Block>,
    resume_block: Option<Block>,
    exit: ExitKind,
    unwind_exit: UnwindExit,
) -> Block {
    if let Some(nb) = block_map[dst.index()] {
        return nb;
    }
    if block_kind == BlockKind::Cleanup
        && let UnwindExit::Cleanup(c) = unwind_exit
        && dst == c
        && let Some(rb) = resume_block
    {
        return rb;
    }
    if let ExitKind::SingleExit(x) = exit
        && dst == x
        && let Some(rb) = exit_ret_block
    {
        return rb;
    }
    panic!("outlined region target block {:?} was neither internal nor mapped exit", dst);
}

fn remap_unwind(
    u: Unwind,
    block_map: &[Option<Block>],
    unwind_exit: UnwindExit,
) -> Unwind {
    match u {
        Unwind::Continue => Unwind::Continue,
        Unwind::Unreachable => Unwind::Unreachable,
        Unwind::Terminate => Unwind::Terminate,
        Unwind::Cleanup(c) => {
            if let Some(nb) = block_map[c.index()] {
                Unwind::Cleanup(nb)
            } else if matches!(unwind_exit, UnwindExit::Cleanup(ec) if ec == c) {
                Unwind::Continue
            } else {
                Unwind::Continue
            }
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "remaps one verified MIR statement into target BodyBuilder")]
fn emit_remapped_stmt<A: Allocator + Copy>(
    b: &mut BodyBuilder<A>,
    v: Verified<'_>,
    kind: StmtKind,
    span: Span,
    block_kind: BlockKind,
    local_map: &[Option<Local>],
    block_map: &[Option<Block>],
    origin_map: &[Origin],
    loan_map: &mut [Option<Loan>],
    exit_ret_block: Option<Block>,
    resume_block: Option<Block>,
    exit: ExitKind,
    unwind_exit: UnwindExit,
    op_buf: &mut CapVec<Operand>,
    case_buf: &mut CapVec<(u128, Block)>,
) -> Result<(), OutlineError> using alloc: Alloc<'_> {
    let map_blk = |dst: Block| remap_target(dst, block_kind, block_map, exit_ret_block, resume_block, exit, unwind_exit);
    match kind {
        StmtKind::Assign { dest, value } => {
            let ndest = remap_place(b, v, dest, local_map);
            match value {
                Value::Borrow { kind: bkind, place, loan } => {
                    let nplace = remap_place(b, v, place, local_map);
                    let orig_loan = v.loan(loan);
                    let norigin = origin_map[orig_loan.origin.index()];
                    let nloan = b.borrow(ndest, bkind, nplace, norigin, span);
                    loan_map[loan.index()] = Some(nloan);
                }
                Value::Use(op) => {
                    let nop = remap_operand(b, v, op, local_map)?;
                    b.assign(ndest, Value::Use(nop), span);
                }
                Value::RawAddr { mutbl, place } => {
                    let nplace = remap_place(b, v, place, local_map);
                    b.assign(ndest, Value::RawAddr { mutbl, place: nplace }, span);
                }
                Value::Binary { op, lhs, rhs } => {
                    let nlhs = remap_operand(b, v, lhs, local_map)?;
                    let nrhs = remap_operand(b, v, rhs, local_map)?;
                    b.assign(ndest, Value::Binary { op, lhs: nlhs, rhs: nrhs }, span);
                }
                Value::CheckedBinary { op, lhs, rhs } => {
                    let nlhs = remap_operand(b, v, lhs, local_map)?;
                    let nrhs = remap_operand(b, v, rhs, local_map)?;
                    b.assign(ndest, Value::CheckedBinary { op, lhs: nlhs, rhs: nrhs }, span);
                }
                Value::Unary { op, operand } => {
                    let nop = remap_operand(b, v, operand, local_map)?;
                    b.assign(ndest, Value::Unary { op, operand: nop }, span);
                }
                Value::Cast { kind: ckind, operand, ty } => {
                    let nop = remap_operand(b, v, operand, local_map)?;
                    b.assign(ndest, Value::Cast { kind: ckind, operand: nop, ty }, span);
                }
                Value::Aggregate { kind: akind, ty, operands } => {
                    op_buf.clear();
                    for op in v.ops(operands) {
                        op_buf.push(remap_operand(b, v, op, local_map)?);
                    }
                    let nops = b.operands(op_buf);
                    b.assign(ndest, Value::Aggregate { kind: akind, ty, operands: nops }, span);
                }
                Value::Repeat { operand, count } => {
                    let nop = remap_operand(b, v, operand, local_map)?;
                    let nc = remap_const(b, v, count)?;
                    b.assign(ndest, Value::Repeat { operand: nop, count: nc }, span);
                }
                Value::Len(p) => {
                    let np = remap_place(b, v, p, local_map);
                    b.assign(ndest, Value::Len(np), span);
                }
                Value::Discriminant(p) => {
                    let np = remap_place(b, v, p, local_map);
                    b.assign(ndest, Value::Discriminant(np), span);
                }
                Value::SizeOf(ty) => {
                    b.assign(ndest, Value::SizeOf(ty), span);
                }
                Value::AlignOf(ty) => {
                    b.assign(ndest, Value::AlignOf(ty), span);
                }
                Value::ThreadLocalAddr(c) => {
                    let nc = remap_const(b, v, c)?;
                    b.assign(ndest, Value::ThreadLocalAddr(nc), span);
                }
                Value::OffsetOf { ty, fields_start, fields_len } => {
                    let mut names = guard(CapVec::<blaze_typeck::Name>::with_capacity(fields_len as usize), alloc);
                    for step in 0..fields_len {
                        names.0.push(v.body().offset_of_field(fields_start, fields_len, step)?);
                    }
                    let (ns, nl) = b.new_offset_of_fields(&names.0);
                    b.assign(ndest, Value::OffsetOf { ty, fields_start: ns, fields_len: nl }, span);
                }
                Value::FormatArgs { template, args } => {
                    op_buf.clear();
                    for op in v.ops(args) {
                        op_buf.push(remap_operand(b, v, op, local_map)?);
                    }
                    let nops = b.operands(op_buf);
                    b.assign(ndest, Value::FormatArgs { template, args: nops }, span);
                }
            }
        }
        StmtKind::StorageLive(l) => {
            b.push(StmtKind::StorageLive(local_map[l.index()].unwrap()), span);
        }
        StmtKind::StorageDead(l) => {
            b.push(StmtKind::StorageDead(local_map[l.index()].unwrap()), span);
        }
        StmtKind::Activate(loan) => {
            let nl = loan_map[loan.index()].expect("loan was issued inside same region");
            b.push(StmtKind::Activate(nl), span);
        }
        StmtKind::FakeRead(p) => {
            let np = remap_place(b, v, p, local_map);
            b.push(StmtKind::FakeRead(np), span);
        }
        StmtKind::SetDiscriminant { place, variant } => {
            let np = remap_place(b, v, place, local_map);
            b.push(StmtKind::SetDiscriminant { place: np, variant }, span);
        }
        StmtKind::Deinit(p) => {
            let np = remap_place(b, v, p, local_map);
            b.push(StmtKind::Deinit(np), span);
        }
        StmtKind::Defer(blk) => {
            b.push(StmtKind::Defer(map_blk(blk)), span);
        }
        StmtKind::Assume(op) => {
            let nop = remap_operand(b, v, op, local_map)?;
            b.push(StmtKind::Assume(nop), span);
        }
        StmtKind::Goto(dst) => {
            b.terminate(StmtKind::Goto(map_blk(dst)), span);
        }
        StmtKind::Switch { on, cases, otherwise } => {
            let non = remap_operand(b, v, on, local_map)?;
            case_buf.clear();
            for (val, dst) in v.cases(cases) {
                case_buf.push((val, map_blk(dst)));
            }
            let ncases = b.cases(case_buf);
            let nother = map_blk(otherwise);
            b.terminate(StmtKind::Switch { on: non, cases: ncases, otherwise: nother }, span);
        }
        StmtKind::Call { callee, args, dest, target, unwind } => {
            let ncallee = match v.callee(callee) {
                Callee::Value(op) => {
                    let nop = remap_operand(b, v, op, local_map)?;
                    b.callee(Callee::Value(nop))
                }
                other => b.callee(other),
            };
            op_buf.clear();
            for op in v.ops(args) {
                op_buf.push(remap_operand(b, v, op, local_map)?);
            }
            let nargs = b.operands(op_buf);
            let ndest = dest.map(|p| remap_place(b, v, p, local_map));
            let ntarget = target.map(map_blk);
            let nunwind = remap_unwind(unwind, block_map, unwind_exit);
            b.terminate(
                StmtKind::Call { callee: ncallee, args: nargs, dest: ndest, target: ntarget, unwind: nunwind },
                span,
            );
        }
        StmtKind::Drop { place, target, unwind } => {
            let np = remap_place(b, v, place, local_map);
            let ntarget = map_blk(target);
            let nunwind = remap_unwind(unwind, block_map, unwind_exit);
            b.terminate(StmtKind::Drop { place: np, target: ntarget, unwind: nunwind }, span);
        }
        StmtKind::Assert { cond, expected, kind: akind, msg, target, unwind } => {
            let ncond = remap_operand(b, v, cond, local_map)?;
            op_buf.clear();
            for op in v.ops(msg) {
                op_buf.push(remap_operand(b, v, op, local_map)?);
            }
            let nmsg = b.operands(op_buf);
            let ntarget = map_blk(target);
            let nunwind = remap_unwind(unwind, block_map, unwind_exit);
            b.terminate(
                StmtKind::Assert { cond: ncond, expected, kind: akind, msg: nmsg, target: ntarget, unwind: nunwind },
                span,
            );
        }
        StmtKind::Suspend { resume, cancel } => {
            b.terminate(StmtKind::Suspend { resume: map_blk(resume), cancel: map_blk(cancel) }, span);
        }
        StmtKind::Do { operand, dest, resume, cancel } => {
            let nop = remap_operand(b, v, operand, local_map)?;
            let ndest = remap_place(b, v, dest, local_map);
            b.terminate(
                StmtKind::Do { operand: nop, dest: ndest, resume: map_blk(resume), cancel: map_blk(cancel) },
                span,
            );
        }
        StmtKind::InlineAsm { asm, operands, target, unwind } => {
            op_buf.clear();
            for op in v.ops(operands) {
                op_buf.push(remap_operand(b, v, op, local_map)?);
            }
            let nops = b.operands(op_buf);
            let ntarget = target.map(map_blk);
            let nunwind = remap_unwind(unwind, block_map, unwind_exit);
            b.terminate(StmtKind::InlineAsm { asm, operands: nops, target: ntarget, unwind: nunwind }, span);
        }
        StmtKind::TailCall { callee, args } => {
            let ncallee = match v.callee(callee) {
                Callee::Value(op) => {
                    let nop = remap_operand(b, v, op, local_map)?;
                    b.callee(Callee::Value(nop))
                }
                other => b.callee(other),
            };
            op_buf.clear();
            for op in v.ops(args) {
                op_buf.push(remap_operand(b, v, op, local_map)?);
            }
            let nargs = b.operands(op_buf);
            b.terminate(StmtKind::TailCall { callee: ncallee, args: nargs }, span);
        }
        StmtKind::Return => {
            b.terminate(StmtKind::Return, span);
        }
        StmtKind::Cancelled => {
            b.terminate(StmtKind::Cancelled, span);
        }
        StmtKind::Unreachable => {
            b.terminate(StmtKind::Unreachable, span);
        }
        StmtKind::Resume => {
            b.terminate(StmtKind::Resume, span);
        }
        StmtKind::Terminate => {
            b.terminate(StmtKind::Terminate, span);
        }
    }
    Ok(())
}

// Keep unused-import lint clean if BinOp/CastKind/UnOp are referenced only via pattern types.
const _: fn(BinOp, CastKind, UnOp) = |_, _, _| {};

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;
    use blaze_typeck::{ExprId, IntTy, PortableTys, UintTy};
    use crate::body::{Role, Unwind};

    const OWNER_KEY: ItemKey = ItemKey(0xAA00_0001);
    const AS_REF_KEY: ItemKey = ItemKey(0xBB00_0001);
    const INTO_KEY: ItemKey = ItemKey(0xBB00_0002);
    const PANIC_FN_KEY: ItemKey = ItemKey(0xCC00_0001);
    const TYPE_ID_KEY: ItemKey = ItemKey(0xDD00_0001);
    const PATH_ADT_KEY: ItemKey = ItemKey(0xEE00_0001);
    const STRING_ADT_KEY: ItemKey = ItemKey(0xEE00_0002);

    /// Builds a generic `fn load_config<P: AsRef<Path>>(p: P, retries: u32) -> u64` MIR body:
    /// - `bb0`: borrows `p`, calls `<P as AsRef<Path>>::as_ref(&p) -> path: &Path`, unwind -> `bb_cleanup_p`
    /// - `bb1..bb3`: concrete 3-block suffix computing with `path: &Path` and `retries: u32` -> writes `_0: u64` -> `goto bb_epilogue`
    /// - `bb_epilogue`: drops `p: P` then `bb_ret`
    /// - `bb_ret`: `return`
    /// - `bb_cleanup_p` (cleanup): drops `p: P` then `bb_resume`
    /// - `bb_resume` (cleanup): `resume`
    fn make_as_ref_body(tys: &mut PortableTys<'_>) -> Body<TestHeap> {
        let t_u64 = tys.intern(PNode::Uint(UintTy::U64)).unwrap();
        let t_u32 = tys.intern(PNode::Uint(UintTy::U32)).unwrap();
        let t_bool = tys.intern(PNode::Bool).unwrap();
        let t_param = tys.intern(PNode::Param(0)).unwrap();
        let t_ref_param = tys.intern(PNode::Ref(Mutbl::Not, t_param)).unwrap();
        let t_path = tys.intern(PNode::Adt(PATH_ADT_KEY, List::EMPTY)).unwrap();
        let t_ref_path = tys.intern(PNode::Ref(Mutbl::Not, t_path)).unwrap();
        let param_args = tys.intern_list(&[t_param]).unwrap();

        let mut b = BodyBuilder::new_with_types_in(tys.view(), TestHeap);
        let l_ret = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let l_p = b.new_local(LocalDecl { ty: t_param, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let l_retries = b.new_local(LocalDecl { ty: t_u32, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let l_ref_p = b.new_local(LocalDecl { ty: t_ref_param, kind: LocalKind::Temp(ExprId(1), Role::Borrow), mutbl: Mutbl::Not });
        let l_path = b.new_local(LocalDecl { ty: t_ref_path, kind: LocalKind::Temp(ExprId(2), Role::Value), mutbl: Mutbl::Not });
        let l_acc = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Temp(ExprId(3), Role::Value), mutbl: Mutbl::Mut });
        let l_cond = b.new_local(LocalDecl { ty: t_bool, kind: LocalKind::Temp(ExprId(4), Role::Value), mutbl: Mutbl::Mut });
        let l_tmp = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Temp(ExprId(5), Role::Value), mutbl: Mutbl::Mut });
        let _ = l_path;

        let o0 = b.origin(false);
        let c1 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty: t_u64 });
        let c7 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 7 }, ty: t_u64 });
        let c0_u32 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 0 }, ty: t_u32 });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let bb3 = b.new_block(BlockKind::Normal);
        let bb_epilogue = b.new_block(BlockKind::Normal);
        let bb_ret = b.new_block(BlockKind::Normal);
        let bb_cleanup_p = b.new_block(BlockKind::Cleanup);
        let bb_resume = b.new_block(BlockKind::Cleanup);

        let as_ref_callee = b.callee(Callee::Method { key: AS_REF_KEY, args: param_args });
        let helper_callee = b.callee(Callee::FnItem { key: ItemKey(0xBB00_0099), args: List::EMPTY });
        let p_p = b.local_place(l_p);
        let p_ref_p = b.local_place(l_ref_p);
        let p_path = b.local_place(l_path);
        let p_retries = b.local_place(l_retries);
        let p_acc = b.local_place(l_acc);
        let p_cond = b.local_place(l_cond);
        let p_tmp = b.local_place(l_tmp);
        let p_ret = b.local_place(l_ret);

        // bb0: generic conversion `p.as_ref()`
        b.start(bb0);
        b.push(StmtKind::StorageLive(l_ref_p), Span { lo: 1, hi: 5 });
        let _ = b.borrow(p_ref_p, BorrowKind::Shared, p_p, o0, Span { lo: 1, hi: 5 });
        let call_args = b.operands(&[Operand::Move(p_ref_p)]);
        b.terminate(
            StmtKind::Call {
                callee: as_ref_callee,
                args: call_args,
                dest: Some(p_path),
                target: Some(bb1),
                unwind: Unwind::Cleanup(bb_cleanup_p),
            },
            Span { lo: 6, hi: 15 },
        );

        // bb1..bb3: concrete body (>= 3 blocks, uses `path` & `retries`, unwinds to `bb_cleanup_p`)
        b.start(bb1);
        b.push(StmtKind::StorageLive(l_acc), Span { lo: 20, hi: 25 });
        b.assign(p_acc, Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(p_retries), ty: t_u64 }, Span { lo: 20, hi: 25 });
        b.assign(p_cond, Value::Binary { op: BinOp::Gt, lhs: Operand::Copy(p_retries), rhs: Operand::Const(c0_u32) }, Span { lo: 26, hi: 32 });
        b.push(StmtKind::FakeRead(p_path), Span { lo: 33, hi: 38 });
        let cases = b.cases(&[(0, bb3)]);
        b.terminate(StmtKind::Switch { on: Operand::Copy(p_cond), cases, otherwise: bb2 }, Span { lo: 39, hi: 42 });

        b.start(bb2);
        b.assign(p_tmp, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(p_acc), rhs: Operand::Const(c7) }, Span { lo: 43, hi: 50 });
        let h_args = b.operands(&[Operand::Copy(p_tmp), Operand::Const(c1)]);
        b.terminate(
            StmtKind::Call {
                callee: helper_callee,
                args: h_args,
                dest: Some(p_acc),
                target: Some(bb3),
                unwind: Unwind::Cleanup(bb_cleanup_p),
            },
            Span { lo: 51, hi: 58 },
        );

        b.start(bb3);
        b.assign(p_ret, Value::Use(Operand::Copy(p_acc)), Span { lo: 61, hi: 65 });
        b.push(StmtKind::StorageDead(l_acc), Span { lo: 66, hi: 68 });
        b.terminate(StmtKind::Goto(bb_epilogue), Span { lo: 69, hi: 70 });

        // bb_epilogue: drops generic param `p: P`, then returns
        b.start(bb_epilogue);
        b.terminate(StmtKind::Drop { place: p_p, target: bb_ret, unwind: Unwind::Continue }, Span { lo: 71, hi: 75 });

        b.start(bb_ret);
        b.terminate(StmtKind::Return, Span { lo: 76, hi: 78 });

        b.start(bb_cleanup_p);
        b.terminate(StmtKind::Drop { place: p_p, target: bb_resume, unwind: Unwind::Terminate }, Span { lo: 79, hi: 82 });

        b.start(bb_resume);
        b.terminate(StmtKind::Resume, Span { lo: 83, hi: 85 });

        b.finish().expect("valid as_ref body")
    }

    #[test]
    fn outlines_as_ref_suffix_and_preserves_drop_order_and_key_determinism() {
        let mut tys = PortableTys::new_in(blaze_own::testing::heap().alloc());
        let body = make_as_ref_body(&mut tys);
        let v = verify(&body).expect("verifies");
        let opts = OutlineOpts::for_generic(1);

        let res1 = outline_monomorphic_regions(OWNER_KEY, v, tys.view(), &opts, TestHeap).expect("outlines");
        let res2 = outline_monomorphic_regions(OWNER_KEY, v, tys.view(), &opts, TestHeap).expect("outlines deterministically");

        assert_eq!(res1.stats.outlined_regions, 1, "expected 1 outlined monomorphic suffix");
        assert_eq!(res1.regions.len(), 1);
        assert_eq!(res1.regions[0].key, res2.regions[0].key, "deterministic ItemKey across runs");
        assert_eq!(res1.regions[0].blocks_outlined, 3, "bb1..bb3 outlined");
        assert!(!res1.regions[0].is_cold_suffix);

        // All live-ins of the outlined helper must be 100% concrete (never Param(0)!).
        let reg = &res1.regions[0];
        assert_eq!(reg.param_tys.len(), 2, "live-ins: (retries: u32, path: &Path)");
        for &pt in reg.param_tys.iter() {
            assert!(is_concrete_ty(reg.body.view(), tys.view(), pt, TestHeap).unwrap());
        }
        assert!(is_concrete_ty(reg.body.view(), tys.view(), reg.ret_ty, TestHeap).unwrap());

        // Thunk calls the outlined helper with args = List::EMPTY, then drops generic `p` in epilogue!
        let thunk_v = verify(&res1.thunk).expect("thunk verifies");
        let mut found_mono_call = false;
        let mut found_generic_drop_after = false;
        for b in 0..thunk_v.blocks() {
            let br = thunk_v.block(Block(b));
            let term = thunk_v.stmt(Stmt(br.stmts.end - 1)).kind;
            if let StmtKind::Call { callee, target: Some(next_b), unwind: Unwind::Cleanup(_), .. } = term
                && let Callee::FnItem { key, args } = thunk_v.callee(callee)
                && key == reg.key
            {
                assert_eq!(args, List::EMPTY, "monomorphic helper call must have ZERO generic substs");
                found_mono_call = true;
                // The normal continuation of the mono call MUST drop `p: P`!
                let next_br = thunk_v.block(next_b);
                let next_term = thunk_v.stmt(Stmt(next_br.stmts.end - 1)).kind;
                if let StmtKind::Drop { place, .. } = next_term
                    && thunk_v.place(place).local == Local(1)
                {
                    found_generic_drop_after = true;
                }
            }
        }
        assert!(found_mono_call, "thunk must call outlined monomorphic helper");
        assert!(found_generic_drop_after, "thunk must drop generic param AFTER outlined helper returns");

        // Causal check: non-generic function (generic_param_count == 0) must outline 0 regions.
        let mut no_gen_opts = opts;
        no_gen_opts.generic_param_count = 0;
        let no_gen = outline_monomorphic_regions(OWNER_KEY, v, tys.view(), &no_gen_opts, TestHeap).unwrap();
        assert_eq!(no_gen.stats.outlined_regions, 0);
    }

    #[test]
    fn outlines_into_owned_suffix_moving_concrete_string() {
        let mut tys = PortableTys::new_in(blaze_own::testing::heap().alloc());
        let t_u64 = tys.intern(PNode::Uint(UintTy::U64)).unwrap();
        let t_param = tys.intern(PNode::Param(0)).unwrap();
        let t_string = tys.intern(PNode::Adt(STRING_ADT_KEY, List::EMPTY)).unwrap();
        let param_args = tys.intern_list(&[t_param]).unwrap();

        let mut b = BodyBuilder::new_with_types_in(tys.view(), TestHeap);
        let l_ret = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let l_s = b.new_local(LocalDecl { ty: t_param, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let l_owned = b.new_local(LocalDecl { ty: t_string, kind: LocalKind::Temp(ExprId(1), Role::Value), mutbl: Mutbl::Mut });
        let l_tmp = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Temp(ExprId(2), Role::Value), mutbl: Mutbl::Mut });

        let c1 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 42 }, ty: t_u64 });
        let into_callee = b.callee(Callee::Method { key: INTO_KEY, args: param_args });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let bb3 = b.new_block(BlockKind::Normal);

        let p_s = b.local_place(l_s);
        let p_owned = b.local_place(l_owned);
        let p_tmp = b.local_place(l_tmp);
        let p_ret = b.local_place(l_ret);

        // bb0: `let owned: String = s.into();` (moves `s`)
        b.start(bb0);
        let args = b.operands(&[Operand::Move(p_s)]);
        b.terminate(
            StmtKind::Call { callee: into_callee, args, dest: Some(p_owned), target: Some(bb1), unwind: Unwind::Continue },
            Span { lo: 0, hi: 10 },
        );

        // bb1..bb3: concrete suffix owns & drops `owned: String` and returns directly
        b.start(bb1);
        b.assign(p_tmp, Value::Use(Operand::Const(c1)), Span { lo: 11, hi: 20 });
        b.terminate(StmtKind::Goto(bb2), Span { lo: 21, hi: 22 });

        b.start(bb2);
        b.assign(p_ret, Value::Use(Operand::Copy(p_tmp)), Span { lo: 23, hi: 28 });
        b.terminate(StmtKind::Drop { place: p_owned, target: bb3, unwind: Unwind::Continue }, Span { lo: 29, hi: 35 });

        b.start(bb3);
        b.terminate(StmtKind::Return, Span { lo: 36, hi: 40 });

        let body = b.finish().unwrap();
        let v = verify(&body).unwrap();
        let res = outline_monomorphic_regions(OWNER_KEY, v, tys.view(), &OutlineOpts::for_generic(1), TestHeap).unwrap();
        assert_eq!(res.stats.outlined_regions, 1);
        assert_eq!(res.regions[0].param_tys.as_slice(), &[t_string]);
        assert_eq!(res.regions[0].ret_ty, t_u64);
        verify(&res.thunk).unwrap();
        verify(&res.regions[0].body).unwrap();
    }

    #[test]
    fn outlines_cold_concrete_panic_suffix_inside_generic_fn() {
        let mut tys = PortableTys::new_in(blaze_own::testing::heap().alloc());
        let t_param = tys.intern(PNode::Param(0)).unwrap();
        let t_usize = tys.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let t_bool = tys.intern(PNode::Bool).unwrap();

        let mut b = BodyBuilder::new_with_types_in(tys.view(), TestHeap);
        let l_ret = b.new_local(LocalDecl { ty: t_param, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let l_val = b.new_local(LocalDecl { ty: t_param, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let l_idx = b.new_local(LocalDecl { ty: t_usize, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let l_len = b.new_local(LocalDecl { ty: t_usize, kind: LocalKind::Arg(2), mutbl: Mutbl::Not });
        let l_oob = b.new_local(LocalDecl { ty: t_bool, kind: LocalKind::Temp(ExprId(1), Role::Value), mutbl: Mutbl::Mut });
        let l_diff = b.new_local(LocalDecl { ty: t_usize, kind: LocalKind::Temp(ExprId(2), Role::Value), mutbl: Mutbl::Mut });
        let l_sum = b.new_local(LocalDecl { ty: t_usize, kind: LocalKind::Temp(ExprId(3), Role::Value), mutbl: Mutbl::Mut });

        let c1 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty: t_usize });
        let panic_callee = b.callee(Callee::FnItem { key: PANIC_FN_KEY, args: List::EMPTY });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb_hot = b.new_block(BlockKind::Normal);
        let bb_cold1 = b.new_block(BlockKind::Normal);
        let bb_cold2 = b.new_block(BlockKind::Normal);

        let p_ret = b.local_place(l_ret);
        let p_val = b.local_place(l_val);
        let p_idx = b.local_place(l_idx);
        let p_len = b.local_place(l_len);
        let p_oob = b.local_place(l_oob);
        let p_diff = b.local_place(l_diff);
        let p_sum = b.local_place(l_sum);

        // bb0: generic check touching `val: T` before branching to `bb_cold1` vs `bb_hot`
        b.start(bb0);
        b.push(StmtKind::FakeRead(p_val), Span { lo: 0, hi: 3 });
        b.assign(p_oob, Value::Binary { op: BinOp::Ge, lhs: Operand::Copy(p_idx), rhs: Operand::Copy(p_len) }, Span { lo: 4, hi: 8 });
        let cases = b.cases(&[(0, bb_hot)]);
        b.terminate(StmtKind::Switch { on: Operand::Copy(p_oob), cases, otherwise: bb_cold1 }, Span { lo: 9, hi: 12 });

        // bb_hot: uses generic `val: T` and returns `T`
        b.start(bb_hot);
        b.assign(p_ret, Value::Use(Operand::Move(p_val)), Span { lo: 13, hi: 18 });
        b.terminate(StmtKind::Return, Span { lo: 19, hi: 22 });

        // bb_cold1 -> bb_cold2: cold concrete panic suffix touching only `idx` and `len`
        b.start(bb_cold1);
        b.assign(p_diff, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(p_idx), rhs: Operand::Copy(p_len) }, Span { lo: 23, hi: 30 });
        b.assign(p_sum, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(p_diff), rhs: Operand::Const(c1) }, Span { lo: 31, hi: 38 });
        b.terminate(StmtKind::Goto(bb_cold2), Span { lo: 39, hi: 40 });

        b.start(bb_cold2);
        let panic_args = b.operands(&[Operand::Copy(p_idx), Operand::Copy(p_sum)]);
        b.terminate(
            StmtKind::Call { callee: panic_callee, args: panic_args, dest: None, target: None, unwind: Unwind::Continue },
            Span { lo: 41, hi: 55 },
        );

        let body = b.finish().unwrap();
        let v = verify(&body).unwrap();
        let res = outline_monomorphic_regions(OWNER_KEY, v, tys.view(), &OutlineOpts::for_generic(1), TestHeap).unwrap();
        assert_eq!(res.stats.outlined_regions, 1);
        assert_eq!(res.stats.cold_regions, 1);
        assert!(res.regions[0].is_cold_suffix);
        assert_eq!(res.regions[0].param_tys.as_slice(), &[t_usize, t_usize]);
        verify(&res.thunk).unwrap();
        verify(&res.regions[0].body).unwrap();
    }

    #[test]
    fn negative_soundness_rejects_type_id_and_mid_region_generic_drop() {
        let mut tys = PortableTys::new_in(blaze_own::testing::heap().alloc());
        let t_u64 = tys.intern(PNode::Uint(UintTy::U64)).unwrap();
        let t_param = tys.intern(PNode::Param(0)).unwrap();
        let param_args = tys.intern_list(&[t_param]).unwrap();

        // Case 1: Function calling `TypeId::of::<T>()` inside an otherwise concrete-looking block.
        let mut b = BodyBuilder::new_with_types_in(tys.view(), TestHeap);
        let l_ret = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let l_arg = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let l_tid = b.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Temp(ExprId(1), Role::Value), mutbl: Mutbl::Mut });
        let c1 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty: t_u64 });
        let tid_callee = b.callee(Callee::Intrinsic { key: TYPE_ID_KEY, args: param_args });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let p_ret = b.local_place(l_ret);
        let p_arg = b.local_place(l_arg);
        let p_tid = b.local_place(l_tid);

        b.start(bb0);
        let empty = b.operands(&[]);
        b.terminate(
            StmtKind::Call { callee: tid_callee, args: empty, dest: Some(p_tid), target: Some(bb1), unwind: Unwind::Continue },
            Span { lo: 0, hi: 10 },
        );
        b.start(bb1);
        b.assign(p_ret, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(p_arg), rhs: Operand::Copy(p_tid) }, Span { lo: 11, hi: 20 });
        b.terminate(StmtKind::Goto(bb2), Span { lo: 21, hi: 22 });
        b.start(bb2);
        b.assign(p_ret, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(p_ret), rhs: Operand::Const(c1) }, Span { lo: 23, hi: 30 });
        b.terminate(StmtKind::Return, Span { lo: 31, hi: 33 });

        let body = b.finish().unwrap();
        let v = verify(&body).unwrap();
        let res = outline_monomorphic_regions(OWNER_KEY, v, tys.view(), &OutlineOpts::for_generic(1), TestHeap).unwrap();
        // bb0 is param-dependent (TypeId::of::<T>), and bb1..bb2 is only 2 blocks / 4 stmts (< threshold) -> NOT outlined!
        assert_eq!(res.stats.outlined_regions, 0, "TypeId::of::<T>() block must never be outlined");

        // Case 2: Dropping generic `T` mid-region splits the region so `drop(T)` NEVER enters any outlined body.
        let mut b2 = BodyBuilder::new_with_types_in(tys.view(), TestHeap);
        let l2_ret = b2.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let l2_t = b2.new_local(LocalDecl { ty: t_param, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let l2_x = b2.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let c2 = b2.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 2 }, ty: t_u64 });
        let b2_0 = b2.new_block(BlockKind::Normal);
        let b2_1 = b2.new_block(BlockKind::Normal);
        let b2_2 = b2.new_block(BlockKind::Normal);
        let p2_ret = b2.local_place(l2_ret);
        let p2_t = b2.local_place(l2_t);
        let p2_x = b2.local_place(l2_x);

        b2.start(b2_0);
        b2.assign(p2_ret, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(p2_x), rhs: Operand::Const(c2) }, Span { lo: 0, hi: 5 });
        b2.terminate(StmtKind::Goto(b2_1), Span { lo: 6, hi: 7 });
        b2.start(b2_1);
        b2.terminate(StmtKind::Drop { place: p2_t, target: b2_2, unwind: Unwind::Continue }, Span { lo: 8, hi: 15 });
        b2.start(b2_2);
        b2.assign(p2_ret, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(p2_ret), rhs: Operand::Const(c2) }, Span { lo: 16, hi: 22 });
        b2.terminate(StmtKind::Return, Span { lo: 23, hi: 25 });

        let body2 = b2.finish().unwrap();
        let v2 = verify(&body2).unwrap();
        let res2 = outline_monomorphic_regions(OWNER_KEY, v2, tys.view(), &OutlineOpts::for_generic(1), TestHeap).unwrap();
        assert_eq!(res2.stats.outlined_regions, 0, "mid-region drop of generic T must never be outlined");

        // Case 3: `size_of::<T>()` blocks outlining.
        let t_i32 = tys.intern(PNode::Int(IntTy::I32)).unwrap();
        let mut b3 = BodyBuilder::new_with_types_in(tys.view(), TestHeap);
        let l3_ret = b3.new_local(LocalDecl { ty: t_u64, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let _l3_x = b3.new_local(LocalDecl { ty: t_i32, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let b3_0 = b3.new_block(BlockKind::Normal);
        let p3_ret = b3.local_place(l3_ret);
        b3.start(b3_0);
        for _ in 0..14 {
            b3.assign(p3_ret, Value::SizeOf(t_param), Span { lo: 0, hi: 5 });
        }
        b3.terminate(StmtKind::Return, Span { lo: 6, hi: 8 });
        let body3 = b3.finish().unwrap();
        let v3 = verify(&body3).unwrap();
        let res3 = outline_monomorphic_regions(OWNER_KEY, v3, tys.view(), &OutlineOpts::for_generic(1), TestHeap).unwrap();
        assert_eq!(res3.stats.outlined_regions, 0, "size_of::<T>() must never be outlined");
    }
}
