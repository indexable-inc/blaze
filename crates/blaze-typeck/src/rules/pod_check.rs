//! Compiler-proven `Pod`, `Zeroable`, `NoPadding`, and Safe Transmute type-checking rules
//! (`blaze-typeck::rules::pod_check`).
//!
//! Lowers concrete portable types (`PTy`) and ADTs (`ItemKey`) from [`World`] through the sealed
//! [`Reads`] recorder into [`blaze_ty::pod_ty::LayoutByteMap`] using a bounded iterative work
//! stack (`MAX_WALK_DEPTH = 32`, `MAX_WALK_STEPS = 4096`, zero direct self-recursion, Rule 18),
//! then delegates to [`blaze_ty::pod_ty`] to emit sealed proof witnesses ([`PodProof`],
//! [`ZeroableProof`], [`NoPaddingProof`], [`SafeTransmuteProof`]).

#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::{Alloc, Vec};
use blaze_ty::pod_ty::{
    ByteRange, LayoutByteMap, NoPaddingProof, PodProof, PodViolation, SafeTransmuteProof,
    TransmuteViolation, ValidByteRanges, ZeroableProof, check_no_padding_layout, check_pod_layout,
    check_safe_transmute, check_zeroable_layout,
};

use crate::diag::At;
use crate::error::{CheckError, Stop};
use crate::ids::{ExprId, FloatTy, IntTy, ItemKey, LangItem, List, Range, UintTy};
use crate::machine::Machine;
use crate::portable::{PNode, PTy, PTys};
use crate::rules::args_inline::{PodAttrKind, TypedFinding};
use crate::rules::{AdtMarker, HeaderPolicy, has_adt_marker};
use crate::ty::{TyView, TypeCtx};
use crate::world::{AdtKind, DiscrRepr, Field, Reads, TypeAttrs, World};

/// Maximum ADT/compound nesting depth during layout traversal (Rule 18).
pub const MAX_WALK_DEPTH: usize = 32;

/// Maximum total visit steps during one layout traversal (Rule 18: bounds DAG fan-out).
pub const MAX_WALK_STEPS: usize = 4096;

/// Target pointer width in bytes (64-bit arm64 / x86-64).
pub const TARGET_PTR_SIZE: u32 = 8;

/// Typed error produced by [`check_pod_adt`], [`check_zeroable_adt`], [`check_no_padding_adt`],
/// and [`check_safe_transmute_call`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PodCheckError {
    /// Layout failed a `Pod` / `Zeroable` / `NoPadding` invariant.
    Pod(PodViolation),
    /// Safe transmute between `src` and `dst` was refused.
    Transmute(TransmuteViolation),
    /// Recursive type cycle or nesting exceeded [`MAX_WALK_DEPTH`].
    DepthLimitExceeded { adt: Option<ItemKey> },
    /// Total traversal steps exceeded [`MAX_WALK_STEPS`].
    StepLimitExceeded,
    /// Required ADT or world definition was unavailable (`None` or `Stop::Need`).
    MissingWorldData { adt: Option<ItemKey> },
    /// Caller's allocator refused memory while building layout maps.
    AllocFailed,
    Allocation(crate::AllocationCause),
    InvalidRangeList(List),
}

blaze_own::enum_from!(PodCheckError {
    Pod(PodViolation),
    Transmute(TransmuteViolation),
});

impl fmt::Display for PodCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PodCheckError::Pod(e) => fmt::Display::fmt(&e, f),
            PodCheckError::Transmute(e) => fmt::Display::fmt(&e, f),
            PodCheckError::DepthLimitExceeded { adt } => {
                write!(f, "POD layout check exceeded depth limit ({MAX_WALK_DEPTH}) or hit cycle at {adt:?}")
            }
            PodCheckError::StepLimitExceeded => {
                write!(f, "POD layout check exceeded step limit ({MAX_WALK_STEPS})")
            }
            PodCheckError::MissingWorldData { adt } => {
                write!(f, "POD layout check missing world definition for {adt:?}")
            }
            PodCheckError::InvalidRangeList(list) => write!(f, "invalid POD pattern range list {list:?}"),
            PodCheckError::Allocation(cause) => write!(f, "POD layout allocation failed: {cause}"),
            PodCheckError::AllocFailed => {
                write!(f, "allocator refused memory during POD layout verification")
            }
        }
    }
}

impl core::error::Error for PodCheckError {}

// -------------------------------------------------------------------------------------------------
// Public Entrypoints
// -------------------------------------------------------------------------------------------------

/// Verifies that concrete ADT `adt` satisfies all `Pod` invariants (zero padding holes, every bit
/// pattern valid, no pointers/references, no `Drop` glue, no `#[non_exhaustive]` enums) and emits
/// a sealed [`PodProof`] witness.
///
/// Queries `world` strictly through [`Reads`] so all `Question::Adt` / `Question::Attrs` /
/// `Question::Lang` / `Question::ImplsOf` dependencies are recorded cleanly.
pub fn check_pod_adt<'a, W: World>(
    world: &W,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<PodProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_pod_adt_in(&mut reads, adt, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) })),
    }
}

/// Shared sans-IO core for [`check_pod_adt`] driven over a sealed [`Reads`] recorder.
pub fn check_pod_adt_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<PodProof, PodCheckError>, Stop> {
    let layout = match build_adt_layout_in(reads, adt, alloc)? {
        Ok(map) => map,
        Err(err) => return Ok(Err(err)),
    };
    Ok(check_pod_layout(&layout).map_err(PodCheckError::from))
}

/// Verifies that concrete ADT `adt` is `Zeroable` and emits a sealed [`ZeroableProof`] witness.
pub fn check_zeroable_adt<'a, W: World>(
    world: &W,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<ZeroableProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_zeroable_adt_in(&mut reads, adt, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) })),
    }
}

/// Shared sans-IO core for [`check_zeroable_adt`] driven over a sealed [`Reads`] recorder.
pub fn check_zeroable_adt_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<ZeroableProof, PodCheckError>, Stop> {
    let layout = match build_adt_layout_in(reads, adt, alloc)? {
        Ok(map) => map,
        Err(err) => return Ok(Err(err)),
    };
    Ok(check_zeroable_layout(&layout).map_err(PodCheckError::from))
}

/// Verifies that concrete ADT `adt` has zero uninitialized padding holes (`NoUninit`) and emits a
/// sealed [`NoPaddingProof`] witness.
pub fn check_no_padding_adt<'a, W: World>(
    world: &W,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<NoPaddingProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_no_padding_adt_in(&mut reads, adt, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) })),
    }
}

/// Shared sans-IO core for [`check_no_padding_adt`] driven over a sealed [`Reads`] recorder.
pub fn check_no_padding_adt_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<NoPaddingProof, PodCheckError>, Stop> {
    let layout = match build_adt_layout_in(reads, adt, alloc)? {
        Ok(map) => map,
        Err(err) => return Ok(Err(err)),
    };
    Ok(check_no_padding_layout(&layout).map_err(PodCheckError::from))
}

/// Type-checks a safe-transmute call `safe_transmute::<src, dst>(x)` over [`World`] + [`PTys`],
/// returning a sealed [`SafeTransmuteProof`] iff `src.size == dst.size`, `src.valid_bits ⊆
/// dst.valid_bits`, zero padding leaks into initialized `dst`, and neither type carries pointers,
/// references, `Drop` glue, or `#[non_exhaustive]` enums.
pub fn check_safe_transmute_call<'a, 'w, W: World>(
    world: &'w W,
    types: PTys<'w>,
    src: PTy,
    dst: PTy,
    alloc: Alloc<'a>,
) -> Result<Result<SafeTransmuteProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_safe_transmute_call_in(&mut reads, types, src, dst, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: None })),
    }
}

/// Shared sans-IO core for [`check_safe_transmute_call`] driven over a sealed [`Reads`] recorder.
pub fn check_safe_transmute_call_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    types: PTys<'w>,
    src: PTy,
    dst: PTy,
    alloc: Alloc<'a>,
) -> Result<Result<SafeTransmuteProof, PodCheckError>, Stop> {
    let src_map = match build_pty_layout_in(reads, types, src, alloc)? {
        Ok(m) => m,
        Err(err) => return Ok(Err(err)),
    };
    let dst_map = match build_pty_layout_in(reads, types, dst, alloc)? {
        Ok(m) => m,
        Err(err) => return Ok(Err(err)),
    };
    let proof = match check_safe_transmute(&src_map, &dst_map) {
        Ok(proof) => proof,
        Err(e) => return Ok(Err(PodCheckError::Transmute(e))),
    };
    // RestrictedMultiByte records only zero validity. Two unrelated ranges
    // can agree on that bit while having disjoint sets of valid values.
    if src != dst {
        for c in dst_map.constraints() {
            if matches!(c.kind, blaze_ty::pod_ty::ScalarConstraintKind::RestrictedMultiByte { .. }) {
                return Ok(Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch {
                    offset: c.offset,
                    len: c.len,
                })));
            }
        }
    }
    Ok(Ok(proof))
}

// -------------------------------------------------------------------------------------------------
// Bounded Iterative Layout Builder (Zero Direct Self-Recursion, Rule 18)
// -------------------------------------------------------------------------------------------------

/// Substitution frame for generic ADT arguments (`Foo<A, B>` -> maps `PNode::Param(i)` to `args[i]`).
#[derive(Clone, Copy)]
struct SubstNode<'w> {
    caller_types: PTys<'w>,
    args: &'w [PTy],
    parent: Option<usize>,
}

/// One frame on the explicit iterative layout-construction work stack.
enum BuildFrame<'a, 'w> {
    Struct {
        types: PTys<'w>,
        fields: &'w [Field],
        next_field: usize,
        packed_max_align: Option<u32>,
        min_align: u32,
        invalid_repr: bool,
        has_drop: bool,
        has_interior_mut: bool,
        valid_range_restricted: bool,
        valid_range_nonzero: bool,
        built: Vec<LayoutByteMap<'a>, Alloc<'a>>,
        subst: Option<usize>,
        pushed_subst: bool,
    },
    Tuple {
        types: PTys<'w>,
        elems: &'w [PTy],
        next_elem: usize,
        built: Vec<LayoutByteMap<'a>, Alloc<'a>>,
        subst: Option<usize>,
    },
    Array {
        count: u32,
    },
    Pat {
        types: PTys<'w>,
        ranges: List,
        base_node: PNode,
    },
}

enum Seed<'w> {
    Adt(ItemKey),
    Pty(PTys<'w>, PTy),
}

fn build_adt_layout_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    build_layout_iter(reads, Seed::Adt(adt), alloc)
}

fn build_pty_layout_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    types: PTys<'w>,
    ty: PTy,
    alloc: Alloc<'a>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    build_layout_iter(reads, Seed::Pty(types, ty), alloc)
}

fn build_layout_iter<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    seed: Seed<'w>,
    alloc: Alloc<'a>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    let mut stack: Vec<BuildFrame<'a, 'w>, Alloc<'a>> = Vec::new_in(alloc);
    let mut substs: Vec<SubstNode<'w>, Alloc<'a>> = Vec::new_in(alloc);
    let mut active_adts: Vec<ItemKey, Alloc<'a>> = Vec::new_in(alloc);
    let mut steps: usize = 0;

    let mut completed: Option<LayoutByteMap<'a>> = match seed {
        Seed::Adt(adt) => {
            match open_adt_node(
                reads,
                adt,
                PTys::EMPTY,
                &[],
                None,
                &mut stack,
                &mut substs,
                &mut active_adts,
                alloc,
            )? {
                Ok(maybe_leaf) => maybe_leaf,
                Err(err) => return Ok(Err(err)),
            }
        }
        Seed::Pty(types, ty) => {
            match dispatch_pty(
                reads,
                types,
                ty,
                None,
                &mut stack,
                &mut substs,
                &mut active_adts,
                &mut steps,
                alloc,
            )? {
                Ok(maybe_leaf) => maybe_leaf,
                Err(err) => return Ok(Err(err)),
            }
        }
    };

    if stack.is_empty() {
        return match completed {
            Some(map) => Ok(Ok(map)),
            None => Ok(Err(PodCheckError::MissingWorldData { adt: None })),
        };
    }

    while !stack.is_empty() {
        steps += 1;
        if steps > MAX_WALK_STEPS {
            return Ok(Err(PodCheckError::StepLimitExceeded));
        }

        if let Some(child_map) = completed.take() {
            let mut finished_frame = false;
            match stack.last_mut() {
                Some(BuildFrame::Struct { built, .. } | BuildFrame::Tuple { built, .. }) => {
                    if let Err(r) = built.try_push(child_map) {
                        return Ok(Err(PodCheckError::Allocation(r.why.into())));
                    }
                }
                Some(BuildFrame::Array { .. } | BuildFrame::Pat { .. }) => {
                    completed = Some(child_map);
                    finished_frame = true;
                }
                None => break,
            }
            if finished_frame {
                if let (Some(frame), Some(child_map)) = (stack.pop(), completed.take()) {
                    match frame {
                        BuildFrame::Array { count } => {
                            let arr = match LayoutByteMap::array_of(&child_map, count, alloc) {
                                Ok(m) => m,
                                Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                            };
                            completed = Some(arr);
                            continue;
                        }
                        BuildFrame::Pat { types: pat_types, ranges: pat_ranges, base_node } => {
                            let restricted = match apply_pat_ranges(
                                pat_types,
                                pat_ranges,
                                base_node,
                                child_map,
                                alloc,
                            ) {
                                Ok(m) => m,
                                Err(e) => return Ok(Err(e)),
                            };
                            completed = Some(restricted);
                            continue;
                        }
                        BuildFrame::Struct { .. } | BuildFrame::Tuple { .. } => {}
                    }
                }
            }
        }

        // Advance the top frame to its next child, or finalize it when all children are built.
        let next_child: Option<(PTys<'w>, PTy, Option<usize>)> = match stack.last_mut() {
            Some(BuildFrame::Struct { types, fields, next_field, subst, .. }) => {
                if let Some(&f) = fields.get(*next_field) {
                    *next_field += 1;
                    Some((*types, f.ty, *subst))
                } else {
                    None
                }
            }
            Some(BuildFrame::Tuple { types, elems, next_elem, subst, .. }) => {
                if let Some(&elem) = elems.get(*next_elem) {
                    *next_elem += 1;
                    Some((*types, elem, *subst))
                } else {
                    None
                }
            }
            Some(BuildFrame::Array { .. } | BuildFrame::Pat { .. }) | None => None,
        };

        if let Some((child_types, child_ty, child_subst)) = next_child {
            match dispatch_pty(
                reads,
                child_types,
                child_ty,
                child_subst,
                &mut stack,
                &mut substs,
                &mut active_adts,
                &mut steps,
                alloc,
            )? {
                Ok(maybe_leaf) => {
                    completed = maybe_leaf;
                }
                Err(err) => return Ok(Err(err)),
            }
            continue;
        }

        // All children of the top frame are finished: assemble and pop.
        let Some(done) = stack.pop() else {
            break;
        };
        let assembled = match done {
            BuildFrame::Struct {
                packed_max_align,
                min_align,
                invalid_repr,
                has_drop,
                has_interior_mut,
                valid_range_restricted,
                valid_range_nonzero,
                built,
                pushed_subst,
                ..
            } => {
                let _ = active_adts.pop();
                if pushed_subst {
                    let _ = substs.pop();
                }
                let mut refs: Vec<&LayoutByteMap<'a>, Alloc<'a>> =
                    match Vec::try_with_capacity_in(built.len().min(super::MAX_INITIAL_CAPACITY), alloc) {
                        Ok(v) => v,
                        Err(cause) => return Ok(Err(PodCheckError::Allocation(cause.into()))),
                    };
                for m in built.iter() {
                    if let Err(r) = refs.try_push(m) {
                        return Ok(Err(PodCheckError::Allocation(r.why.into())));
                    }
                }
                let mut map = match LayoutByteMap::from_fields_with_repr(
                    refs.as_slice(),
                    packed_max_align,
                    min_align,
                    has_drop,
                    alloc,
                ) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                if invalid_repr {
                    map.mark_invalid_repr();
                }
                if has_interior_mut {
                    map.mark_interior_mut(0);
                }
                if valid_range_nonzero {
                    map.mark_nonzero_scalar(0, blaze_ty::Ty::ERROR);
                } else if valid_range_restricted {
                    map.mark_restricted_scalar(0, true, blaze_ty::Ty::ERROR);
                }
                map
            }
            BuildFrame::Tuple { built, .. } => {
                let mut refs: Vec<&LayoutByteMap<'a>, Alloc<'a>> =
                    match Vec::try_with_capacity_in(built.len().min(super::MAX_INITIAL_CAPACITY), alloc) {
                        Ok(v) => v,
                        Err(cause) => return Ok(Err(PodCheckError::Allocation(cause.into()))),
                    };
                for m in built.iter() {
                    if let Err(r) = refs.try_push(m) {
                        return Ok(Err(PodCheckError::Allocation(r.why.into())));
                    }
                }
                match LayoutByteMap::from_fields(refs.as_slice(), false, false, alloc) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                }
            }
            BuildFrame::Array { .. } | BuildFrame::Pat { .. } => {
                return Ok(Err(PodCheckError::MissingWorldData { adt: None }));
            }
        };
        completed = Some(assembled);
    }

    match completed {
        Some(map) => Ok(Ok(map)),
        None => Ok(Err(PodCheckError::MissingWorldData { adt: None })),
    }
}

fn dispatch_pty<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    mut types: PTys<'w>,
    mut ty: PTy,
    mut subst: Option<usize>,
    stack: &mut Vec<BuildFrame<'a, 'w>, Alloc<'a>>,
    substs: &mut Vec<SubstNode<'w>, Alloc<'a>>,
    active_adts: &mut Vec<ItemKey, Alloc<'a>>,
    steps: &mut usize,
    alloc: Alloc<'a>,
) -> Result<Result<Option<LayoutByteMap<'a>>, PodCheckError>, Stop> {
    // Iteratively resolve chains of generic type parameter substitutions `PNode::Param(ix)`.
    let mut param_hops: usize = 0;
    loop {
        *steps += 1;
        if *steps > MAX_WALK_STEPS {
            return Ok(Err(PodCheckError::StepLimitExceeded));
        }
        let Ok(node) = types.node(ty) else {
            return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
        };
        match node {
            PNode::Param(ix) => {
                param_hops += 1;
                if param_hops > MAX_WALK_DEPTH {
                    return Ok(Err(PodCheckError::DepthLimitExceeded { adt: None }));
                }
                let Some(s_idx) = subst else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                let Some(&s) = substs.get(s_idx) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                let Ok(arg_ix) = usize::try_from(ix) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                let Some(&arg_ty) = s.args.get(arg_ix) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                types = s.caller_types;
                ty = arg_ty;
                subst = s.parent;
            }
            PNode::Uint(u) => {
                let (sz, al) = uint_size_align(u);
                let map = if u.is_arbitrary() {
                    LayoutByteMap::restricted_scalar(sz, al, true, map_uint_ty(u), alloc)
                } else {
                    LayoutByteMap::all_bits_valid(sz, al, map_uint_ty(u), alloc)
                };
                let map = match map {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Int(i) => {
                let (sz, al) = int_size_align(i);
                let map = if i.is_arbitrary() {
                    LayoutByteMap::restricted_scalar(sz, al, true, map_int_ty(i), alloc)
                } else {
                    LayoutByteMap::all_bits_valid(sz, al, map_int_ty(i), alloc)
                };
                let map = match map {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Float(f) => {
                let (sz, al) = float_size_align(f);
                let map = match LayoutByteMap::all_bits_valid(sz, al, map_float_ty(f), alloc) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Bool => {
                return Ok(Ok(Some(LayoutByteMap::bool_layout(alloc))));
            }
            PNode::Char => {
                return Ok(Ok(Some(LayoutByteMap::char_layout(alloc))));
            }
            PNode::Ref(_, _) | PNode::OutRef(_) | PNode::FnPtr(_, _) => {
                let map = match LayoutByteMap::reference_layout(
                    TARGET_PTR_SIZE,
                    blaze_ty::Ty::ERROR,
                    alloc,
                ) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Ptr(_, _) => {
                let map = match LayoutByteMap::raw_ptr_layout(
                    TARGET_PTR_SIZE,
                    blaze_ty::Ty::ERROR,
                    alloc,
                ) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Tuple(list) => {
                let Ok(elems) = types.list(list) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                if elems.is_empty() {
                    return Ok(Ok(Some(LayoutByteMap::zst(1, alloc))));
                }
                if stack.len() >= MAX_WALK_DEPTH {
                    return Ok(Err(PodCheckError::DepthLimitExceeded { adt: None }));
                }
                let built = match Vec::try_with_capacity_in(elems.len().min(super::MAX_INITIAL_CAPACITY), alloc) {
                    Ok(v) => v,
                    Err(cause) => return Ok(Err(PodCheckError::Allocation(cause.into()))),
                };
                if let Err(r) = stack
                    .try_push(BuildFrame::Tuple { types, elems, next_elem: 0, built, subst })
                {
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                return Ok(Ok(None));
            }
            PNode::Array(elem_ty, len_ty) => {
                let Ok(PNode::ConstValue { bits, .. }) = types.node(len_ty) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                let Ok(count) = u32::try_from(bits) else {
                    return Ok(Err(PodCheckError::Pod(PodViolation::LayoutOverflow)));
                };
                if stack.len() >= MAX_WALK_DEPTH {
                    return Ok(Err(PodCheckError::DepthLimitExceeded { adt: None }));
                }
                if let Err(r) = stack.try_push(BuildFrame::Array { count }) {
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                // Continue iteratively to dispatch `elem_ty` as the child of `BuildFrame::Array`.
                ty = elem_ty;
            }
            PNode::Pat(base_ty, ranges) => {
                let Ok(base_node) = types.node(base_ty) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                if stack.len() >= MAX_WALK_DEPTH {
                    return Ok(Err(PodCheckError::DepthLimitExceeded { adt: None }));
                }
                if let Err(r) = stack.try_push(BuildFrame::Pat { types, ranges, base_node }) {
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                ty = base_ty;
            }
            PNode::Adt(adt_key, args_list) => {
                let args = types.list(args_list)?;
                return open_adt_node(
                    reads,
                    adt_key,
                    types,
                    args,
                    subst,
                    stack,
                    substs,
                    active_adts,
                    alloc,
                );
            }
            PNode::FnDef(_, _) => {
                return Ok(Ok(Some(LayoutByteMap::zst(1, alloc))));
            }
            PNode::Never
            | PNode::Str
            | PNode::Slice(_)
            | PNode::Record(_, _)
            | PNode::Union(_)
            | PNode::Closure { .. }
            | PNode::Future(_, _, _)
            | PNode::Coroutine { .. }
            | PNode::Alias { .. }
            | PNode::Opaque(_, _)
            | PNode::Infer
            | PNode::Error
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Dynamic(_)
            | PNode::ExTrait(_, _)
            | PNode::ExProj { .. }
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => {
                return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
            }
        }
    }
}

fn open_adt_node<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    caller_types: PTys<'w>,
    args: &'w [PTy],
    parent_subst: Option<usize>,
    stack: &mut Vec<BuildFrame<'a, 'w>, Alloc<'a>>,
    substs: &mut Vec<SubstNode<'w>, Alloc<'a>>,
    active_adts: &mut Vec<ItemKey, Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<Result<Option<LayoutByteMap<'a>>, PodCheckError>, Stop> {
    // Check `PhantomData<T>` lang item: always ZST align 1 with no runtime fields.
    if reads.lang_item(LangItem::PhantomData)? == Some(adt) {
        return Ok(Ok(Some(LayoutByteMap::zst(1, alloc))));
    }

    let attrs = reads.attrs(adt)?;
    let Some(def) = reads.adt(adt)? else {
        return Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) }));
    };

    let has_drop = match reads.lang_item(LangItem::Drop)? {
        Some(tr) => has_adt_marker(reads, adt, AdtMarker::Drop(tr), HeaderPolicy::Pod)?,
        None => false,
    };
    let has_interior_mut = attrs.is_interior_mut() || match reads.lang_item(LangItem::Freeze)? {
        Some(tr) => has_adt_marker(reads, adt, AdtMarker::NegativeFreeze(tr), HeaderPolicy::Pod)?,
        None => false,
    };
    let packed_max_align = attrs.repr_packed_max_align();
    let min_align = attrs.repr_min_align();
    let invalid_repr = !attrs.has_pod_repr();
    let valid_range_restricted = attrs.has_restricted_valid_range();
    let valid_range_nonzero = attrs.has_nonzero_valid_range();
    let non_exhaustive = (attrs.0 & TypeAttrs::NON_EXHAUSTIVE) != 0;

    match def.kind {
        AdtKind::Struct => {
            if stack.len() >= MAX_WALK_DEPTH || active_adts.iter().any(|&k| k == adt) {
                return Ok(Err(PodCheckError::DepthLimitExceeded { adt: Some(adt) }));
            }
            let Some(variant) = def.variants.first() else {
                let mut z = LayoutByteMap::zst(min_align, alloc);
                if invalid_repr {
                    z.mark_invalid_repr();
                }
                if has_drop {
                    z.mark_drop_glue(0);
                }
                if has_interior_mut {
                    z.mark_interior_mut(0);
                }
                return Ok(Ok(Some(z)));
            };
            let fields = def.checked_fields(variant)?;
            if fields.is_empty() {
                let mut z = LayoutByteMap::zst(min_align, alloc);
                if invalid_repr {
                    z.mark_invalid_repr();
                }
                if has_drop {
                    z.mark_drop_glue(0);
                }
                if has_interior_mut {
                    z.mark_interior_mut(0);
                }
                return Ok(Ok(Some(z)));
            }
            if let Err(r) = active_adts.try_push(adt) {
                return Ok(Err(PodCheckError::Allocation(r.why.into())));
            }
            let (child_subst, pushed_subst) = if !args.is_empty() {
                let idx = substs.len();
                if let Err(r) = substs
                    .try_push(SubstNode { caller_types, args, parent: parent_subst })
                {
                    let _ = active_adts.pop();
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                (Some(idx), true)
            } else {
                (None, false)
            };
            let built = match Vec::try_with_capacity_in(fields.len().min(super::MAX_INITIAL_CAPACITY), alloc) {
                Ok(v) => v,
                Err(cause) => {
                    let _ = active_adts.pop();
                    if pushed_subst {
                        let _ = substs.pop();
                    }
                    return Ok(Err(PodCheckError::Allocation(cause.into())));
                }
            };
            if let Err(r) = stack
                .try_push(BuildFrame::Struct {
                    types: def.types,
                    fields,
                    next_field: 0,
                    packed_max_align,
                    min_align,
                    invalid_repr,
                    has_drop,
                    has_interior_mut,
                    valid_range_restricted,
                    valid_range_nonzero,
                    built,
                    subst: child_subst,
                    pushed_subst,
                })
            {
                let _ = active_adts.pop();
                if pushed_subst {
                    let _ = substs.pop();
                }
                return Ok(Err(PodCheckError::Allocation(r.why.into())));
            }
            Ok(Ok(None))
        }
        AdtKind::Enum => {
            if non_exhaustive {
                let map = match LayoutByteMap::non_exhaustive_enum(1, 1, alloc) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                return Ok(Ok(Some(map)));
            }
            let has_zero_discr = !attrs.enum_lacks_zero_discr();
            let all_unit = def.variants.iter().all(|v| v.fields.len == 0);
            if all_unit {
                let mut map = match build_unit_enum_layout(
                    attrs.discr(),
                    def.variants.len(),
                    has_zero_discr,
                    alloc,
                ) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(PodCheckError::Pod(v))),
                };
                if has_drop {
                    map.mark_drop_glue(0);
                }
                if has_interior_mut {
                    map.mark_interior_mut(0);
                }
                return Ok(Ok(Some(map)));
            }
            // Tagged enum with data payloads: conservative non-POD restricted scalar/tag.
            let (tag_size, tag_align) = discr_size_align(attrs.discr(), def.variants.len());
            let mut map = match LayoutByteMap::restricted_scalar(
                tag_size,
                tag_align,
                false,
                blaze_ty::Ty::ERROR,
                alloc,
            ) {
                Ok(m) => m,
                Err(v) => return Ok(Err(PodCheckError::Pod(v))),
            };
            if has_drop {
                map.mark_drop_glue(0);
            }
            if has_interior_mut {
                map.mark_interior_mut(0);
            }
            Ok(Ok(Some(map)))
        }
        AdtKind::Union => {
            // Unions may contain uninitialized inactive-variant bytes unless proven otherwise.
            let mut map = LayoutByteMap::unsized_or_opaque(alloc);
            if has_drop {
                map.mark_drop_glue(0);
            }
            if has_interior_mut {
                map.mark_interior_mut(0);
            }
            Ok(Ok(Some(map)))
        }
    }
}

fn build_unit_enum_layout<'a>(
    discr: DiscrRepr,
    variant_count: usize,
    has_zero_discr: bool,
    alloc: Alloc<'a>,
) -> Result<LayoutByteMap<'a>, PodViolation> {
    if variant_count == 0 {
        return Ok(LayoutByteMap::zst(1, alloc));
    }
    let (size, align) = discr_size_align(discr, variant_count);
    if size == 1 {
        if has_zero_discr && variant_count >= 256 {
            return LayoutByteMap::all_bits_valid(1, 1, blaze_ty::Ty::uint(blaze_ty::UintTy::U8), alloc);
        }
        let ranges = if has_zero_discr {
            let max_tag = u8::try_from(variant_count - 1).unwrap_or(u8::MAX);
            ValidByteRanges::from_range(0, max_tag).unwrap_or(ValidByteRanges::ZERO_ONLY)
        } else {
            let max_tag = u8::try_from(variant_count).unwrap_or(u8::MAX).max(1);
            ValidByteRanges::from_range(1, max_tag).unwrap_or(ValidByteRanges::NON_ZERO_U8)
        };
        return Ok(LayoutByteMap::restricted_byte(
            ranges,
            blaze_ty::Ty::uint(blaze_ty::UintTy::U8),
            alloc,
        ));
    }
    LayoutByteMap::restricted_scalar(size, align, has_zero_discr, blaze_ty::Ty::ERROR, alloc)
}

fn discr_size_align(discr: DiscrRepr, variant_count: usize) -> (u32, u32) {
    match discr {
        DiscrRepr::Uint(u) => uint_size_align(u),
        DiscrRepr::Int(i) => int_size_align(i),
        DiscrRepr::Unread => {
            if variant_count <= 256 {
                (1, 1)
            } else if variant_count <= 65_536 {
                (2, 2)
            } else {
                (4, 4)
            }
        }
    }
}

/// Applies canonical `PNode::Pat(base, ranges)` restrictions onto `base_map`.
fn apply_pat_ranges<'a>(
    types: PTys<'_>,
    ranges_list: List,
    base_node: PNode,
    base_map: LayoutByteMap<'a>,
    alloc: Alloc<'a>,
) -> Result<LayoutByteMap<'a>, PodCheckError> {
    let invalid = || PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
    // Replacing the layout with a restricted scalar loses structural flags
    // and marks every byte initialized. Neither is valid for e.g. a refined
    // pointer or a const set of padded structs.
    if base_map.flags() != Default::default() || base_map.first_padding_hole().is_some() {
        return Err(invalid());
    }
    let items = types.list_slice(ranges_list).ok_or(PodCheckError::InvalidRangeList(ranges_list))?;
    if items.is_empty() {
        return Err(invalid());
    }
    // Const-set patterns begin with a `PNode::Never` sentinel: treat conservatively as restricted.
    if items.first().is_some_and(|&first| matches!(types.node(first), Ok(PNode::Never))) {
        let sz = base_map.size_u32().map_err(PodCheckError::Pod)?;
        if sz == 0 {
            return Ok(base_map);
        }
        return LayoutByteMap::restricted_scalar(
            sz,
            base_map.align(),
            false,
            blaze_ty::Ty::ERROR,
            alloc,
        )
        .map_err(PodCheckError::Pod);
    }

    if items.len() % 2 != 0 {
        return Err(invalid());
    }
    // Range pattern pairs `(lo, hi)` over unsigned/signed scalar types.
    if matches!(base_node, PNode::Uint(UintTy::U8)) {
        let mut parsed = crate::scratch_vec::<ByteRange>(alloc);
        let mut idx = 0usize;
        while let (Some(&lo_item), Some(&hi_item)) = (items.get(idx), items.get(idx + 1)) {
            let (Ok(PNode::ConstValue { bits: lo, .. }), Ok(PNode::ConstValue { bits: hi, .. })) =
                (types.node(lo_item), types.node(hi_item))
            else {
                return Err(invalid());
            };
            let (Ok(lo8), Ok(hi8)) = (u8::try_from(lo), u8::try_from(hi)) else {
                return Err(invalid());
            };
            // canonical_ranges joins runs touching opposite ends of the domain.
            // Dropping the wrapping run would understate the source's possible bytes.
            if let Some(br) = ByteRange::new(lo8, hi8) {
                with alloc = alloc { parsed.try_push(br) }.map_err(|r| r.why)
            } else {
                with alloc = alloc {
                    parsed.try_extend_from_slice(&[ByteRange { lo: lo8, hi: u8::MAX }, ByteRange { lo: 0, hi: hi8 }])
                }
            }.map_err(|cause| PodCheckError::Allocation(cause.into()))?;
            idx += 2;
        }
        if let Some(vr) = ValidByteRanges::from_ranges(parsed.as_slice()) {
            return Ok(LayoutByteMap::restricted_byte(
                vr,
                blaze_ty::Ty::uint(blaze_ty::UintTy::U8),
                alloc,
            ));
        }
    }

    // Multi-byte integer range patterns (e.g. `u32 is 1..=u32::MAX` == NonZeroU32).
    if let PNode::Uint(u) = base_node {
        let (sz, al) = uint_size_align(u);
        let full_max: u128 = match sz {
            1 => u128::from(u8::MAX),
            2 => u128::from(u16::MAX),
            4 => u128::from(u32::MAX),
            8 => u128::from(u64::MAX),
            _ => u128::MAX,
        };
        let mut covers_zero = false;
        let mut covers_all = false;
        let mut exact_nonzero = false;
        for pair in items.chunks_exact(2) {
            let &[lo_item, hi_item] = pair else { return Err(invalid()) };
            let (Ok(PNode::ConstValue { bits: lo, .. }), Ok(PNode::ConstValue { bits: hi, .. })) =
                (types.node(lo_item), types.node(hi_item))
            else {
                return Err(invalid());
            };
            if lo > full_max || hi > full_max {
                return Err(invalid());
            }
            if items.len() == 2 && hi == full_max {
                covers_all = lo == 0;
                exact_nonzero = lo == 1 && !u.is_arbitrary();
            }
            if lo == 0 || hi < lo {
                covers_zero = true;
            }
        }
        if covers_all {
            return Ok(base_map);
        }
        if exact_nonzero {
            return LayoutByteMap::non_zero_int(sz, al, map_uint_ty(u), alloc)
                .map_err(PodCheckError::Pod);
        }
        return LayoutByteMap::restricted_scalar(sz, al, covers_zero, map_uint_ty(u), alloc)
            .map_err(PodCheckError::Pod);
    }

    // Any other pattern refinement conservatively restricts the scalar.
    let sz = base_map.size_u32().map_err(PodCheckError::Pod)?;
    if sz == 0 {
        return Ok(base_map);
    }
    LayoutByteMap::restricted_scalar(sz, base_map.align(), false, blaze_ty::Ty::ERROR, alloc)
        .map_err(PodCheckError::Pod)
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Body-level `#[blaze::pod]` and `#[blaze::zeroable]` verifier: checks every distinct
    /// marked ADT referenced by parameter patterns or expressions in the body and emits
    /// [`TypedFinding::PodInvariant`] for any violated layout or bit-validity requirement.
    pub(crate) fn pod_zeroable_adts(&mut self) -> Result<(), Stop> {
        let alloc = self.alloc;
        let mut checked = blaze_hash::HashSet::new_in(alloc);

        // 1. Check ADTs named in parameter patterns (even if unused in the body).
        for &p in self.body.params {
            let t = self.checked_pat_ty(p)?;
            let TyView::Adt(adt, _) = self.view(t) else {
                continue;
            };
            if !checked.insert(adt) {
                continue;
            }
            let at = self.range_of(At::Pat(p));
            self.check_marked_pod_zeroable_adt(adt, at)?;
        }

        // 2. Check ADTs appearing as expression types (struct literals, tuple ctors, locals, returns).
        for i in 0..self.body.exprs.len() {
            let e = ExprId(crate::table_index(i)?);
            let t = self.checked_expr_ty(e)?;
            let TyView::Adt(adt, _) = self.view(t) else {
                continue;
            };
            if !checked.insert(adt) {
                continue;
            }
            let at = self.range_of(At::Expr(e));
            self.check_marked_pod_zeroable_adt(adt, at)?;
        }
        Ok(())
    }

    fn check_marked_pod_zeroable_adt(&mut self, adt: ItemKey, at: Range) -> Result<(), Stop> {
        let attrs = self.reads.attrs(adt)?;
        if !attrs.is_pod() && !attrs.is_zeroable() {
            return Ok(());
        }
        // Both markers require a complete layout. A partial walk proves neither.
        let layout = match build_adt_layout_in(&mut self.reads, adt, self.alloc)? {
            Ok(layout) => Ok(layout),
            Err(PodCheckError::Pod(v)) => Err(v),
            Err(PodCheckError::DepthLimitExceeded { .. } | PodCheckError::StepLimitExceeded) => {
                return Err(CheckError::Limit(crate::error::Limit::Steps).into());
            }
            Err(PodCheckError::MissingWorldData { adt: missing }) => {
                let question = crate::world::Question::Adt(missing.unwrap_or(adt));
                return Err(CheckError::Malformed(crate::error::Malformed::NoRecord(question)).into());
            }
            Err(PodCheckError::InvalidRangeList(list)) => {
                return Err(CheckError::Malformed(crate::error::Malformed::List {
                    column: "types.lists", start: list.start, len: list.len,
                }).into());
            }
            Err(PodCheckError::Allocation(cause)) => return Err(crate::error::table_alloc(cause.into()).into()),
            Err(PodCheckError::AllocFailed) => return Err(CheckError::Limit(crate::error::Limit::Table).into()),
            Err(PodCheckError::Transmute(_)) => {
                return Err(CheckError::Unported("ADT layout returned a transmute violation").into());
            }
        };
        for (enabled, kind) in [(attrs.is_pod(), PodAttrKind::Pod), (attrs.is_zeroable(), PodAttrKind::Zeroable)] {
            if !enabled {
                continue;
            }
            let verdict = match &layout {
                Ok(map) => match kind {
                    PodAttrKind::Pod => check_pod_layout(map).map(|_| ()),
                    PodAttrKind::Zeroable => check_zeroable_layout(map).map(|_| ()),
                },
                Err(violation) => Err(*violation),
            };
            if let Err(violation) = verdict {
                self.typed_findings.push(TypedFinding::PodInvariant { adt, kind, violation, at });
            }
        }
        Ok(())
    }
}

#[inline]
fn uint_size_align(u: UintTy) -> (u32, u32) {
    match u {
        UintTy::U8 => (1, 1),
        UintTy::U16 => (2, 2),
        UintTy::U32 => (4, 4),
        UintTy::U64 => (8, 8),
        UintTy::U128 => (16, 16),
        UintTy::Usize => (TARGET_PTR_SIZE, TARGET_PTR_SIZE),
        UintTy::Bits(w) => {
            let b = u32::from(UintTy::Bits(w).storage_bytes(64));
            (b, b)
        }
    }
}

#[inline]
fn int_size_align(i: IntTy) -> (u32, u32) {
    match i {
        IntTy::I8 => (1, 1),
        IntTy::I16 => (2, 2),
        IntTy::I32 => (4, 4),
        IntTy::I64 => (8, 8),
        IntTy::I128 => (16, 16),
        IntTy::Isize => (TARGET_PTR_SIZE, TARGET_PTR_SIZE),
        IntTy::Bits(w) => {
            let b = u32::from(IntTy::Bits(w).storage_bytes(64));
            (b, b)
        }
    }
}

#[inline]
const fn float_size_align(f: FloatTy) -> (u32, u32) {
    match f {
        FloatTy::F16 => (2, 2),
        FloatTy::F32 => (4, 4),
        FloatTy::F64 => (8, 8),
        FloatTy::F128 => (16, 16),
    }
}

#[inline]
const fn map_uint_ty(u: UintTy) -> blaze_ty::Ty {
    blaze_ty::Ty::uint(match u {
        UintTy::Usize => blaze_ty::UintTy::Usize,
        UintTy::U8 => blaze_ty::UintTy::U8,
        UintTy::U16 => blaze_ty::UintTy::U16,
        UintTy::U32 => blaze_ty::UintTy::U32,
        UintTy::U64 => blaze_ty::UintTy::U64,
        UintTy::U128 => blaze_ty::UintTy::U128,
        UintTy::Bits(w) => match UintTy::Bits(w).storage_bits(64) {
            8 => blaze_ty::UintTy::U8,
            16 => blaze_ty::UintTy::U16,
            32 => blaze_ty::UintTy::U32,
            64 => blaze_ty::UintTy::U64,
            _ => blaze_ty::UintTy::U128,
        },
    })
}

#[inline]
const fn map_int_ty(i: IntTy) -> blaze_ty::Ty {
    blaze_ty::Ty::int(match i {
        IntTy::Isize => blaze_ty::IntTy::Isize,
        IntTy::I8 => blaze_ty::IntTy::I8,
        IntTy::I16 => blaze_ty::IntTy::I16,
        IntTy::I32 => blaze_ty::IntTy::I32,
        IntTy::I64 => blaze_ty::IntTy::I64,
        IntTy::I128 => blaze_ty::IntTy::I128,
        IntTy::Bits(w) => match IntTy::Bits(w).storage_bits(64) {
            8 => blaze_ty::IntTy::I8,
            16 => blaze_ty::IntTy::I16,
            32 => blaze_ty::IntTy::I32,
            64 => blaze_ty::IntTy::I64,
            _ => blaze_ty::IntTy::I128,
        },
    })
}

#[inline]
const fn map_float_ty(f: FloatTy) -> blaze_ty::Ty {
    blaze_ty::Ty::float(match f {
        FloatTy::F16 => blaze_ty::FloatTy::F16,
        FloatTy::F32 => blaze_ty::FloatTy::F32,
        FloatTy::F64 => blaze_ty::FloatTy::F64,
        FloatTy::F128 => blaze_ty::FloatTy::F128,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fixture::Fx;
    use crate::ids::Mutbl;
    use crate::world::Question;

    #[test]
    fn check_pod_adt_accepts_aligned_packed_nested_and_array_structs() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u16_ = fx.u16();
        let u32_ = fx.u32();
        let arr4 = fx.array(u32_, 4);

        // Aligned `#[repr(C)]` 8-byte header: `{ magic: u32, ver: u16, flags: u16 }`
        let header = fx.strukt("Header", 0, &[("magic", u32_), ("ver", u16_), ("flags", u16_)]);
        fx.set_attrs(header, TypeAttrs(TypeAttrs::REPR_C));
        let header_ty = Fx::adt(&mut fx, header, &[]);

        // Nested `#[repr(C)]` struct containing `Header` + `[u32; 4]` = 24 bytes, align 4, zero holes.
        let packet = fx.strukt("Packet", 0, &[("hdr", header_ty), ("words", arr4)]);
        fx.set_attrs(packet, TypeAttrs(TypeAttrs::REPR_C));

        // `#[repr(C, packed)]` `(u8, u32)` = 5 bytes, align 1, zero holes!
        let packed = fx.strukt("PackedPair", 0, &[("tag", u8_), ("val", u32_)]);
        fx.set_attrs(packed, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::PACKED));

        // `#[repr(transparent)]` newtype around `u32` = 4 bytes, align 4, zero holes!
        let transparent_u32 = fx.strukt("Word", 0, &[("0", u32_)]);
        fx.set_attrs(transparent_u32, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));

        // Generic `#[repr(C)]` pair `Pair<T> { a: T, b: T }` instantiated inside `TwoU32s { p: Pair<u32> }`.
        let t0 = fx.param(0);
        let pair = fx.strukt("Pair", 1, &[("a", t0), ("b", t0)]);
        fx.set_attrs(pair, TypeAttrs(TypeAttrs::REPR_C));
        let pair_u32 = Fx::adt(&mut fx, pair, &[u32_]);
        let two_u32s = fx.strukt("TwoU32s", 0, &[("p", pair_u32)]);
        fx.set_attrs(two_u32s, TypeAttrs(TypeAttrs::REPR_C));

        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();

        let p_hdr = check_pod_adt(&fx, header, alloc)
            .expect("check")
            .expect("Header is Pod");
        assert_eq!(p_hdr.size(), 8);
        assert_eq!(p_hdr.align(), 4);

        let p_pkt = check_pod_adt(&fx, packet, alloc)
            .expect("check")
            .expect("Packet is Pod");
        assert_eq!(p_pkt.size(), 24);
        assert_eq!(p_pkt.align(), 4);

        let p_packed = check_pod_adt(&fx, packed, alloc)
            .expect("check")
            .expect("PackedPair is Pod");
        assert_eq!(p_packed.size(), 5);
        assert_eq!(p_packed.align(), 1);

        let p_trans = check_pod_adt(&fx, transparent_u32, alloc)
            .expect("check")
            .expect("transparent Word is Pod");
        assert_eq!(p_trans.size(), 4);
        assert_eq!(p_trans.align(), 4);

        let p_gen = check_pod_adt(&fx, two_u32s, alloc)
            .expect("check")
            .expect("TwoU32s is Pod");
        assert_eq!(p_gen.size(), 8);
        assert_eq!(p_gen.align(), 4);

        // Verify `Reads` records `Question::Adt` and `Question::Attrs`.
        let mut reads = Reads::new_in(&fx, alloc);
        let _ = check_pod_adt_in(&mut reads, packet, alloc).expect("reads check");
        let (read_list, _) = reads.finish(alloc);
        assert!(read_list.holds(&Question::Adt(packet)));
        assert!(read_list.holds(&Question::Attrs(packet)));
        assert!(read_list.holds(&Question::Adt(header)));
    }

    #[test]
    fn check_pod_adt_rejects_repr_rust_padding_bool_char_nonzero_unsafe_cell_refs_ptrs_drop_non_exhaustive_and_cycles() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u32_ = fx.u32();
        let bool_ = fx.ty(PNode::Bool);
        let char_ = fx.ty(PNode::Char);
        let ref_u32 = fx.r(Mutbl::Not, u32_);
        let ptr_u8 = fx.ty(PNode::Ptr(Mutbl::Not, u8_));

        // 0. `#[repr(Rust)]` struct -> InvalidRepr for Pod, allowed for Zeroable!
        let rust_repr = fx.strukt("RustRepr", 0, &[("a", u32_), ("b", u32_)]);
        let rust_repr_ty = Fx::adt(&mut fx, rust_repr, &[]);
        let nested_rust_repr = fx.strukt("NestedRustRepr", 0, &[("ok", u32_), ("bad", rust_repr_ty)]);
        fx.set_attrs(nested_rust_repr, TypeAttrs(TypeAttrs::REPR_C));

        // 1. `#[repr(C)]` padding hole `(u8, u32)` -> offset 1, len 3.
        let padded = fx.strukt("Padded", 0, &[("a", u8_), ("b", u32_)]);
        fx.set_attrs(padded, TypeAttrs(TypeAttrs::REPR_C));

        // 1b. `#[repr(C, align(16))]` trailing padding `(u32,)` -> offset 4, len 12.
        let over_aligned = fx.strukt("OverAligned", 0, &[("x", u32_)]);
        fx.set_attrs(over_aligned, TypeAttrs(TypeAttrs::REPR_C).with_repr_align_log2(Some(4)));

        // 2. Bool field -> RestrictedBitPattern for Pod, allowed for Zeroable.
        let with_bool = fx.strukt("WithBool", 0, &[("flag", bool_)]);
        fx.set_attrs(with_bool, TypeAttrs(TypeAttrs::REPR_C));

        // 2b. Char field -> RestrictedBitPattern for Pod.
        let with_char = fx.strukt("WithChar", 0, &[("ch", char_)]);
        fx.set_attrs(with_char, TypeAttrs(TypeAttrs::REPR_C));

        // 2c. `NonZeroU32` (both `#[rustc_layout_scalar_valid_range_start(1)]` and pattern type) -> rejected by Pod & Zeroable.
        let nz_adt = fx.strukt("NonZeroU32", 0, &[("0", u32_)]);
        fx.set_attrs(
            nz_adt,
            TypeAttrs(
                TypeAttrs::REPR_TRANSPARENT
                    | TypeAttrs::SCALAR_VALID_RANGE_RESTRICTED
                    | TypeAttrs::SCALAR_VALID_RANGE_NONZERO,
            ),
        );
        let nz_adt_ty = Fx::adt(&mut fx, nz_adt, &[]);
        let with_nz = fx.strukt("WithNonZero", 0, &[("n", nz_adt_ty)]);
        fx.set_attrs(with_nz, TypeAttrs(TypeAttrs::REPR_C));

        // 2d. `NonNull<u8>` (`#[repr(transparent)]` + `SCALAR_VALID_RANGE_NONZERO` around `*const u8`) -> rejected by Pod & Zeroable.
        let non_null = fx.strukt("NonNullU8", 0, &[("ptr", ptr_u8)]);
        fx.set_attrs(
            non_null,
            TypeAttrs(
                TypeAttrs::REPR_TRANSPARENT
                    | TypeAttrs::SCALAR_VALID_RANGE_RESTRICTED
                    | TypeAttrs::SCALAR_VALID_RANGE_NONZERO,
            ),
        );

        // 2e. `UnsafeCell<u32>` via `INTERIOR_MUT` -> InteriorMutability for Pod.
        let unsafe_cell = fx.strukt("UnsafeCellU32", 0, &[("value", u32_)]);
        fx.set_attrs(unsafe_cell, TypeAttrs(TypeAttrs::REPR_TRANSPARENT | TypeAttrs::INTERIOR_MUT));
        let unsafe_cell_ty = Fx::adt(&mut fx, unsafe_cell, &[]);
        let with_cell = fx.strukt("WithCell", 0, &[("c", unsafe_cell_ty)]);
        fx.set_attrs(with_cell, TypeAttrs(TypeAttrs::REPR_C));

        // 3. Ref field -> PointerOrRef for both Pod and Zeroable.
        let with_ref = fx.strukt("WithRef", 0, &[("r", ref_u32)]);
        fx.set_attrs(with_ref, TypeAttrs(TypeAttrs::REPR_C));

        // 4. Raw ptr field -> PointerOrRef for Pod, allowed for Zeroable.
        let with_ptr = fx.strukt("WithPtr", 0, &[("p", ptr_u8)]);
        fx.set_attrs(with_ptr, TypeAttrs(TypeAttrs::REPR_C));

        // 5. Drop impl -> DropGlue.
        let drop_tr = fx.tr("Drop", 1, Default::default(), &[]);
        fx.lang(LangItem::Drop, drop_tr);
        let droppable = fx.strukt("Droppable", 0, &[("x", u32_)]);
        fx.set_attrs(droppable, TypeAttrs(TypeAttrs::REPR_C));
        let droppable_ty = Fx::adt(&mut fx, droppable, &[]);
        fx.imp("DropForDroppable", 0, droppable_ty, Some((drop_tr, &[])), &[], Default::default());

        // 6. `#[non_exhaustive]` enum -> NonExhaustiveEnum.
        let (non_ex, _) = fx.enum_("Status", 0, &[("Ok", &[]), ("Err", &[])]);
        fx.set_attrs(
            non_ex,
            TypeAttrs(TypeAttrs::NON_EXHAUSTIVE).with_discr(DiscrRepr::Uint(UintTy::U8)),
        );

        // 6b. Unit enum WITH 0 discriminant -> Zeroable, NOT Pod.
        let (zero_enum, _) = fx.enum_("ZeroEnum", 0, &[("Zero", &[]), ("One", &[])]);
        fx.set_attrs(zero_enum, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));

        // 6c. Unit enum WITHOUT 0 discriminant (`A = 1, B = 2`) -> rejected by BOTH Pod and Zeroable!
        let (nonzero_enum, _) = fx.enum_("NonZeroEnum", 0, &[("One", &[]), ("Two", &[])]);
        fx.set_attrs(
            nonzero_enum,
            TypeAttrs(TypeAttrs::ENUM_NO_ZERO_DISCR).with_discr(DiscrRepr::Uint(UintTy::U8)),
        );

        // 7. Build a 35-deep chain (> MAX_WALK_DEPTH = 32) to verify bounded iterative traversal!
        let mut cur_ty = u32_;
        let mut deep_adt = padded;
        for i in 0..35u32 {
            let name = blaze_own::format_in!(blaze_own::testing::heap().alloc(), "Deep{i}");
            let s = fx.strukt(&name, 0, &[("inner", cur_ty)]);
            fx.set_attrs(s, TypeAttrs(TypeAttrs::REPR_C));
            cur_ty = Fx::adt(&mut fx, s, &[]);
            deep_adt = s;
        }
        fx.set_attrs(deep_adt, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::POD | TypeAttrs::ZEROABLE));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();

        assert_eq!(
            check_pod_adt(&fx, rust_repr, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::InvalidRepr { field: None }))
        );
        assert!(check_zeroable_adt(&fx, rust_repr, alloc).expect("check").is_ok());

        assert_eq!(
            check_pod_adt(&fx, nested_rust_repr, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::InvalidRepr { field: Some(1) }))
        );

        let pad_err = check_pod_adt(&fx, padded, alloc).expect("check").unwrap_err();
        assert_eq!(pad_err, PodCheckError::Pod(PodViolation::PaddingHole { offset: 1, len: 3 }));
        let pad_msg = blaze_own::format_in!(alloc, "{pad_err}");
        assert!(pad_msg.contains("3-byte") && pad_msg.contains("offset 1") && pad_msg.contains("_pad: [u8; 3]"), "pad msg: {pad_msg}");
        // Padded struct is still Zeroable!
        assert!(check_zeroable_adt(&fx, padded, alloc).expect("check").is_ok());

        assert_eq!(
            check_pod_adt(&fx, over_aligned, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::PaddingHole { offset: 4, len: 12 }))
        );

        assert_eq!(
            check_pod_adt(&fx, with_bool, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern {
                field: 0,
                ty: blaze_ty::Ty::BOOL,
            }))
        );
        assert!(check_zeroable_adt(&fx, with_bool, alloc).expect("check").is_ok());

        assert_eq!(
            check_pod_adt(&fx, with_char, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern {
                field: 0,
                ty: blaze_ty::Ty::CHAR,
            }))
        );

        assert!(matches!(
            check_pod_adt(&fx, with_nz, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));
        assert!(matches!(
            check_zeroable_adt(&fx, with_nz, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));

        assert!(matches!(
            check_pod_adt(&fx, non_null, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        ));
        assert!(matches!(
            check_zeroable_adt(&fx, non_null, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));

        assert_eq!(
            check_pod_adt(&fx, with_cell, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::InteriorMutability { field: 0 }))
        );

        assert_eq!(
            check_pod_adt(&fx, with_ref, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        );
        assert_eq!(
            check_zeroable_adt(&fx, with_ref, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        );

        assert_eq!(
            check_pod_adt(&fx, with_ptr, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        );
        assert!(check_zeroable_adt(&fx, with_ptr, alloc).expect("check").is_ok());

        assert_eq!(
            check_pod_adt(&fx, droppable, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::DropGlue { field: 0 }))
        );

        assert_eq!(
            check_pod_adt(&fx, non_ex, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::NonExhaustiveEnum))
        );

        assert!(check_pod_adt(&fx, zero_enum, alloc).expect("check").is_err());
        assert!(check_zeroable_adt(&fx, zero_enum, alloc).expect("check").is_ok());

        assert!(check_pod_adt(&fx, nonzero_enum, alloc).expect("check").is_err());
        assert!(matches!(
            check_zeroable_adt(&fx, nonzero_enum, alloc).expect("check"),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));

        assert!(matches!(
            check_pod_adt(&fx, deep_adt, alloc).expect("check"),
            Err(PodCheckError::DepthLimitExceeded { .. })
        ));

        let mut body = crate::fixture::Bb::new();
        let root = body.bool();
        let mut cx = crate::InferCtx::new_in(alloc);
        let mut machine = Machine::new_in(
            body.view(ItemKey(42), root), Reads::new_in(&fx, alloc), &mut cx, crate::machine::Plant::None, alloc,
        ).unwrap();
        assert_eq!(
            machine.check_marked_pod_zeroable_adt(deep_adt, Range::default()),
            Err(Stop::Error(CheckError::Limit(crate::error::Limit::Steps)))
        );
    }

    #[test]
    fn safe_transmute_requires_all_source_values_to_fit_the_destination() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let word = fx.u32();
        let a = fx.t.pattern(word, word, 32, &[(1, 3)]).unwrap();
        let b = fx.t.pattern(word, word, 32, &[(4, 6)]).unwrap();
        let wrapping = fx.t.pattern(byte, byte, 8, &[(254, 1), (10, 11)]).unwrap();
        let middle = fx.t.pattern(byte, byte, 8, &[(10, 11)]).unwrap();
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, byte));
        let wide = fx.usize();
        let refined_ptr = fx.t.pattern(ptr, wide, 64, &[(1, 3)]).unwrap();
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let view = fx.t.view();
        assert!(matches!(
            check_safe_transmute_call(&fx, view, refined_ptr, wide, alloc).unwrap(),
            Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { .. }))
        ));
        assert!(check_safe_transmute_call(&fx, view, a, a, alloc).unwrap().is_ok());
        assert!(matches!(
            check_safe_transmute_call(&fx, view, a, b, alloc).unwrap(),
            Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch { .. }))
        ));
        assert!(check_safe_transmute_call(&fx, view, middle, wrapping, alloc).unwrap().is_ok());
        assert!(matches!(
            check_safe_transmute_call(&fx, view, wrapping, middle, alloc).unwrap(),
            Err(PodCheckError::Transmute(TransmuteViolation::InvalidBitPattern { .. }))
        ));
    }

    #[test]
    fn check_safe_transmute_call_widening_narrowing_enums_and_padding() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u16_ = fx.u16();
        let u32_ = fx.u32();
        let bool_ = fx.ty(PNode::Bool);
        let bytes4 = fx.array(u8_, 4);
        let bytes8 = fx.array(u8_, 8);
        let padded_tuple = fx.tuple(&[u8_, u32_]);

        // `#[repr(u8)] enum Color { Red, Green, Blue }` -> valid bytes `{0, 1, 2}`.
        let (color_adt, _) = fx.enum_("Color", 0, &[("Red", &[]), ("Green", &[]), ("Blue", &[])]);
        fx.set_attrs(color_adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
        let color_ty = Fx::adt(&mut fx, color_adt, &[]);

        // Pattern type `u32 is 1..=u32::MAX` (NonZeroU32).
        let c1 = fx.ty(PNode::ConstValue { ty: u32_, bits: 1 });
        let cmax = fx.ty(PNode::ConstValue { ty: u32_, bits: u128::from(u32::MAX) });
        let nz_ranges = fx.list(&[c1, cmax]);
        let nz_u32 = fx.ty(PNode::Pat(u32_, nz_ranges));

        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let view = fx.t.view();

        // `bool -> u8` allowed; `u8 -> bool` refused!
        let p_bool_u8 = check_safe_transmute_call(&fx, view, bool_, u8_, alloc)
            .expect("call")
            .expect("bool -> u8 allowed");
        assert_eq!(p_bool_u8.size(), 1);
        assert!(matches!(
            check_safe_transmute_call(&fx, view, u8_, bool_, alloc).expect("call"),
            Err(PodCheckError::Transmute(TransmuteViolation::InvalidBitPattern { offset: 0, .. }))
        ));

        // `Color -> u8` allowed; `u8 -> Color` refused!
        assert!(
            check_safe_transmute_call(&fx, view, color_ty, u8_, alloc)
                .expect("call")
                .is_ok()
        );
        assert!(matches!(
            check_safe_transmute_call(&fx, view, u8_, color_ty, alloc).expect("call"),
            Err(PodCheckError::Transmute(TransmuteViolation::InvalidBitPattern { offset: 0, .. }))
        ));

        // `NonZeroU32 (u32 is 1..=MAX) -> u32` allowed; `u32 -> NonZeroU32` refused!
        assert!(
            check_safe_transmute_call(&fx, view, nz_u32, u32_, alloc)
                .expect("call")
                .is_ok()
        );
        assert_eq!(
            check_safe_transmute_call(&fx, view, u32_, nz_u32, alloc).expect("call"),
            Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch {
                offset: 0,
                len: 4,
            }))
        );

        // `[u8; 4] <-> u32` allowed both ways!
        let p_b4 = check_safe_transmute_call(&fx, view, bytes4, u32_, alloc)
            .expect("call")
            .expect("[u8; 4] -> u32 allowed");
        assert_eq!(p_b4.size(), 4);
        assert!(!p_b4.is_ref_cast_aligned());
        let p_u32_b4 = check_safe_transmute_call(&fx, view, u32_, bytes4, alloc)
            .expect("call")
            .expect("u32 -> [u8; 4] allowed");
        assert!(p_u32_b4.is_ref_cast_aligned());

        // Padding leak `(u8, u32) -> [u8; 8]` refused; `[u8; 8] -> (u8, u32)` allowed!
        assert_eq!(
            check_safe_transmute_call(&fx, view, padded_tuple, bytes8, alloc).expect("call"),
            Err(PodCheckError::Transmute(TransmuteViolation::PaddingLeak { offset: 1, len: 3 }))
        );
        assert!(
            check_safe_transmute_call(&fx, view, bytes8, padded_tuple, alloc)
                .expect("call")
                .is_ok()
        );

        // Size mismatch `u16 -> u32` refused!
        assert_eq!(
            check_safe_transmute_call(&fx, view, u16_, u32_, alloc).expect("call"),
            Err(PodCheckError::Transmute(TransmuteViolation::SizeMismatch {
                src_size: 2,
                dst_size: 4,
            }))
        );
    }
}
