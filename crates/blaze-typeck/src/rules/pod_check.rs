//! Compiler-proven `Pod`, `Zeroable`, `NoPadding`, and Safe Transmute type-checking rules
//! (`blaze-typeck::rules::pod_check`).
//!
//! Lowers concrete portable types (`PTy`) and ADTs (`ItemKey`) from [`World`] through the sealed
//! [`Reads`] recorder into [`blaze_ty::pod_ty::LayoutByteMap`] using a bounded iterative work
//! stack (`MAX_WALK_DEPTH = 32`, `MAX_WALK_STEPS = 4096`, zero direct self-recursion, Rule 18),
//! then delegates to [`blaze_ty::pod_ty`] to emit sealed proof witnesses ([`PodProof`],
//! [`ZeroableProof`], [`NoPaddingProof`], [`SafeTransmuteProof`]). [`AdtZeroableProof`]
//! also covers unknown enum tag widths, bit-packed integers and reorderable fields.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_air::checked_arith::TargetPtrBits;
use blaze_own::{Alloc, cap::Vec};
use blaze_ty::{PtrBytes, TargetLayout};
use blaze_ty::pod_ty::{
    ByteRange, LayoutByteMap, NoPaddingProof, PodProof, PodViolation, SafeTransmuteProof,
    TransmuteViolation, ValidByteRanges, ZeroableProof, check_no_padding_layout, check_pod_layout,
    check_safe_transmute, check_zeroable_layout,
};

use crate::diag::At;
use crate::error::{CheckError, Stop};
use crate::ids::{ExprId, FloatTy, IntTy, ItemKey, LangItem, List, PatId, Range, UintTy};
use crate::machine::Machine;
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::rules::args_inline::{PodAttrKind, TypedFinding};
use crate::rules::{AdtMarker, HeaderPolicy, has_adt_marker};
use crate::ty::TypeCtx;
use crate::world::{AdtKind, DiscrRepr, Field, Reads, TypeAttrs, World};

/// Maximum ADT/compound nesting depth during layout traversal (Rule 18).
pub const MAX_WALK_DEPTH: usize = 32;

/// Maximum total visit steps during one layout traversal (Rule 18: bounds DAG fan-out).
pub const MAX_WALK_STEPS: usize = 4096;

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
    Allocation(crate::AllocationCause),
    InvalidRangeList(List),
}

impl From<PodViolation> for PodCheckError {
    fn from(violation: PodViolation) -> Self {
        if let PodViolation::Allocation(cause) = violation {
            Self::Allocation(cause)
        } else {
            Self::Pod(violation)
        }
    }
}

blaze_own::enum_from!(PodCheckError {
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
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<PodProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_pod_adt_in(&mut reads, adt, target, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) })),
    }
}

/// Shared sans-IO core for [`check_pod_adt`] driven over a sealed [`Reads`] recorder.
pub fn check_pod_adt_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<PodProof, PodCheckError>, Stop> {
    let layout = match build_adt_layout_in(reads, adt, target, alloc)? {
        Ok(map) => map,
        Err(err) => return Ok(Err(err)),
    };
    Ok(check_pod_layout(&layout).map_err(PodCheckError::from))
}

/// Zero validity can be known even when the physical layout is unavailable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AdtZeroableProof(Option<ZeroableProof>);

impl AdtZeroableProof {
    /// Exact size and alignment are available only after a full layout check.
    pub fn layout(self) -> Option<ZeroableProof> {
        self.0
    }
}

/// Verifies that concrete ADT `adt` is `Zeroable`.
pub fn check_zeroable_adt<'a, W: World>(
    world: &W,
    adt: ItemKey,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<AdtZeroableProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_zeroable_adt_in(&mut reads, adt, target, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) })),
    }
}

/// Shared sans-IO core for [`check_zeroable_adt`] driven over a sealed [`Reads`] recorder.
pub fn check_zeroable_adt_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<AdtZeroableProof, PodCheckError>, Stop> {
    let mut mode = LayoutMode::Zeroable { exact: true };
    let layout = match build_layout_iter(reads, Seed::Adt(adt), target, alloc, &mut mode, &mut |_, _| Ok(false))? {
        Ok(map) => map,
        Err(err) => return Ok(Err(err)),
    };
    Ok(check_zeroable_layout(&layout)
        .map(|proof| AdtZeroableProof(mode.is_exact().then_some(proof)))
        .map_err(PodCheckError::from))
}

/// Verifies that concrete ADT `adt` has zero uninitialized padding holes (`NoUninit`) and emits a
/// sealed [`NoPaddingProof`] witness.
pub fn check_no_padding_adt<'a, W: World>(
    world: &W,
    adt: ItemKey,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<NoPaddingProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_no_padding_adt_in(&mut reads, adt, target, alloc) {
        Ok(verdict) => Ok(verdict),
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Need(_)) => Ok(Err(PodCheckError::MissingWorldData { adt: Some(adt) })),
    }
}

/// Shared sans-IO core for [`check_no_padding_adt`] driven over a sealed [`Reads`] recorder.
pub fn check_no_padding_adt_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<NoPaddingProof, PodCheckError>, Stop> {
    let layout = match build_adt_layout_in(reads, adt, target, alloc)? {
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
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<SafeTransmuteProof, PodCheckError>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    match check_safe_transmute_call_in(&mut reads, types, src, dst, target, alloc) {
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
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<SafeTransmuteProof, PodCheckError>, Stop> {
    let src_map = match build_pty_layout_in(reads, types, src, target, alloc)? {
        Ok(m) => m,
        Err(err) => return Ok(Err(err)),
    };
    if src == dst {
        // Reuse the exact constraints while retaining the layout and validity checks.
        return Ok(check_safe_transmute(&src_map, &src_map).map_err(PodCheckError::Transmute));
    }
    let dst_map = match build_pty_layout_in(reads, types, dst, target, alloc)? {
        Ok(m) => m,
        Err(err) => return Ok(Err(err)),
    };
    Ok(check_safe_transmute(&src_map, &dst_map).map_err(PodCheckError::Transmute))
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

impl<'w> SubstNode<'w> {
    fn argument(self, index: u32) -> Option<(PTys<'w>, PTy, Option<usize>)> {
        let Ok(index) = usize::try_from(index) else { return None };
        Some((self.caller_types, *self.args.get(index)?, self.parent))
    }
}

/// Each forwarded const belongs to its caller's table and enclosing substitution.
/// The array or range pass already charged the initial node.
fn const_bits<'w>(
    mut types: PTys<'w>,
    mut ty: PTy,
    mut subst: Option<usize>,
    substs: &[SubstNode<'w>],
    steps: &mut usize,
) -> Result<Option<u128>, PodCheckError> {
    loop {
        let Ok(node) = types.node(ty) else { return Ok(None) };
        if let PNode::ConstValue { bits, .. } = node {
            return Ok(Some(bits));
        }
        let PNode::ConstParam(index) = node else { return Ok(None) };
        let Some(frame) = subst.and_then(|i| substs.get(i)) else { return Ok(None) };
        let Some(arg) = frame.argument(index) else { return Ok(None) };
        *steps += 1;
        if *steps > MAX_WALK_STEPS {
            return Err(PodCheckError::StepLimitExceeded);
        }
        (types, ty, subst) = arg;
    }
}

/// One frame on the explicit iterative layout-construction work stack.
enum BuildFrame<'w> {
    Struct {
        adt: ItemKey,
        types: PTys<'w>,
        fields: &'w [Field],
        next_field: usize,
        packed_max_align: Option<u32>,
        min_align: u32,
        invalid_repr: bool,
        has_drop: bool,
        has_interior_mut: bool,
        restricted_zero_valid: Option<bool>,
        subst: usize,
    },
    // Only an empty array can consume this alignment without a payload layout.
    EnumAlignment {
        types: PTys<'w>,
        fields: &'w [Field],
        next_field: usize,
        subst: usize,
        align: u32,
    },
    Tuple {
        types: PTys<'w>,
        elems: &'w [PTy],
        next_elem: usize,
        subst: Option<usize>,
    },
    Array {
        count: u32,
    },
    Pat {
        types: PTys<'w>,
        ranges: List,
        base_node: PNode,
        subst: Option<usize>,
    },
}

// Intervening aggregates still contribute alignment to the enclosing empty array.
fn alignment_only(stack: &[BuildFrame<'_>]) -> bool {
    stack.iter().any(|frame| matches!(
        frame,
        BuildFrame::Array { count: 0 } | BuildFrame::EnumAlignment { .. }
    ))
}

enum Seed<'w> {
    Adt(ItemKey),
    Pty(PTys<'w>, PTy),
}

/// Any unknown size or offset invalidates exact layout for the entire walk.
enum LayoutMode {
    Full,
    Zeroable { exact: bool },
}

impl LayoutMode {
    fn is_exact(&self) -> bool {
        matches!(self, Self::Full | Self::Zeroable { exact: true })
    }

    fn integer_map<'a>(
        &mut self,
        layout: Option<(u32, u32, blaze_ty::Ty)>,
        alloc: Alloc<'a>,
    ) -> Result<Option<LayoutByteMap<'a>>, PodCheckError> {
        let map = if let Some((size, align, ty)) = layout {
            LayoutByteMap::all_bits_valid(size, align, ty, alloc)
        } else {
            // Packed fields can share storage even when their width is a multiple of eight.
            let Self::Zeroable { exact } = self else {
                return Ok(Some(LayoutByteMap::unsized_or_opaque(alloc)));
            };
            *exact = false;
            // A single constrained byte carries only the fact that zero is valid.
            LayoutByteMap::restricted_scalar(1, 1, true, blaze_ty::Ty::ERROR, alloc)
        };
        map.map(Some).map_err(PodCheckError::from)
    }
}

fn build_adt_layout_in<'a, 'w, W: World>(
    reads: &mut Reads<'w, 'a, W>,
    adt: ItemKey,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    build_layout_iter(reads, Seed::Adt(adt), target, alloc, &mut LayoutMode::Full, &mut |_, _| Ok(false))
}

/// Compute a portable type's byte map for an explicit target without a checker session.
#[cfg(test)]
fn layout_for_target<'a, 'w, W: World>(
    world: &'w W,
    types: PTys<'w>,
    ty: PTy,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    build_pty_layout_in(&mut Reads::new_in(world, alloc), types, ty, target, alloc)
}

fn build_pty_layout_in<'a, 'w, 'world: 'w, W: World>(
    reads: &mut Reads<'world, 'a, W>,
    types: PTys<'w>,
    ty: PTy,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    build_layout_iter(reads, Seed::Pty(types, ty), target, alloc, &mut LayoutMode::Full, &mut |_, _| Ok(false))
}

fn build_layout_iter<'a, 'w, 'world: 'w, W: World>(
    reads: &mut Reads<'world, 'a, W>,
    seed: Seed<'w>,
    target: TargetLayout,
    alloc: Alloc<'a>,
    mode: &mut LayoutMode,
    sized_param: &mut dyn FnMut(u32, &mut Reads<'world, 'a, W>) -> Result<bool, Stop>,
) -> Result<Result<LayoutByteMap<'a>, PodCheckError>, Stop> {
    let mut stack = crate::scratch_vec::<BuildFrame<'w>>(alloc);
    let mut substs = crate::scratch_vec::<SubstNode<'w>>(alloc);
    // Postorder traversal leaves each aggregate's completed children at the
    // end of one shared stack. Ancestors retain their earlier siblings.
    let mut built = crate::scratch_vec::<LayoutByteMap<'a>>(alloc);
    let mut steps: usize = 0;

    let mut completed: Option<LayoutByteMap<'a>> = match seed {
        Seed::Adt(adt) => {
            match open_adt_node(
                reads,
                mode,
                adt,
                PTys::EMPTY,
                &[],
                None,
                &mut stack,
                &mut substs,
                &mut steps,
                target,
                alloc,
            )? {
                Ok(maybe_leaf) => maybe_leaf,
                Err(err) => return Ok(Err(err)),
            }
        }
        Seed::Pty(types, ty) => {
            match dispatch_pty(
                reads,
                mode,
                sized_param,
                types,
                ty,
                None,
                &mut stack,
                &mut substs,
                &mut steps,
                target,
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
                Some(BuildFrame::EnumAlignment { align, .. }) => {
                    if let Some(field) = child_map.flags().first_unsized_or_opaque {
                        return Ok(Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field })));
                    }
                    *align = (*align).max(child_map.align());
                }
                Some(BuildFrame::Struct { .. } | BuildFrame::Tuple { .. }) => {
                    if let Err(r) = (with alloc = alloc { built.try_push(child_map) }) {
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
                                Err(v) => return Ok(Err(v.into())),
                            };
                            completed = Some(arr);
                            continue;
                        }
                        BuildFrame::Pat { types, ranges, base_node, subst } => {
                            let restricted = match apply_pat_ranges(
                                types,
                                ranges,
                                base_node,
                                subst,
                                substs.as_slice(),
                                child_map,
                                &mut steps,
                                target,
                                alloc,
                            ) {
                                Ok(m) => m,
                                Err(e) => return Ok(Err(e)),
                            };
                            completed = Some(restricted);
                            continue;
                        }
                        BuildFrame::Struct { .. } | BuildFrame::EnumAlignment { .. } | BuildFrame::Tuple { .. } => {}
                    }
                }
            }
        }

        // Advance the top frame to its next child, or finalize it when all children are built.
        let next_child: Option<(PTys<'w>, PTy, Option<usize>)> = match stack.last_mut() {
            Some(BuildFrame::Struct { types, fields, next_field, subst, .. }
                | BuildFrame::EnumAlignment { types, fields, next_field, subst, .. }) => {
                if let Some(&f) = fields.get(*next_field) {
                    *next_field += 1;
                    Some((*types, f.ty, Some(*subst)))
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
                mode,
                sized_param,
                child_types,
                child_ty,
                child_subst,
                &mut stack,
                &mut substs,
                &mut steps,
                target,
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
        let child_count = match &done {
            BuildFrame::EnumAlignment { align, .. } => {
                let _ = substs.pop();
                completed = Some(LayoutByteMap::zst(*align, alloc));
                continue;
            }
            BuildFrame::Struct { fields, .. } => fields.len(),
            BuildFrame::Tuple { elems, .. } if elems.len() == 1 => {
                let Some(only) = built.pop() else {
                    return Ok(Err(PodCheckError::MissingWorldData { adt: None }));
                };
                completed = Some(only);
                continue;
            }
            BuildFrame::Tuple { elems, .. } => elems.len(),
            BuildFrame::Array { .. } | BuildFrame::Pat { .. } => {
                return Ok(Err(PodCheckError::MissingWorldData { adt: None }));
            }
        };
        let Some(start) = built.len().checked_sub(child_count) else {
            return Ok(Err(PodCheckError::MissingWorldData { adt: None }));
        };
        let mut refs = crate::scratch_vec(alloc);
        let collected = with alloc = alloc { refs.try_extend_from_iter(built.iter().skip(start)) };
        if let Err(cause) = collected {
            return Ok(Err(PodCheckError::Allocation(cause.into())));
        }
        let assembled = match done {
            BuildFrame::Struct {
                packed_max_align,
                min_align,
                invalid_repr,
                has_drop,
                has_interior_mut,
                restricted_zero_valid,
                ..
            } => {
                let _ = substs.pop();
                let mut map = match LayoutByteMap::from_fields_with_repr(
                    refs.as_slice(),
                    packed_max_align,
                    min_align,
                    has_drop,
                    alloc,
                ) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(v.into())),
                };
                if invalid_repr {
                    map.mark_invalid_repr();
                    // Field reordering can change the aggregate size without affecting zero validity.
                    if child_count >= 2 && let LayoutMode::Zeroable { exact } = mode {
                        *exact = false;
                    }
                }
                if has_interior_mut {
                    map.mark_interior_mut(0);
                }
                if let Some(zero_valid) = restricted_zero_valid {
                    if let Err(v) = map.mark_restricted_scalar(0, zero_valid, blaze_ty::Ty::ERROR) {
                        return Ok(Err(v.into()));
                    }
                }
                map
            }
            BuildFrame::Tuple { .. } => {
                // Rust may permute slots. Equal bytes alone miss constraints spanning
                // multiple bytes (NonZeroU32 vs u32). An over-aligned ZST between slots
                // can also introduce padding. Zero validity is order-independent.
                let mut slots = refs.iter().filter(|field| field.size() != 0).peekable();
                let uniform = slots.next().is_none_or(|first| {
                    slots.peek().is_none() || (refs.iter().all(|field| field.align() <= first.align())
                        && slots.all(|field| {
                            field.size() == first.size() && field.align() == first.align()
                                && field.bytes() == first.bytes()
                                && field.constraints() == first.constraints()
                        }))
                });
                if !uniform && matches!(mode, LayoutMode::Full) {
                    LayoutByteMap::unsized_or_opaque(alloc)
                } else {
                    if !uniform && let LayoutMode::Zeroable { exact } = mode {
                        *exact = false;
                    }
                    match LayoutByteMap::from_fields(refs.as_slice(), false, false, alloc) {
                        Ok(m) => m,
                        Err(v) => return Ok(Err(v.into())),
                    }
                }
            }
            BuildFrame::Array { .. } | BuildFrame::Pat { .. } | BuildFrame::EnumAlignment { .. } => {
                return Ok(Err(PodCheckError::MissingWorldData { adt: None }));
            }
        };
        drop(refs);
        built.truncate(start);
        completed = Some(assembled);
    }

    match completed {
        Some(map) => Ok(Ok(map)),
        None => Ok(Err(PodCheckError::MissingWorldData { adt: None })),
    }
}

fn dispatch_pty<'a, 'w, 'world: 'w, W: World>(
    reads: &mut Reads<'world, 'a, W>,
    mode: &mut LayoutMode,
    sized_param: &mut dyn FnMut(u32, &mut Reads<'world, 'a, W>) -> Result<bool, Stop>,
    mut types: PTys<'w>,
    mut ty: PTy,
    mut subst: Option<usize>,
    stack: &mut Vec<BuildFrame<'w>>,
    substs: &mut Vec<SubstNode<'w>>,
    steps: &mut usize,
    target: TargetLayout,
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
                let Some(arg) = substs.get(s_idx).and_then(|s| s.argument(ix)) else {
                    return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                };
                (types, ty, subst) = arg;
            }
            PNode::Uint(u) => return Ok(mode.integer_map(uint_layout(target, u), alloc)),
            PNode::Int(i) => return Ok(mode.integer_map(int_layout(target, i), alloc)),
            PNode::Float(f) => {
                let (sz, al) = float_size_align(f);
                let map = match LayoutByteMap::all_bits_valid(sz, al, map_float_ty(f), alloc) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(v.into())),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Bool => {
                return Ok(LayoutByteMap::bool_layout(alloc).map(Some).map_err(PodCheckError::from));
            }
            PNode::Char => {
                return Ok(LayoutByteMap::char_layout(alloc).map(Some).map_err(PodCheckError::from));
            }
            PNode::FnPtr(_, _) => {
                let map = match LayoutByteMap::reference_layout(
                    target.ptr_bytes.bytes(),
                    blaze_ty::Ty::ERROR,
                    alloc,
                ) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(v.into())),
                };
                return Ok(Ok(Some(map)));
            }
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                let base = substs.len();
                let width = pointer_width(reads, sized_param, types, inner, subst, substs, steps, alloc)?;
                substs.truncate(base);
                let width = match width {
                    Ok(width) => width,
                    Err(err) => return Ok(Err(err)),
                };
                let bytes = target.ptr_bytes.bytes();
                let word = if matches!(node, PNode::Ptr(_, _)) {
                    LayoutByteMap::raw_ptr_layout(bytes, blaze_ty::Ty::ERROR, alloc)
                } else {
                    LayoutByteMap::reference_layout(bytes, blaze_ty::Ty::ERROR, alloc)
                };
                // A dyn vtable must be non-null even if the data address is nullable.
                let map = word.and_then(|address| {
                    let metadata = match width {
                        PointerWidth::Thin => return Ok(address),
                        PointerWidth::SliceWide => LayoutByteMap::all_bits_valid(
                            bytes, bytes, blaze_ty::Ty::uint(blaze_ty::UintTy::Usize), alloc,
                        )?,
                        PointerWidth::DynWide => LayoutByteMap::reference_layout(
                            bytes, blaze_ty::Ty::ERROR, alloc,
                        )?,
                    };
                    LayoutByteMap::from_fields(&[&address, &metadata], false, false, alloc)
                });
                return Ok(map.map(Some).map_err(PodCheckError::from));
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
                let frame = BuildFrame::Tuple { types, elems, next_elem: 0, subst };
                if let Err(r) = (with alloc = alloc { stack.try_push(frame) }) {
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                return Ok(Ok(None));
            }
            PNode::Array(elem_ty, len_ty) => {
                let bits = match const_bits(types, len_ty, subst, substs.as_slice(), steps) {
                    Ok(Some(bits)) => bits,
                    Ok(None) => return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc)))),
                    Err(err) => return Ok(Err(err)),
                };
                // The length must be known, but only a materialized layout needs its magnitude.
                let count = if alignment_only(stack.as_slice()) {
                    0
                } else if let Ok(count) = u32::try_from(bits) {
                    count
                } else {
                    return Ok(Err(PodCheckError::Pod(PodViolation::LayoutOverflow)));
                };
                if stack.len() >= MAX_WALK_DEPTH {
                    return Ok(Err(PodCheckError::DepthLimitExceeded { adt: None }));
                }
                if let Err(r) = (with alloc = alloc { stack.try_push(BuildFrame::Array { count }) }) {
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
                let frame = BuildFrame::Pat { types, ranges, base_node, subst };
                if let Err(r) = (with alloc = alloc { stack.try_push(frame) }) {
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                ty = base_ty;
            }
            PNode::Adt(adt_key, args_list) => {
                let args = types.list(args_list)?;
                return open_adt_node(
                    reads,
                    mode,
                    adt_key,
                    types,
                    args,
                    subst,
                    stack,
                    substs,
                    steps,
                    target,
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

enum PointerWidth {
    Thin,
    SliceWide,
    DynWide,
}

/// Portable counterpart of `Machine::struct_tail`. Follow only the last field,
/// substituting each struct's arguments without laying out the pointee itself.
fn pointer_width<'a, 'w, 'world: 'w, W: World>(
    reads: &mut Reads<'world, 'a, W>,
    sized_param: &mut dyn FnMut(u32, &mut Reads<'world, 'a, W>) -> Result<bool, Stop>,
    mut types: PTys<'w>,
    mut ty: PTy,
    mut subst: Option<usize>,
    substs: &mut Vec<SubstNode<'w>>,
    steps: &mut usize,
    alloc: Alloc<'a>,
) -> Result<Result<PointerWidth, PodCheckError>, Stop> {
    let unknown = PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
    for _ in 0..MAX_WALK_DEPTH {
        *steps += 1;
        if *steps > MAX_WALK_STEPS {
            return Ok(Err(PodCheckError::StepLimitExceeded));
        }
        match types.node(ty)? {
            PNode::Str | PNode::Slice(_) => return Ok(Ok(PointerWidth::SliceWide)),
            PNode::Dynamic(_) => return Ok(Ok(PointerWidth::DynWide)),
            PNode::Tuple(list) | PNode::Record(_, list) => {
                let Some(&tail) = types.list(list)?.last() else { return Ok(Ok(PointerWidth::Thin)) };
                ty = tail;
            }
            PNode::Adt(key, list) => {
                let Some(def) = reads.adt(key)? else {
                    return Ok(Err(PodCheckError::MissingWorldData { adt: Some(key) }));
                };
                if def.kind != AdtKind::Struct {
                    return Ok(Ok(PointerWidth::Thin));
                }
                let Some(variant) = def.variants.first() else { return Ok(Ok(PointerWidth::Thin)) };
                let Some(last) = def.checked_fields(variant)?.last() else { return Ok(Ok(PointerWidth::Thin)) };
                let args = types.list(list)?;
                let idx = substs.len();
                let frame = SubstNode { caller_types: types, args, parent: subst };
                if let Err(r) = (with alloc = alloc { substs.try_push(frame) }) {
                    return Ok(Err(PodCheckError::Allocation(r.why.into())));
                }
                subst = Some(idx);
                types = def.types;
                ty = last.ty;
            }
            PNode::Param(ix) => {
                // Only the outermost parameters belong to the checking body.
                // A missing ADT argument cannot borrow its caller's bounds.
                let Some(i) = subst else {
                    return Ok(if sized_param(ix, reads)? { Ok(PointerWidth::Thin) } else { Err(unknown) });
                };
                let Some(arg) = substs.get(i).and_then(|s| s.argument(ix)) else {
                    return Ok(Err(unknown));
                };
                (types, ty, subst) = arg;
            }
            PNode::Pat(base, _) => ty = base,
            PNode::Alias { .. } | PNode::Opaque(_, _) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::ExTrait(_, _)
            | PNode::ExProj { .. } | PNode::ExAuto(_) => return Ok(Err(unknown)),
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Never | PNode::Union(_) | PNode::Ref(_, _) | PNode::OutRef(_)
            | PNode::Ptr(_, _) | PNode::Array(_, _) | PNode::FnDef(_, _) | PNode::FnPtr(_, _)
            | PNode::Closure { .. } | PNode::Future(_, _, _) | PNode::Coroutine { .. }
            | PNode::Foreign(_) => return Ok(Ok(PointerWidth::Thin)),
        }
    }
    Ok(Err(PodCheckError::DepthLimitExceeded { adt: None }))
}

fn open_adt_node<'a, 'w, 'world: 'w, W: World>(
    reads: &mut Reads<'world, 'a, W>,
    mode: &mut LayoutMode,
    adt: ItemKey,
    caller_types: PTys<'w>,
    args: &'w [PTy],
    parent_subst: Option<usize>,
    stack: &mut Vec<BuildFrame<'w>>,
    substs: &mut Vec<SubstNode<'w>>,
    steps: &mut usize,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<Result<Option<LayoutByteMap<'a>>, PodCheckError>, Stop> {
    // Check `PhantomData<T>` lang item: always ZST align 1 with no runtime fields.
    if reads.lang_item(LangItem::PhantomData)? == Some(adt) {
        return Ok(Ok(Some(LayoutByteMap::zst(1, alloc))));
    }

    let attrs = reads.attrs(adt)?;
    // Vector alignment depends on the target and lane count. Even an empty
    // array needs that alignment, which the backing array cannot establish.
    if attrs.0 & TypeAttrs::SIMD != 0 {
        return Ok(Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 })));
    }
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
    // TypeAttrs retains only whether a range was present and whether start > 0.
    // Neither endpoint survives to prove the exact predicate 1..=MAX.
    let excludes_zero = attrs.has_nonzero_valid_range();
    let restricted_zero_valid = (attrs.has_restricted_valid_range() || excludes_zero).then_some(!excludes_zero);
    let non_exhaustive = (attrs.0 & TypeAttrs::NON_EXHAUSTIVE) != 0;

    let frame = match def.kind {
        AdtKind::Struct => {
            // A portable argument is scoped to its table and enclosing substitution.
            // Expanding recursion with fresh arguments is bounded by the depth limit.
            let is_cycle = stack.iter().any(|frame| {
                let BuildFrame::Struct { adt: key, subst, .. } = frame else { return false };
                if *key != adt {
                    return false;
                }
                substs.get(*subst).is_some_and(|s| {
                    if args.is_empty() {
                        return s.args.is_empty();
                    }
                    s.parent == parent_subst
                        && s.caller_types.memo_identity() == caller_types.memo_identity()
                        && s.args == args
                })
            });
            if stack.len() >= MAX_WALK_DEPTH || is_cycle {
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
            BuildFrame::Struct {
                adt,
                types: def.types,
                fields,
                next_field: 0,
                packed_max_align,
                min_align,
                invalid_repr,
                has_drop,
                has_interior_mut,
                restricted_zero_valid,
                subst: substs.len(),
            }
        }
        AdtKind::Enum => 'enum_layout: {
            let alignment_only = alignment_only(stack.as_slice());
            let discr = attrs.discr();
            let unknown_tag = matches!(discr, DiscrRepr::Unread)
                || (matches!(discr, DiscrRepr::Int(IntTy::Isize)) && matches!(mode, LayoutMode::Full));
            if non_exhaustive && (!alignment_only || unknown_tag) {
                return Ok(Err(PodCheckError::Pod(PodViolation::NonExhaustiveEnum)));
            }
            if !alignment_only {
                *steps = steps.saturating_add(def.variants.len());
                if *steps > MAX_WALK_STEPS {
                    return Ok(Err(PodCheckError::StepLimitExceeded));
                }
                if def.variants.iter().any(|v| v.fields.len != 0) {
                    return Ok(Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 })));
                }
            }
            if def.variants.is_empty() {
                if !alignment_only {
                    return Ok(Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern {
                        field: 0, ty: blaze_ty::Ty::NEVER,
                    })));
                }
                // The backend gives empty enums alignment one even with repr(align).
                // A zero-length array needs no valid element, but its offsets are unknown.
                if min_align > 1 {
                    let LayoutMode::Zeroable { exact } = mode else {
                        return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
                    };
                    *exact = false;
                }
                return Ok(Ok(Some(LayoutByteMap::zst(1, alloc))));
            }
            let layout = match discr {
                // Zero has the same encoding at every width. Keep a single
                // constrained byte so arrays and wrappers propagate validity,
                // but never publish its dimensions as a physical layout.
                DiscrRepr::Int(IntTy::Isize) if matches!(mode, LayoutMode::Zeroable { .. }) => {
                    *mode = LayoutMode::Zeroable { exact: false };
                    if alignment_only {
                        // An empty array stores no discriminant and its alignment remains unknown.
                        return Ok(Ok(Some(LayoutByteMap::zst(min_align, alloc))));
                    }
                    // Logical isize supplies neither a physical tag width nor a known zero variant.
                    let mut map = match LayoutByteMap::restricted_scalar(1, 1, false, blaze_ty::Ty::ERROR, alloc) {
                        Ok(map) => map,
                        Err(v) => return Ok(Err(v.into())),
                    };
                    if has_drop {
                        map.mark_drop_glue(0);
                    }
                    return Ok(Ok(Some(map)));
                }
                // The world also encodes an absent integer repr as logical isize.
                // Even explicit repr(isize) is indistinguishable here.
                DiscrRepr::Unread | DiscrRepr::Int(IntTy::Isize) => {
                    let mut map = LayoutByteMap::unsized_or_opaque(alloc);
                    if has_drop {
                        map.mark_drop_glue(0);
                    }
                    return Ok(Ok(Some(map)));
                }
                DiscrRepr::Uint(u) => uint_layout(target, u),
                DiscrRepr::Int(i) => int_layout(target, i),
            };
            let Some((size, align, _)) = layout else {
                return Ok(Ok(Some(LayoutByteMap::unsized_or_opaque(alloc))));
            };
            if alignment_only {
                // Charge each validation on every visit, including repeated instantiations.
                // The flat field walk charges each field separately in dispatch_pty.
                let mut has_payload = false;
                for variant in def.variants {
                    *steps += 1;
                    if *steps > MAX_WALK_STEPS {
                        return Ok(Err(PodCheckError::StepLimitExceeded));
                    }
                    has_payload |= !def.checked_fields(variant)?.is_empty();
                }
                if !has_payload {
                    return Ok(Ok(Some(LayoutByteMap::zst(min_align.max(align), alloc))));
                }
                if non_exhaustive {
                    return Ok(Err(PodCheckError::Pod(PodViolation::NonExhaustiveEnum)));
                }
                if stack.len() >= MAX_WALK_DEPTH {
                    return Ok(Err(PodCheckError::DepthLimitExceeded { adt: Some(adt) }));
                }
                break 'enum_layout BuildFrame::EnumAlignment {
                    types: def.types,
                    fields: def.fields,
                    next_field: 0,
                    subst: substs.len(),
                    align: min_align.max(align),
                };
            }
            // AdtInfo carries no verified discriminant values. Even 256 byte-sized
            // variants may repeat a tag and omit zero.
            let mut map = match LayoutByteMap::restricted_scalar(size, align, false, blaze_ty::Ty::ERROR, alloc) {
                Ok(m) => m,
                Err(v) => return Ok(Err(v.into())),
            };
            if min_align > align {
                // Keep the constraint on the tag alone and pad to the enum's alignment.
                map = match LayoutByteMap::from_fields_with_repr(&[&map], None, min_align, false, alloc) {
                    Ok(m) => m,
                    Err(v) => return Ok(Err(v.into())),
                };
            }
            if has_drop {
                map.mark_drop_glue(0);
            }
            if has_interior_mut {
                map.mark_interior_mut(0);
            }
            return Ok(Ok(Some(map)));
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
            return Ok(Ok(Some(map)));
        }
    };
    let node = SubstNode { caller_types, args, parent: parent_subst };
    if let Err(r) = (with alloc = alloc { substs.try_push(node) }) {
        return Ok(Err(PodCheckError::Allocation(r.why.into())));
    }
    if let Err(r) = (with alloc = alloc { stack.try_push(frame) }) {
        let _ = substs.pop();
        return Ok(Err(PodCheckError::Allocation(r.why.into())));
    }
    Ok(Ok(None))
}

/// Applies canonical `PNode::Pat(base, ranges)` restrictions onto `base_map`.
fn apply_pat_ranges<'a, 'w>(
    types: PTys<'w>,
    ranges_list: List,
    base_node: PNode,
    subst: Option<usize>,
    substs: &[SubstNode<'w>],
    base_map: LayoutByteMap<'a>,
    steps: &mut usize,
    target: TargetLayout,
    alloc: Alloc<'a>,
) -> Result<LayoutByteMap<'a>, PodCheckError> {
    let invalid = || PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
    // Replacing the layout with a restricted scalar loses structural flags
    // and marks every byte initialized. Neither is valid for e.g. a refined
    // pointer or a const set of padded structs.
    if base_map.flags() != blaze_ty::pod_ty::LayoutFlags::default() || base_map.first_padding_hole().is_some() {
        return Err(invalid());
    }
    let items = types.list_slice(ranges_list).ok_or(PodCheckError::InvalidRangeList(ranges_list))?;
    // Reserve the whole pass before allocating or decoding any endpoints.
    let charge_pass = |steps: &mut usize| {
        *steps = steps.saturating_add(items.len());
        if *steps > MAX_WALK_STEPS {
            return Err(PodCheckError::StepLimitExceeded);
        }
        Ok(())
    };
    charge_pass(steps)?;
    if items.is_empty() {
        return Err(invalid());
    }
    // Const-set patterns begin with a `PNode::Never` sentinel: treat conservatively as restricted.
    if items.first().is_some_and(|&first| matches!(types.node(first), Ok(PNode::Never))) {
        let sz = base_map.size_u32();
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
        .map_err(PodCheckError::from);
    }

    if items.len() % 2 != 0 {
        return Err(invalid());
    }
    // Range pattern pairs `(lo, hi)` over unsigned/signed scalar types.
    let endpoint = |item, steps: &mut usize| {
        const_bits(types, item, subst, substs, steps)?.ok_or_else(invalid)
    };
    if matches!(base_node, PNode::Uint(UintTy::U8)) {
        let mut parsed = crate::scratch_vec::<ByteRange>(alloc);
        let mut idx = 0usize;
        while let (Some(&lo_item), Some(&hi_item)) = (items.get(idx), items.get(idx + 1)) {
            let lo = endpoint(lo_item, steps)?;
            let hi = endpoint(hi_item, steps)?;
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
            return LayoutByteMap::restricted_byte(vr, blaze_ty::Ty::uint(blaze_ty::UintTy::U8), alloc)
                .map_err(PodCheckError::from);
        }
        // A fragmented byte domain needs another pass for the scalar summary.
        charge_pass(steps)?;
    }

    // Portable ranges use truncated two's-complement bit patterns in unsigned
    // order. A range crossing from negative to nonnegative wraps through zero.
    let ptr_bits = match target.ptr_bytes {
        PtrBytes::B4 => 32,
        PtrBytes::B8 => 64,
    };
    let integer = if let PNode::Uint(u) = base_node {
        Some((u.bit_width(ptr_bits), false, uint_layout(target, u)))
    } else if let PNode::Int(i) = base_node {
        Some((i.bit_width(ptr_bits), true, int_layout(target, i)))
    } else {
        None
    };
    if let Some((bits, signed, layout)) = integer {
        let (sz, al) = (base_map.size_u32(), base_map.align());
        let ty = layout.map_or(blaze_ty::Ty::ERROR, |(_, _, ty)| ty);
        if !(1..=128).contains(&bits) {
            return Err(invalid());
        }
        let (full_min, full_max) = if signed {
            let sign = 1u128 << (bits - 1);
            (sign, sign - 1)
        } else {
            (0, u128::MAX >> (128 - bits))
        };
        // The canonical full range is 0..=mask for both signednesses.
        let mask = full_min | full_max;
        let mut covers_zero = false;
        let mut covers_all = false;
        let mut exact_nonzero = false;
        for pair in items.chunks_exact(2) {
            let &[lo_item, hi_item] = pair else { return Err(invalid()) };
            let lo = endpoint(lo_item, steps)?;
            let hi = endpoint(hi_item, steps)?;
            if lo > mask || hi > mask {
                return Err(invalid());
            }
            if items.len() == 2 && hi == mask {
                covers_all = lo == 0;
                exact_nonzero = lo == 1 && !signed && layout.is_some();
            }
            if lo == 0 || hi < lo {
                covers_zero = true;
            }
        }
        if covers_all {
            return Ok(base_map);
        }
        if exact_nonzero {
            return LayoutByteMap::non_zero_int(sz, al, ty, alloc)
                .map_err(PodCheckError::from);
        }
        return LayoutByteMap::restricted_scalar(sz, al, covers_zero, ty, alloc)
            .map_err(PodCheckError::from);
    }

    // Any other pattern refinement conservatively restricts the scalar.
    let sz = base_map.size_u32();
    if sz == 0 {
        return Ok(base_map);
    }
    LayoutByteMap::restricted_scalar(sz, base_map.align(), false, blaze_ty::Ty::ERROR, alloc)
        .map_err(PodCheckError::from)
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Walk each root breadth first, checking each concrete instantiation once
    /// across the body. Pattern spans take precedence over expression uses.
    pub(crate) fn pod_zeroable_adts(
        &mut self, base: &PortableTys<'_>, expr_ty: &[PTy], pat_ty: &[PTy],
    ) -> Result<(), Stop> {
        let alloc = self.alloc;
        // Intern fields over the body so a back edge to Rec<T> recovers the
        // original PTy, while Rec<U> remains a distinct obligation.
        let mut instantiated = PortableTys::over(base, alloc)?;
        let mut checked = crate::zir::Guarded::new(blaze_hash::cap::Set::<PTy>::new(), alloc);
        let mut queue = crate::scratch_vec::<PTy>(alloc);
        let patterns = pat_ty.iter().enumerate().map(|(i, &ty)| {
            Ok::<_, CheckError>((At::Pat(PatId(crate::table_index(i)?)), ty))
        });
        let exprs = expr_ty.iter().enumerate().map(|(i, &ty)| {
            Ok((At::Expr(ExprId(crate::table_index(i)?)), ty))
        });
        for entry in patterns.chain(exprs) {
            let (site, root) = entry?;
            let mut import_steps = MAX_WALK_STEPS;
            queue.clear();
            with alloc = alloc { queue.try_push(root) }
                .map_err(|r| crate::error::table_alloc(r.why))?;
            // Retain processed entries so the queue length charges every edge,
            // including repeated children, against this root's step budget.
            let mut start = 0;
            for depth in 0..=MAX_WALK_DEPTH {
                let end = queue.len();
                for cursor in start..end {
                    let ty = *queue.get(cursor).ok_or(CheckError::Limit(crate::error::Limit::Steps))?;
                    let fresh = with alloc = alloc { checked.value_mut().try_insert(ty) }
                        .map_err(|r| crate::error::table_alloc(r.why))?;
                    if !fresh {
                        continue;
                    }
                    let types = instantiated.view();
                    let node = types.node(ty)?;
                    let def = if let PNode::Adt(adt, _) = node {
                        self.check_marked_pod_zeroable_adt(types, ty, adt, self.range_of(site))?;
                        self.reads.adt(adt)?
                    } else {
                        None
                    };
                    // All variants index the same flat field column. Charge it
                    // before appending the node's ordinary portable children.
                    let first = queue.len();
                    let room = if depth == MAX_WALK_DEPTH { 0 } else { MAX_WALK_STEPS - first };
                    let remaining = room.checked_sub(def.map_or(0, |d| d.fields.len()))
                        .ok_or(CheckError::Limit(crate::error::Limit::Steps))?;
                    with alloc = alloc {
                        types.collect_bounded(node, &mut queue, remaining, crate::error::Limit::Steps)
                    }?;
                    if let Some(def) = def {
                        // An ADT's portable children are exactly its arguments.
                        // Borrow them from the queue while the overlay grows.
                        let end_args = queue.len();
                        for field in def.fields {
                            let args = queue.as_slice().get(first..end_args)
                                .ok_or(CheckError::Limit(crate::error::Limit::Steps))?;
                            let child = instantiated.copy_from_bounded(
                                def.types, field.ty, Some(args), &mut import_steps,
                            )?;
                            with alloc = alloc { queue.try_push(child) }
                                .map_err(|r| crate::error::table_alloc(r.why))?;
                        }
                    }
                }
                if end == queue.len() {
                    break;
                }
                start = end;
            }
        }
        Ok(())
    }

    fn check_marked_pod_zeroable_adt(
        &mut self, types: PTys<'_>, ty: PTy, adt: ItemKey, at: Range,
    ) -> Result<(), Stop> {
        let attrs = self.reads.attrs(adt)?;
        if !attrs.is_pod() && !attrs.is_zeroable() {
            return Ok(());
        }
        // A target-independent proof must hold at both supported pointer widths.
        let widths: &[PtrBytes] = match self.target_ptr_bits {
            Some(TargetPtrBits::Bits32) => &[PtrBytes::B4],
            Some(TargetPtrBits::Bits64) => &[PtrBytes::B8],
            None => &[PtrBytes::B4, PtrBytes::B8],
        };
        let mut markers = [(attrs.is_pod(), PodAttrKind::Pod), (attrs.is_zeroable(), PodAttrKind::Zeroable)];
        for &width in widths {
            self.check_markers_for_target(types, ty, adt, at, TargetLayout::new(width), &mut markers)?;
            if !markers.iter().any(|&(enabled, _)| enabled) {
                break;
            }
        }
        Ok(())
    }

    fn check_markers_for_target(
        &mut self,
        types: PTys<'_>,
        ty: PTy,
        adt: ItemKey,
        at: Range,
        target: TargetLayout,
        markers: &mut [(bool, PodAttrKind)],
    ) -> Result<(), Stop> {
        // Both markers require a complete walk. Only Pod needs the exact layout.
        let cx = &mut *self.ty;
        let mut mode = if markers.iter().any(|&(enabled, kind)| enabled && matches!(kind, PodAttrKind::Zeroable)) {
            LayoutMode::Zeroable { exact: true }
        } else {
            LayoutMode::Full
        };
        let layout = build_layout_iter(
            &mut self.reads, Seed::Pty(types, ty), target, self.alloc, &mut mode,
            &mut |ix, reads| {
                let param = cx.mk(crate::ty::TyView::Param(ix))?;
                super::cast::proves_sized(cx, param, reads)
            },
        )?;
        let layout = match layout {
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
            Err(PodCheckError::Transmute(_)) => {
                return Err(CheckError::Unported("ADT layout returned a transmute violation").into());
            }
        };
        for (enabled, kind) in markers {
            if !*enabled {
                continue;
            }
            let kind = *kind;
            let verdict = match &layout {
                Ok(map) => match kind {
                    PodAttrKind::Pod if !mode.is_exact() => Err(PodViolation::UnsizedOrOpaque { field: 0 }),
                    PodAttrKind::Pod => check_pod_layout(map).map(|_| ()),
                    PodAttrKind::Zeroable => check_zeroable_layout(map).map(|_| ()),
                },
                Err(violation) => Err(*violation),
            };
            if let Err(violation) = verdict {
                *enabled = false;
                self.typed_findings.try_push(TypedFinding::PodInvariant { adt, kind, violation, at })
                    .map_err(|r| crate::error::table_alloc(r.why))?;
            }
        }
        Ok(())
    }
}

#[inline]
fn uint_layout(target: TargetLayout, u: UintTy) -> Option<(u32, u32, blaze_ty::Ty)> {
    let (bytes, ty) = match u {
        UintTy::U8 => (1, blaze_ty::UintTy::U8),
        UintTy::U16 => (2, blaze_ty::UintTy::U16),
        UintTy::U32 => (4, blaze_ty::UintTy::U32),
        UintTy::U64 => (8, blaze_ty::UintTy::U64),
        UintTy::U128 => (16, blaze_ty::UintTy::U128),
        UintTy::Usize => return Some((
            target.ptr_bytes.bytes(), target.ptr_bytes.align(), blaze_ty::Ty::uint(blaze_ty::UintTy::Usize),
        )),
        UintTy::Bits(_) => return None,
    };
    Some((bytes, bytes, blaze_ty::Ty::uint(ty)))
}

#[inline]
fn int_layout(target: TargetLayout, i: IntTy) -> Option<(u32, u32, blaze_ty::Ty)> {
    let (bytes, ty) = match i {
        IntTy::I8 => (1, blaze_ty::IntTy::I8),
        IntTy::I16 => (2, blaze_ty::IntTy::I16),
        IntTy::I32 => (4, blaze_ty::IntTy::I32),
        IntTy::I64 => (8, blaze_ty::IntTy::I64),
        IntTy::I128 => (16, blaze_ty::IntTy::I128),
        IntTy::Isize => return Some((
            target.ptr_bytes.bytes(), target.ptr_bytes.align(), blaze_ty::Ty::int(blaze_ty::IntTy::Isize),
        )),
        IntTy::Bits(_) => return None,
    };
    Some((bytes, bytes, blaze_ty::Ty::int(ty)))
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
    use super::{
        CheckError, DiscrRepr, IntTy, ItemKey, LangItem, Machine, PNode,
        PodCheckError, PodViolation, PtrBytes, Range, Reads, Stop, TargetLayout, TargetPtrBits,
        TransmuteViolation, TypeAttrs, UintTy, check_no_padding_adt, check_pod_adt, check_pod_adt_in,
        check_pod_layout, check_safe_transmute_call, check_zeroable_adt, check_zeroable_layout, layout_for_target,
    };
    use crate::tests::{failure, success};
    use crate::fixture::Fx;
    use crate::ids::Mutbl;
    use crate::world::Question;

    const TARGET64: TargetLayout = TargetLayout::new(PtrBytes::B8);

    #[test]
    fn pod_array_lengths_follow_const_arguments_across_type_tables() {
        let mut fx = Fx::new();
        let index = fx.usize();
        let n = fx.ty(PNode::ConstParam(0));
        let byte = fx.u8();
        let boolean = fx.ty(PNode::Bool);
        let bytes = fx.ty(PNode::Array(byte, n));
        let flags = fx.ty(PNode::Array(boolean, n));
        let buf = fx.tuple_strukt("Buf", 1, &[bytes]);
        let bad_buf = fx.tuple_strukt("BadBuf", 1, &[flags]);
        let buf_n = fx.adt(buf, &[n]);
        let outer = fx.tuple_strukt("Outer", 1, &[buf_n]);
        for adt in [buf, bad_buf, outer] {
            fx.const_param(adt, 0, index);
            fx.set_attrs(adt, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::POD));
        }
        fx.finish();

        // Only the caller's table contains the concrete lengths.
        let mut caller = Fx::new();
        let four = success(caller.t.usize_value(4));
        let zero = success(caller.t.usize_value(0));
        let full = caller.adt(buf, &[four]);
        let empty = caller.adt(buf, &[zero]);
        let nested = caller.adt(outer, &[four]);
        let invalid = caller.adt(bad_buf, &[four]);
        let alloc = blaze_own::testing::heap().alloc();
        let layout = |ty| success(success(layout_for_target(&fx, caller.t.view(), ty, TARGET64, alloc)));
        for (ty, size) in [(full, 4), (empty, 0), (nested, 4)] {
            let proof = success(check_pod_layout(&layout(ty)));
            assert_eq!((proof.size(), proof.align()), (size, 1));
        }
        assert_eq!(
            check_pod_layout(&layout(invalid)),
            Err(PodViolation::RestrictedBitPattern { field: 0, ty: blaze_ty::Ty::BOOL })
        );
    }

    #[test]
    fn only_empty_arrays_can_omit_an_uninhabited_element() {
        let mut fx = Fx::new();
        let (void, _) = fx.enum_("Void", 0, &[]);
        let void_ty = fx.adt(void, &[]);
        let empty = fx.array(void_ty, 0);
        let one = fx.array(void_ty, 1);
        let param = fx.param(0);
        let wrapper = fx.tuple_strukt("Wrapper", 1, &[param]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
        let wrapped = fx.adt(wrapper, &[void_ty]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let layout = |ty| success(layout_for_target(&fx, fx.t.view(), ty, TARGET64, alloc));
        let zst = success(layout(empty));
        assert_eq!((zst.size(), zst.align()), (0, 1));
        assert!(check_zeroable_layout(&zst).is_ok());
        assert!(check_pod_layout(&zst).is_ok());
        let invalid = PodCheckError::Pod(PodViolation::RestrictedBitPattern {
            field: 0,
            ty: blaze_ty::Ty::NEVER,
        });
        for ty in [wrapped, one] {
            let zeroable = layout(ty).and_then(|map| check_zeroable_layout(&map).map_err(PodCheckError::from));
            let pod = layout(ty).and_then(|map| check_pod_layout(&map).map_err(PodCheckError::from));
            assert_eq!(zeroable, Err(invalid));
            assert_eq!(pod, Err(invalid));
        }
    }

    #[test]
    fn aligned_empty_enum_array_is_zeroable_without_certifying_wrapper_layout() {
        let mut fx = Fx::new();
        let (void, _) = fx.enum_("Void", 0, &[]);
        fx.set_attrs(void, TypeAttrs(0).with_repr_align_log2(Some(3)));
        let void_ty = fx.adt(void, &[]);
        let empty = fx.array(void_ty, 0);
        let byte = fx.u8();
        let bytes = fx.array(byte, 8);
        let wrapper = fx.tuple_strukt("W", 0, &[byte, empty]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_C));
        let w = fx.adt(wrapper, &[]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let opaque = PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
        assert_eq!(success(check_pod_adt(&fx, wrapper, TARGET64, alloc)), Err(opaque));
        assert_eq!(success(check_safe_transmute_call(&fx, fx.t.view(), bytes, w, TARGET64, alloc)), Err(opaque));
        let proof = success(success(check_zeroable_adt(&fx, wrapper, TARGET64, alloc)));
        assert_eq!(proof.layout(), None);
    }

    #[test]
    fn repr_isize_without_zero_evidence_rejects_nonempty_wrappers_at_both_widths() {
        let mut fx = Fx::new();
        let discr = DiscrRepr::Int(IntTy::Isize);
        let (adt, _) = fx.enum_("E", 0, &[("Zero", &[]), ("One", &[])]);
        fx.set_attrs(adt, TypeAttrs(TypeAttrs::ZEROABLE).with_discr(discr));
        let e = fx.adt(adt, &[]);
        let wrapper = fx.tuple_strukt("W", 0, &[e]);
        let array = fx.array(e, 4);
        let array_wrapper = fx.tuple_strukt("Array", 0, &[array]);
        let word = fx.u32();
        let record = fx.strukt("S", 0, &[("a", word), ("e", e)]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT | TypeAttrs::ZEROABLE));
        fx.set_attrs(array_wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
        fx.set_attrs(record, TypeAttrs(TypeAttrs::REPR_C));
        let wrapped = fx.adt(wrapper, &[]);
        let s = fx.adt(record, &[]);
        let (nonzero, _) = fx.enum_("Nonzero", 0, &[("One", &[]), ("Two", &[])]);
        fx.set_attrs(nonzero, TypeAttrs(TypeAttrs::ENUM_NO_ZERO_DISCR).with_discr(discr));
        let nonzero_ty = fx.adt(nonzero, &[]);
        let nonzero_array = fx.array(nonzero_ty, 4);
        let invalid_array = fx.tuple_strukt("InvalidArray", 0, &[nonzero_array]);
        fx.set_attrs(invalid_array, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
        let (drop_enum, _) = fx.enum_("Droppable", 0, &[("Zero", &[]), ("One", &[])]);
        fx.set_attrs(drop_enum, TypeAttrs(0).with_discr(discr));
        let drop_ty = fx.adt(drop_enum, &[]);
        let drop_tr = fx.tr("Drop", 1, Default::default(), &[]);
        fx.lang(LangItem::Drop, drop_tr);
        fx.imp("DropForEnum", 0, drop_ty, Some((drop_tr, &[])), &[], Default::default());
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        for target in [TargetLayout::new(PtrBytes::B4), TARGET64] {
            for key in [adt, wrapper, array_wrapper, record] {
                assert!(matches!(
                    success(check_zeroable_adt(&fx, key, target, alloc)),
                    Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { .. }))
                ));
                assert!(success(check_pod_adt(&fx, key, target, alloc)).is_err());
                assert!(success(check_no_padding_adt(&fx, key, target, alloc)).is_err());
            }
            for ty in [e, wrapped, array, s] {
                assert!(matches!(
                    success(check_safe_transmute_call(&fx, fx.t.view(), ty, ty, target, alloc)),
                    Err(PodCheckError::Transmute(TransmuteViolation::UnsizedOrOpaque)
                        | PodCheckError::Pod(PodViolation::UnsizedOrOpaque { .. }))
                ));
            }
            for key in [nonzero, invalid_array] {
                assert!(matches!(
                    success(check_zeroable_adt(&fx, key, target, alloc)),
                    Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
                ));
            }
            assert_eq!(
                success(check_zeroable_adt(&fx, drop_enum, target, alloc)),
                Err(PodCheckError::Pod(PodViolation::DropGlue { field: 0 }))
            );
        }
        let mut body = crate::fixture::Bb::new();
        let root = body.bool();
        let mut cx = crate::InferCtx::new_in(alloc);
        let mut machine = success(Machine::new_in(
            body.view(ItemKey(42), root), Reads::new_in(&fx, alloc), &mut cx, crate::machine::Plant::None, alloc,
        ));
        success(machine.check_marked_pod_zeroable_adt(fx.t.view(), e, adt, Range::default()));
        success(machine.check_marked_pod_zeroable_adt(fx.t.view(), wrapped, wrapper, Range::default()));
        assert_eq!(machine.typed_findings.len(), 2);
    }

    #[test]
    fn empty_isize_enum_array_is_zeroable_without_proving_alignment() {
        for flags in [0, TypeAttrs::ENUM_NO_ZERO_DISCR] {
            let mut fx = Fx::new();
            let (adt, _) = fx.enum_("E", 0, &[("A", &[]), ("B", &[])]);
            fx.set_attrs(adt, TypeAttrs(flags).with_discr(DiscrRepr::Int(IntTy::Isize)));
            let e = fx.adt(adt, &[]);
            let empty = fx.array(e, 0);
            let wrapper = fx.tuple_strukt("W", 0, &[empty]);
            fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_C));
            fx.finish();
            let alloc = blaze_own::testing::heap().alloc();
            for target in [TargetLayout::new(PtrBytes::B4), TARGET64] {
                let proof = success(success(check_zeroable_adt(&fx, wrapper, target, alloc)));
                assert_eq!(proof.layout(), None);
                let opaque = PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
                assert_eq!(success(check_pod_adt(&fx, wrapper, target, alloc)), Err(opaque));
                assert_eq!(success(check_no_padding_adt(&fx, wrapper, target, alloc)), Err(opaque));
            }
        }
    }

    #[test]
    fn default_enum_logical_isize_does_not_prove_a_pointer_sized_tag() {
        let mut fx = Fx::new();
        let word = fx.u32();
        let (adt, _) = fx.enum_("E", 0, &[("A", &[]), ("B", &[])]);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Int(IntTy::Isize)));
        let e = fx.adt(adt, &[]);
        let empty = fx.array(e, 0);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let target = TargetLayout::new(PtrBytes::B4);
        let layout = success(success(layout_for_target(&fx, fx.t.view(), e, target, alloc)));
        assert_eq!(layout.flags().first_unsized_or_opaque, Some(0));
        assert_ne!(layout.size(), 4);
        assert!(matches!(
            success(layout_for_target(&fx, fx.t.view(), empty, target, alloc)),
            Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 }))
        ));
        for dst in [word, e] {
            assert_eq!(
                success(check_safe_transmute_call(&fx, fx.t.view(), e, dst, target, alloc)),
                Err(PodCheckError::Transmute(TransmuteViolation::UnsizedOrOpaque))
            );
        }
    }

    #[test]
    fn aligned_enum_keeps_tail_padding_through_transparent_wrappers() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let (adt, _) = fx.enum_("E", 0, &[("A", &[]), ("B", &[])]);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)).with_repr_align_log2(Some(3)));
        let e = fx.adt(adt, &[]);
        let param = fx.param(0);
        let wrapper = fx.tuple_strukt("W", 1, &[param]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
        let inner = fx.adt(wrapper, &[e]);
        let outer = fx.adt(wrapper, &[inner]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        for src in [e, outer] {
            let layout = success(success(layout_for_target(&fx, fx.t.view(), src, TARGET64, alloc)));
            assert_eq!((layout.size(), layout.align()), (8, 8));
            assert_eq!(layout.first_padding_hole(), Some((1, 7)));
            assert_eq!(
                success(check_safe_transmute_call(&fx, fx.t.view(), src, byte, TARGET64, alloc)),
                Err(PodCheckError::Transmute(TransmuteViolation::SizeMismatch { src_size: 8, dst_size: 1 }))
            );
        }
    }

    #[test]
    fn repr_u8_without_zero_discriminant_evidence_rejects_zeroable() {
        let mut fx = Fx::new();
        // Bootstrap gives `#[repr(u8)] enum E { A = 1, B = 2 }` the same rows as implicit tags.
        let (adt, _) = fx.enum_("E", 0, &[("A", &[]), ("B", &[])]);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(
            success(check_zeroable_adt(&fx, adt, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));
        assert!(success(check_pod_adt(&fx, adt, TARGET64, alloc)).is_err());
    }

    #[test]
    fn byte_enum_variant_count_cannot_prove_tag_validity() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let names: [_; 256] = core::array::from_fn(|i| std::format!("V{i}"));
        let fields: &[super::PTy] = &[];
        let variants = names.each_ref().map(|name| (name.as_str(), fields));
        let (unsigned, _) = fx.enum_("Unsigned256", 0, &variants);
        let (signed, _) = fx.enum_("Signed256", 0, &variants);
        let (partial, _) = fx.enum_("Enum2", 0, &[("A", &[]), ("B", &[])]);
        let repr = TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8));
        fx.set_attrs(unsigned, repr);
        fx.set_attrs(signed, TypeAttrs(0).with_discr(DiscrRepr::Int(IntTy::I8)));
        fx.set_attrs(partial, repr);
        let unsigned_ty = fx.adt(unsigned, &[]);
        let signed_ty = fx.adt(signed, &[]);
        let partial_ty = fx.adt(partial, &[]);
        let repeated = fx.tuple(&[unsigned_ty; super::MAX_WALK_STEPS / 256 + 1]);
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(
            success(layout_for_target(&fx, fx.t.view(), repeated, TARGET64, alloc)),
            Err(PodCheckError::StepLimitExceeded)
        ));
        let check = |src, dst| success(check_safe_transmute_call(&fx, fx.t.view(), src, dst, TARGET64, alloc));
        for (adt, ty) in [(unsigned, unsigned_ty), (signed, signed_ty), (partial, partial_ty)] {
            assert!(matches!(
                success(check_pod_adt(&fx, adt, TARGET64, alloc)),
                Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
            ));
            assert!(matches!(
                success(check_zeroable_adt(&fx, adt, TARGET64, alloc)),
                Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
            ));
            assert_eq!(
                check(byte, ty),
                Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch { offset: 0, len: 1 }))
            );
            assert!(check(ty, byte).is_ok());
        }
    }

    #[test]
    fn unknown_enum_tags_cannot_certify_bool_to_nested_wrapper() {
        let mut fx = Fx::new();
        let boolean = fx.ty(PNode::Bool);
        // World exposes the same rows for A = 0, B = 2 as for A = 0, B = 1.
        let (adt, _) = fx.enum_("E", 0, &[("A", &[]), ("B", &[])]);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
        let e = fx.adt(adt, &[]);
        let param = fx.param(0);
        let wrapper = fx.tuple_strukt("Wrapper", 1, &[param]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
        let inner = fx.adt(wrapper, &[e]);
        let outer = fx.adt(wrapper, &[inner]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        assert_eq!(
            success(check_safe_transmute_call(&fx, fx.t.view(), boolean, outer, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch { offset: 0, len: 1 }))
        );
    }

    #[test]
    fn empty_arrays_cannot_use_backing_array_alignment_for_simd() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let lanes = fx.array(byte, 16);
        let vector = fx.tuple_strukt("V", 0, &[lanes]);
        fx.set_attrs(vector, TypeAttrs(TypeAttrs::SIMD));
        let v = fx.adt(vector, &[]);
        let large = fx.array(v, 4097);
        let empty = fx.array(large, 0);
        let wrapper = fx.tuple_strukt("S", 0, &[byte, empty]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_C));
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let invalid = PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
        for key in [vector, wrapper] {
            assert_eq!(success(check_pod_adt(&fx, key, TARGET64, alloc)), Err(invalid));
            assert_eq!(success(check_no_padding_adt(&fx, key, TARGET64, alloc)), Err(invalid));
        }
    }

    #[test]
    fn empty_arrays_preserve_nested_enum_alignment_without_proving_the_element() {
        let mut fx = Fx::new();
        let wide = fx.ty(PNode::Uint(UintTy::U64));
        let repr = TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8));
        let (adt, _) = fx.enum_("E", 0, &[("A", &[wide]), ("B", &[])]);
        fx.set_attrs(adt, repr);
        let e = fx.adt(adt, &[]);
        let (outer_adt, _) = fx.enum_("Outer", 0, &[("A", &[e]), ("B", &[])]);
        fx.set_attrs(outer_adt, repr);
        let outer = fx.adt(outer_adt, &[]);
        let empty = fx.array(e, 0);
        let one = fx.array(e, 1);
        let nested = fx.array(one, 0);
        let outer_empty = fx.array(outer, 0);
        let empty_wrapper = fx.tuple_strukt("Empty", 0, &[empty]);
        let nested_wrapper = fx.tuple_strukt("Nested", 0, &[nested]);
        let outer_wrapper = fx.tuple_strukt("OuterEmpty", 0, &[outer_empty]);
        let one_wrapper = fx.tuple_strukt("One", 0, &[one]);
        for wrapper in [empty_wrapper, nested_wrapper, outer_wrapper, one_wrapper] {
            fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_C));
        }
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        for key in [empty_wrapper, nested_wrapper, outer_wrapper] {
            let proof = success(success(check_pod_adt(&fx, key, TARGET64, alloc)));
            assert_eq!((proof.size(), proof.align()), (0, 8));
            assert!(success(check_zeroable_adt(&fx, key, TARGET64, alloc)).is_ok());
        }
        let invalid = PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 });
        for key in [adt, outer_adt, one_wrapper] {
            assert_eq!(success(check_pod_adt(&fx, key, TARGET64, alloc)), Err(invalid));
            assert_eq!(success(check_zeroable_adt(&fx, key, TARGET64, alloc)), Err(invalid));
            assert_eq!(success(check_no_padding_adt(&fx, key, TARGET64, alloc)), Err(invalid));
        }
    }

    #[test]
    fn empty_arrays_of_non_exhaustive_enums_require_a_fixed_alignment() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let repr = TypeAttrs(TypeAttrs::NON_EXHAUSTIVE).with_discr(DiscrRepr::Uint(UintTy::U8));
        let (unit, _) = fx.enum_("Fieldless", 0, &[("A", &[]), ("B", &[])]);
        let (data, _) = fx.enum_("Payload", 0, &[("A", &[byte]), ("B", &[])]);
        let [empty, unknown] = [unit, data].map(|adt| {
            fx.set_attrs(adt, repr);
            let ty = fx.adt(adt, &[]);
            fx.array(ty, 0)
        });
        let tags = [("Unread", DiscrRepr::Unread), ("Logical", DiscrRepr::Int(IntTy::Isize))];
        let [unread, logical] = tags.map(|(name, discr)| {
            let (adt, _) = fx.enum_(name, 0, &[]);
            fx.set_attrs(adt, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE).with_discr(discr));
            let ty = fx.adt(adt, &[]);
            fx.array(ty, 0)
        });
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let layout = |ty| success(layout_for_target(&fx, fx.t.view(), ty, TARGET64, alloc));
        let map = success(layout(empty));
        assert_eq!((map.size(), map.align()), (0, 1));
        assert!(check_pod_layout(&map).is_ok());
        assert!(check_zeroable_layout(&map).is_ok());
        let invalid = PodCheckError::Pod(PodViolation::NonExhaustiveEnum);
        assert_eq!(success(check_pod_adt(&fx, unit, TARGET64, alloc)), Err(invalid));
        assert_eq!(success(check_zeroable_adt(&fx, unit, TARGET64, alloc)), Err(invalid));
        for ty in [unknown, unread, logical] {
            assert!(matches!(layout(ty), Err(error) if error == invalid));
        }
    }

    #[test]
    fn empty_enum_array_needs_only_the_alignment_of_a_large_payload() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let large = fx.array(byte, 65_537);
        let (adt, _) = fx.enum_("E", 0, &[("A", &[large]), ("B", &[])]);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
        let e = fx.adt(adt, &[]);
        let empty = fx.array(e, 0);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let map = success(success(layout_for_target(&fx, fx.t.view(), empty, TARGET64, alloc)));
        assert_eq!((map.size(), map.align()), (0, 1));
        assert!(check_pod_layout(&map).is_ok());
        assert!(check_zeroable_layout(&map).is_ok());
    }

    #[test]
    fn empty_enum_array_needs_known_alignment_from_every_variant() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let wide = fx.ty(PNode::Uint(UintTy::U64));
        let unsized_field = fx.ty(PNode::Str);
        let [empty, opaque] = [("Wide", wide), ("Opaque", unsized_field)].map(|(name, field)| {
            let (adt, _) = fx.enum_(name, 0, &[("A", &[byte]), ("B", &[field])]);
            fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
            let e = fx.adt(adt, &[]);
            fx.array(e, 0)
        });
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let layout = |ty| success(layout_for_target(&fx, fx.t.view(), ty, TARGET64, alloc));
        let aligned = success(layout(empty));
        assert_eq!((aligned.size(), aligned.align()), (0, 8));
        assert!(matches!(layout(opaque), Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { .. }))));
    }

    #[test]
    fn repr_u8_payload_enum_has_no_tag_only_layout_or_padding_proof() {
        let mut fx = Fx::new();
        let wide = fx.ty(PNode::Uint(UintTy::U64));
        let (adt, _) = fx.enum_("E", 0, &[("A", &[wide]), ("B", &[])]);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
        let ty = fx.adt(adt, &[]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(
            success(layout_for_target(&fx, fx.t.view(), ty, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 }))
        ));
        assert_eq!(
            success(check_no_padding_adt(&fx, adt, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { field: 0 }))
        );
    }

    #[test]
    fn finite_nested_wrapper_instantiations_are_zeroable() {
        let mut fx = Fx::new();
        let param = fx.param(0);
        let wrapper = fx.tuple_strukt("Wrapper", 1, &[param]);
        let byte = fx.u8();
        let inner = fx.adt(wrapper, &[byte]);
        let outer = fx.adt(wrapper, &[inner]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let layout = success(success(layout_for_target(&fx, fx.t.view(), outer, TARGET64, alloc)));
        assert_eq!(success(check_zeroable_layout(&layout)).size(), 1);
    }

    #[test]
    fn checker_uses_target_width_for_padding_and_transmute() {
        let mut fx = Fx::new();
        let word = fx.u32();
        let index = fx.usize();
        let wide = fx.ty(PNode::Uint(UintTy::U64));
        let pair = fx.strukt("Pair", 0, &[("word", word), ("index", index)]);
        let pair_ty = fx.adt(pair, &[]);
        fx.set_attrs(pair, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::POD));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let mut body = crate::fixture::Bb::new();
        let root = body.bool();
        for (bits, findings) in [(Some(TargetPtrBits::Bits32), 0), (Some(TargetPtrBits::Bits64), 1), (None, 1)] {
            let mut cx = crate::InferCtx::new_in(alloc);
            let mut machine = success(Machine::new_in(
                body.view(ItemKey(42), root), Reads::new_in(&fx, alloc), &mut cx, crate::machine::Plant::None, alloc,
            ));
            machine.target_ptr_bits = bits;
            success(machine.check_marked_pod_zeroable_adt(fx.t.view(), pair_ty, pair, Range::default()));
            assert_eq!(machine.typed_findings.len(), findings);
        }
        let target = TargetLayout::new(PtrBytes::B4);
        let proof = success(success(check_no_padding_adt(&fx, pair, target, alloc)));
        assert_eq!((proof.size(), proof.align()), (8, 4));
        assert_eq!(
            success(check_safe_transmute_call(&fx, fx.t.view(), index, wide, target, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::SizeMismatch { src_size: 4, dst_size: 8 }))
        );
        assert!(success(check_safe_transmute_call(&fx, fx.t.view(), index, wide, TARGET64, alloc)).is_ok());
    }

    #[test]
    fn pattern_endpoints_use_the_enclosing_const_arguments() {
        for (kind, max) in [(UintTy::U8, u128::from(u8::MAX)), (UintTy::U32, u128::from(u32::MAX))] {
            let mut fx = Fx::new();
            let base = fx.ty(PNode::Uint(kind));
            let lo = fx.ty(PNode::ConstParam(0));
            let hi = fx.ty(PNode::ConstParam(1));
            let ranges = fx.list(&[lo, hi]);
            let field = fx.ty(PNode::Pat(base, ranges));
            let bounded = fx.tuple_strukt("Bounded", 2, &[field]);
            fx.const_param(bounded, 0, base);
            fx.const_param(bounded, 1, base);
            fx.set_attrs(bounded, TypeAttrs(TypeAttrs::REPR_C));
            let zero = fx.ty(PNode::ConstValue { ty: base, bits: 0 });
            let one = fx.ty(PNode::ConstValue { ty: base, bits: 1 });
            let upper = fx.ty(PNode::ConstValue { ty: base, bits: max });
            let full = fx.adt(bounded, &[zero, upper]);
            let nonzero = fx.adt(bounded, &[one, upper]);
            fx.finish();
            let alloc = blaze_own::testing::heap().alloc();
            let layout = |ty| success(success(layout_for_target(&fx, fx.t.view(), ty, TARGET64, alloc)));
            assert!(check_zeroable_layout(&layout(full)).is_ok());
            assert!(check_zeroable_layout(&layout(nonzero)).is_err());
        }
    }

    #[test]
    fn pattern_endpoints_share_the_layout_step_budget() {
        let mut fx = Fx::new();
        let base = fx.u32();
        let endpoint = fx.ty(PNode::ConstValue { ty: base, bits: 1 });
        let ranges = fx.list(&[endpoint; super::MAX_WALK_STEPS + 2]);
        let pattern = fx.ty(PNode::Pat(base, ranges));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(
            success(layout_for_target(&fx, fx.t.view(), pattern, TARGET64, alloc)),
            Err(PodCheckError::StepLimitExceeded)
        ));
    }

    #[test]
    fn marker_walk_bounds_depth_and_charges_repeated_children() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let mut deep = byte;
        for _ in 0..super::MAX_WALK_DEPTH {
            deep = fx.r(Mutbl::Not, deep);
        }
        let too_deep = fx.r(Mutbl::Not, deep);
        let wide = fx.tuple(&[byte; super::MAX_WALK_STEPS - 1]);
        let too_wide = fx.tuple(&[byte; super::MAX_WALK_STEPS]);
        // Every back edge has a distinct instantiation, so only the bound stops it.
        let param = fx.param(0);
        let growing = fx.tuple_strukt("Growing", 1, &[param]);
        let pair = fx.tuple(&[param, param]);
        let next = fx.adt(growing, &[pair]);
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, next));
        fx.set_struct_fields(growing, &[("0", ptr)]);
        let expanding = fx.adt(growing, &[byte]);
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let mut body = crate::fixture::Bb::new();
        let root = body.bool();
        let mut cx = crate::InferCtx::new_in(alloc);
        let mut machine = success(Machine::new_in(
            body.view(ItemKey(42), root), Reads::new_in(&fx, alloc), &mut cx, crate::machine::Plant::None, alloc,
        ));
        for ty in [deep, wide] {
            success(machine.pod_zeroable_adts(&fx.t, &[ty], &[]));
        }
        for ty in [too_deep, too_wide, expanding] {
            assert!(matches!(
                machine.pod_zeroable_adts(&fx.t, &[ty], &[]),
                Err(super::Stop::Error(super::CheckError::Limit(crate::error::Limit::Steps)))
            ));
        }
    }

    #[test]
    fn uninitialized_local_validates_its_declared_pod_type() {
        let mut fx = Fx::new();
        let param = fx.param(0);
        let bad = fx.tuple_strukt("Bad", 1, &[param]);
        fx.set_attrs(bad, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::POD));
        let unit = fx.unit();
        let owner = fx.func("local", 0, &[], unit, Default::default());
        fx.finish();

        // The only occurrence of Bad<bool> is in `let unused: Bad<bool>;`.
        let mut body = crate::fixture::Bb::new();
        let boolean = body.ty(PNode::Bool);
        let args = success(body.t.intern_list(&[boolean]));
        let invalid = body.ty(PNode::Adt(bad, args));
        let unused = body.bind("unused");
        let decl = body.let_uninit(unused, Some(invalid));
        let root = body.block(&[decl], None);
        let local_at = body.view(owner, root).pat_range(unused);
        let (checked, _) = crate::suite::check_body_by(
            &fx, &body, owner, root, crate::machine::Plant::None, crate::infer::InferPlant::None, false,
        );
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert!(checked.findings.iter().any(|finding| matches!(
            finding,
            super::TypedFinding::PodInvariant {
                adt, at, kind: super::PodAttrKind::Pod,
                violation: PodViolation::RestrictedBitPattern { field: 0, ty },
            } if *adt == bad && *at == local_at && *ty == blaze_ty::Ty::BOOL
        )));
    }

    #[test]
    fn unused_parameters_validate_nested_pod_instantiations() {
        let mut fx = Fx::new();
        let param = fx.param(0);
        let bad = fx.tuple_strukt("Bad", 1, &[param]);
        fx.set_attrs(bad, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::POD));
        let wrap = fx.tuple_strukt("Wrap", 1, &[param]);
        let boolean = fx.ty(PNode::Bool);
        let invalid = fx.adt(bad, &[boolean]);
        let tuple = fx.tuple(&[invalid]);
        let wrapped = fx.adt(wrap, &[invalid]);
        let reference = fx.r(Mutbl::Not, invalid);
        // Outer<bool> mentions Bad<T> only in its field definition.
        let field = fx.adt(bad, &[param]);
        let outer = fx.tuple_strukt("Outer", 1, &[field]);
        let nested = fx.adt(outer, &[boolean]);
        let (choice, _) = fx.enum_("Choice", 1, &[("Empty", &[]), ("Value", &[field])]);
        let variant = fx.adt(choice, &[boolean]);
        let owners = [
            ("tuple", tuple), ("wrapped", wrapped), ("reference", reference),
            ("nested", nested), ("variant", variant),
        ]
            .map(|(name, input)| fx.func(name, 0, &[input], boolean, Default::default()));
        fx.finish();

        for owner in owners {
            let mut body = crate::fixture::Bb::new();
            let unused = body.param("unused");
            let root = body.bool();
            let parameter_at = body.view(owner, root).pat_range(unused);
            let (checked, _) = crate::suite::check_body_by(
                &fx, &body, owner, root, crate::machine::Plant::None, crate::infer::InferPlant::None, false,
            );
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            let mut violations = checked.findings.iter().filter(|f| f.lint() == "pod-invariant");
            assert!(matches!(
                violations.next(),
                Some(super::TypedFinding::PodInvariant {
                    adt, at, kind: super::PodAttrKind::Pod,
                    violation: PodViolation::RestrictedBitPattern { field: 0, ty },
                }) if *adt == bad && *at == parameter_at && *ty == blaze_ty::Ty::BOOL
            ));
            assert!(violations.next().is_none());
        }
    }

    #[test]
    fn recursive_unmarked_fields_validate_each_pod_instantiation_once() {
        let mut fx = Fx::new();
        let param = fx.param(0);
        let bad = fx.tuple_strukt("Bad", 1, &[param]);
        fx.set_attrs(bad, TypeAttrs(TypeAttrs::REPR_C | TypeAttrs::POD));
        let inner = fx.adt(bad, &[param]);
        let rec = fx.tuple_strukt("Rec", 1, &[param, inner]);
        let recursive = fx.adt(rec, &[param]);
        let next = fx.ty(PNode::Ptr(Mutbl::Not, recursive));
        fx.set_struct_fields(rec, &[("0", next), ("1", inner)]);
        let word = fx.u32();
        let boolean = fx.ty(PNode::Bool);
        let valid = fx.adt(rec, &[word]);
        let invalid = fx.adt(rec, &[boolean]);
        let clean = fx.func("clean", 0, &[valid], boolean, Default::default());
        let mixed = fx.func("mixed", 0, &[valid, invalid], boolean, Default::default());
        fx.finish();

        for owner in [clean, mixed] {
            let mut body = crate::fixture::Bb::new();
            body.param("valid");
            let invalid_pat = (owner == mixed).then(|| body.param("invalid"));
            let root = body.bool();
            let (checked, _) = crate::suite::check_body_by(
                &fx, &body, owner, root, crate::machine::Plant::None, crate::infer::InferPlant::None, false,
            );
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            let mut violations = checked.findings.iter().filter(|f| f.lint() == "pod-invariant");
            if let Some(pat) = invalid_pat {
                let parameter_at = body.view(owner, root).pat_range(pat);
                assert!(matches!(
                    violations.next(),
                    Some(super::TypedFinding::PodInvariant {
                        adt, at, kind: super::PodAttrKind::Pod,
                        violation: PodViolation::RestrictedBitPattern { field: 0, ty },
                    }) if *adt == bad && *at == parameter_at && *ty == blaze_ty::Ty::BOOL
                ));
            }
            assert!(violations.next().is_none());
        }
    }

    #[test]
    fn zeroable_body_checks_each_concrete_instantiation_once() {
        let mut fx = Fx::new();
        let param = fx.param(0);
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, param));
        let handle = fx.tuple_strukt("Handle", 1, &[ptr]);
        let wrapper = fx.tuple_strukt("Wrapper", 1, &[param]);
        for adt in [handle, wrapper] {
            fx.set_attrs(adt, TypeAttrs(TypeAttrs::ZEROABLE));
        }
        let byte = fx.u8();
        let reference = fx.r(Mutbl::Not, byte);
        let handle_byte = fx.adt(handle, &[byte]);
        let valid = fx.adt(wrapper, &[byte]);
        let invalid = fx.adt(wrapper, &[reference]);
        let clean = fx.func("clean", 0, &[handle_byte], handle_byte, Default::default());
        let mixed = fx.func("mixed", 0, &[valid, invalid], invalid, Default::default());
        fx.finish();

        for owner in [clean, mixed] {
            let mut body = crate::fixture::Bb::new();
            if owner == mixed {
                body.param("valid");
            }
            let value = body.param("value");
            let root = body.local(value);
            let (checked, _) = crate::suite::check_body_by(
                &fx, &body, owner, root, crate::machine::Plant::None, crate::infer::InferPlant::None, false,
            );
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            let mut violations = checked.findings.iter().filter(|f| f.lint() == "zeroable-invariant");
            if owner == mixed {
                assert!(matches!(
                    violations.next(),
                    Some(super::TypedFinding::PodInvariant {
                        adt, violation: PodViolation::PointerOrRef { field: 0 }, ..
                    }) if *adt == wrapper
                ));
            }
            assert!(violations.next().is_none());
        }
    }

    #[test]
    fn zeroable_handle_uses_the_pointee_bound_in_the_callers_environment() {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        let param = fx.param(0);
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, param));
        let handle = fx.tuple_strukt("Handle", 1, &[ptr]);
        fx.set_attrs(handle, TypeAttrs(TypeAttrs::ZEROABLE));
        let other = fx.param(1);
        let thin = fx.adt(handle, &[param]);
        let unknown = fx.adt(handle, &[other]);
        let owner = fx.func("handles", 2, &[thin, unknown], thin, [].into());
        fx.unsized_fn_param(owner, 1);
        fx.finish();

        let mut body = crate::fixture::Bb::new();
        let valid = body.param("thin");
        let invalid = body.param("unknown");
        let root = body.local(valid);
        let invalid_at = body.view(owner, root).pat_range(invalid);
        let (checked, _) = crate::suite::check_body_by(
            &fx, &body, owner, root, crate::machine::Plant::None, crate::infer::InferPlant::None, false,
        );
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        let mut violations = checked.findings.iter().filter(|f| f.lint() == "zeroable-invariant");
        assert!(matches!(
            violations.next(),
            Some(super::TypedFinding::PodInvariant {
                adt, at, violation: PodViolation::UnsizedOrOpaque { field: 0 }, ..
            }) if *adt == handle && *at == invalid_at
        ));
        assert!(violations.next().is_none());
    }

    #[test]
    fn zeroable_raw_pointers_require_zero_valid_metadata() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let slice = fx.ty(PNode::Slice(byte));
        let string = fx.ty(PNode::Str);
        let tr = fx.tr("Trait", 1, Default::default(), &[]);
        let pred = fx.ty(PNode::ExTrait(tr, crate::ids::List::EMPTY));
        let object = success(fx.t.dynamic(&[pred]));
        let param = fx.param(0);
        let tail = fx.strukt("Tail", 1, &[("prefix", byte), ("tail", param)]);
        let tail_object = fx.adt(tail, &[object]);
        let tail_slice = fx.adt(tail, &[slice]);
        let cases = [Mutbl::Not, Mutbl::Mut].map(|mutbl| {
            [slice, string, tail_slice, object, tail_object].map(|ty| fx.ty(PNode::Ptr(mutbl, ty)))
        });
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        for width in [PtrBytes::B4, PtrBytes::B8] {
            let target = TargetLayout::new(width);
            for [slice, string, tail_slice, object, tail_object] in cases {
                for ty in [slice, string, tail_slice] {
                    let map = success(success(layout_for_target(&fx, fx.t.view(), ty, target, alloc)));
                    assert!(check_zeroable_layout(&map).is_ok());
                }
                for ty in [object, tail_object] {
                    let map = success(success(layout_for_target(&fx, fx.t.view(), ty, target, alloc)));
                    assert_eq!((map.size_u32(), map.align()), (2 * width.bytes(), width.bytes()));
                    assert!(check_zeroable_layout(&map).is_err());
                }
            }
        }
    }

    #[test]
    fn pointer_layout_follows_the_target_in_scalars_and_structs() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let pointer = fx.ty(PNode::Ptr(Mutbl::Not, byte));
        let reference = fx.r(Mutbl::Not, byte);
        let string = fx.ty(PNode::Str);
        let string_ref = fx.r(Mutbl::Not, string);
        let slice = fx.ty(PNode::Slice(byte));
        let slice_ptr = fx.ty(PNode::Ptr(Mutbl::Not, slice));
        let tr = fx.tr("Trait", 1, Default::default(), &[]);
        let pred = fx.ty(PNode::ExTrait(tr, crate::ids::List::EMPTY));
        let object = success(fx.t.dynamic(&[pred]));
        let object_ref = fx.r(Mutbl::Not, object);
        let param = fx.param(0);
        let tail = fx.strukt("Tail", 1, &[("prefix", byte), ("tail", param)]);
        let unsized_tail = fx.adt(tail, &[slice]);
        let tail_ref = fx.r(Mutbl::Mut, unsized_tail);
        let sized_tail = fx.adt(tail, &[string_ref]);
        let thin = fx.ty(PNode::Ptr(Mutbl::Mut, sized_tail));
        let unsigned = fx.usize();
        let signed = fx.ty(PNode::Int(IntTy::Isize));
        let pair = fx.strukt("Pair", 0, &[("x", unsigned), ("y", signed)]);
        fx.set_attrs(pair, TypeAttrs(TypeAttrs::REPR_C));
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        for (width, bytes) in [(PtrBytes::B4, 4), (PtrBytes::B8, 8)] {
            let target = TargetLayout::new(width);
            let mut reads = Reads::new_in(&fx, alloc);
            for ty in [pointer, reference, unsigned, signed, thin] {
                let map = success(success(layout_for_target(&fx, fx.t.view(), ty, target, alloc)));
                assert_eq!((map.size_u32(), map.align()), (bytes, bytes));
            }
            for ty in [string_ref, slice_ptr, tail_ref, object_ref] {
                let map = success(success(layout_for_target(&fx, fx.t.view(), ty, target, alloc)));
                assert_eq!((map.size_u32(), map.align()), (2 * bytes, bytes));
            }
            let proof = success(success(check_pod_adt_in(&mut reads, pair, target, alloc)));
            assert_eq!((proof.size(), proof.align()), (2 * bytes, bytes));
        }
    }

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

        let p_hdr = success(success(check_pod_adt(&fx, header, TARGET64, alloc)));
        assert_eq!(p_hdr.size(), 8);
        assert_eq!(p_hdr.align(), 4);

        let p_pkt = success(success(check_pod_adt(&fx, packet, TARGET64, alloc)));
        assert_eq!(p_pkt.size(), 24);
        assert_eq!(p_pkt.align(), 4);

        let p_packed = success(success(check_pod_adt(&fx, packed, TARGET64, alloc)));
        assert_eq!(p_packed.size(), 5);
        assert_eq!(p_packed.align(), 1);

        let p_trans = success(success(check_pod_adt(&fx, transparent_u32, TARGET64, alloc)));
        assert_eq!(p_trans.size(), 4);
        assert_eq!(p_trans.align(), 4);

        let p_gen = success(success(check_pod_adt(&fx, two_u32s, TARGET64, alloc)));
        assert_eq!(p_gen.size(), 8);
        assert_eq!(p_gen.align(), 4);

        // Verify `Reads` records `Question::Adt` and `Question::Attrs`.
        let mut reads = Reads::new_in(&fx, alloc);
        let _ = success(check_pod_adt_in(&mut reads, packet, TARGET64, alloc));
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

        // 6b. Front2 explicitly reports that no variant has discriminant zero.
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
            success(check_pod_adt(&fx, rust_repr, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::InvalidRepr { field: None }))
        );
        assert!(success(check_zeroable_adt(&fx, rust_repr, TARGET64, alloc)).is_ok());

        assert_eq!(
            success(check_pod_adt(&fx, nested_rust_repr, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::InvalidRepr { field: Some(1) }))
        );

        let pad_err = failure(success(check_pod_adt(&fx, padded, TARGET64, alloc)));
        assert_eq!(pad_err, PodCheckError::Pod(PodViolation::PaddingHole { offset: 1, len: 3 }));
        let pad_msg = blaze_own::format_in!(alloc, "{pad_err}");
        assert!(pad_msg.contains("3-byte") && pad_msg.contains("offset 1") && pad_msg.contains("_pad: [u8; 3]"), "pad msg: {pad_msg}");
        // Padded struct is still Zeroable!
        assert!(success(check_zeroable_adt(&fx, padded, TARGET64, alloc)).is_ok());

        assert_eq!(
            success(check_pod_adt(&fx, over_aligned, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::PaddingHole { offset: 4, len: 12 }))
        );

        assert_eq!(
            success(check_pod_adt(&fx, with_bool, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern {
                field: 0,
                ty: blaze_ty::Ty::BOOL,
            }))
        );
        assert!(success(check_zeroable_adt(&fx, with_bool, TARGET64, alloc)).is_ok());

        assert_eq!(
            success(check_pod_adt(&fx, with_char, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern {
                field: 0,
                ty: blaze_ty::Ty::CHAR,
            }))
        );

        assert!(matches!(
            success(check_pod_adt(&fx, with_nz, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));
        assert!(matches!(
            success(check_zeroable_adt(&fx, with_nz, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));

        assert!(matches!(
            success(check_pod_adt(&fx, non_null, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        ));
        assert!(matches!(
            success(check_zeroable_adt(&fx, non_null, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));

        assert_eq!(
            success(check_pod_adt(&fx, with_cell, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::InteriorMutability { field: 0 }))
        );

        assert_eq!(
            success(check_pod_adt(&fx, with_ref, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        );
        assert_eq!(
            success(check_zeroable_adt(&fx, with_ref, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        );

        assert_eq!(
            success(check_pod_adt(&fx, with_ptr, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::PointerOrRef { field: 0 }))
        );
        assert!(success(check_zeroable_adt(&fx, with_ptr, TARGET64, alloc)).is_ok());

        assert_eq!(
            success(check_pod_adt(&fx, droppable, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::DropGlue { field: 0 }))
        );

        assert_eq!(
            success(check_pod_adt(&fx, non_ex, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::NonExhaustiveEnum))
        );

        assert!(success(check_pod_adt(&fx, nonzero_enum, TARGET64, alloc)).is_err());
        assert!(matches!(
            success(check_zeroable_adt(&fx, nonzero_enum, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
        ));

        assert!(matches!(
            success(check_pod_adt(&fx, deep_adt, TARGET64, alloc)),
            Err(PodCheckError::DepthLimitExceeded { .. })
        ));

        let mut body = crate::fixture::Bb::new();
        let root = body.bool();
        let mut cx = crate::InferCtx::new_in(alloc);
        let mut machine = success(Machine::new_in(
            body.view(ItemKey(42), root), Reads::new_in(&fx, alloc), &mut cx, crate::machine::Plant::None, alloc,
        ));
        assert_eq!(
            machine.check_marked_pod_zeroable_adt(fx.t.view(), cur_ty, deep_adt, Range::default()),
            Err(Stop::Error(CheckError::Limit(crate::error::Limit::Steps)))
        );
    }

    #[test]
    fn safe_transmute_requires_all_source_values_to_fit_the_destination() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let word = fx.u32();
        let a = success(fx.t.pattern(word, word, 32, &[(1, 3)]));
        let b = success(fx.t.pattern(word, word, 32, &[(4, 6)]));
        let wrapping = success(fx.t.pattern(byte, byte, 8, &[(254, 1), (10, 11)]));
        let middle = success(fx.t.pattern(byte, byte, 8, &[(10, 11)]));
        let ptr = fx.ty(PNode::Ptr(Mutbl::Not, byte));
        let wide = fx.usize();
        let refined_ptr = success(fx.t.pattern(ptr, wide, 64, &[(1, 3)]));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let view = fx.t.view();
        assert!(matches!(
            success(check_safe_transmute_call(&fx, view, refined_ptr, wide, TARGET64, alloc)),
            Err(PodCheckError::Pod(PodViolation::UnsizedOrOpaque { .. }))
        ));
        assert!(success(check_safe_transmute_call(&fx, view, a, a, TARGET64, alloc)).is_ok());
        assert!(matches!(
            success(check_safe_transmute_call(&fx, view, a, b, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch { .. }))
        ));
        assert!(success(check_safe_transmute_call(&fx, view, middle, wrapping, TARGET64, alloc)).is_ok());
        assert!(matches!(
            success(check_safe_transmute_call(&fx, view, wrapping, middle, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::InvalidBitPattern { .. }))
        ));
    }

    #[test]
    fn scalar_wrapper_start_one_cannot_prove_start_two_on_32_bit() {
        let mut fx = Fx::new();
        let word = fx.u32();
        let index = fx.usize();
        let one = fx.tuple_strukt("FromOne", 0, &[word]);
        let two = fx.tuple_strukt("FromTwo", 0, &[index]);
        // Both start(1) and start(2) arrive with the same two range bits.
        for adt in [one, two] {
            fx.set_attrs(adt, TypeAttrs(
                TypeAttrs::REPR_TRANSPARENT
                    | TypeAttrs::SCALAR_VALID_RANGE_RESTRICTED
                    | TypeAttrs::SCALAR_VALID_RANGE_NONZERO,
            ));
        }
        let src = fx.adt(one, &[]);
        let dst = fx.adt(two, &[]);
        let max = u128::from(u32::MAX);
        let nonzero = success(fx.t.pattern(word, word, 32, &[(1, max)]));
        let from_two = success(fx.t.pattern(index, index, 32, &[(2, max)]));
        let bounded = success(fx.t.pattern(index, index, 32, &[(1, max - 1)]));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let target = TargetLayout::new(PtrBytes::B4);
        let check = |a, b| success(check_safe_transmute_call(&fx, fx.t.view(), a, b, target, alloc));
        assert!(check(src, src).is_ok());
        assert!(check(src, index).is_ok());
        for (a, b) in [(src, dst), (nonzero, dst), (nonzero, from_two), (nonzero, bounded)] {
            assert_eq!(
                check(a, b),
                Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch { offset: 0, len: 4 }))
            );
        }
    }

    #[test]
    fn bit_packed_pairs_have_no_byte_layout_through_transparent_wrappers() -> Result<(), &'static str> {
        for (node, byte_count) in [
            (PNode::Uint(UintTy::bits(4).ok_or("invalid u4")?), 2),
            (PNode::Int(IntTy::bits(12).ok_or("invalid i12")?), 4),
            (PNode::Uint(UintTy::bits(24).ok_or("invalid u24")?), 8),
            (PNode::Int(IntTy::bits(48).ok_or("invalid i48")?), 16),
        ] {
            let mut fx = Fx::new();
            let field = fx.ty(node);
            let pair = fx.tuple_strukt("Pair", 0, &[field, field]);
            fx.set_attrs(pair, TypeAttrs(TypeAttrs::REPR_C));
            let pair_ty = fx.adt(pair, &[]);
            let param = fx.param(0);
            let wrapper = fx.tuple_strukt("W", 1, &[param]);
            fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
            let inner = fx.adt(wrapper, &[pair_ty]);
            let outer = fx.adt(wrapper, &[inner]);
            let byte = fx.u8();
            let bytes = fx.array(byte, byte_count);
            fx.finish();
            let alloc = blaze_own::testing::heap().alloc();
            assert_eq!(
                success(check_safe_transmute_call(&fx, fx.t.view(), outer, bytes, TARGET64, alloc)),
                Err(PodCheckError::Transmute(TransmuteViolation::UnsizedOrOpaque))
            );
            assert!(success(check_pod_adt(&fx, pair, TARGET64, alloc)).is_err());
            assert!(success(check_no_padding_adt(&fx, pair, TARGET64, alloc)).is_err());
            assert_eq!(success(success(check_zeroable_adt(&fx, pair, TARGET64, alloc))).layout(), None);
        }
        Ok(())
    }

    #[test]
    fn zeroable_uses_the_refined_integer_width_for_packed_fields() -> Result<(), &'static str> {
        for (node, lower) in [
            (PNode::Uint(UintTy::bits(12).ok_or("invalid u12")?), 0),
            // The canonical i12 range -1..=300 wraps at the twelve-bit boundary.
            (PNode::Int(IntTy::bits(12).ok_or("invalid i12")?), 0xfff),
        ] {
            let mut fx = Fx::new();
            let base = fx.ty(node);
            let includes_zero = success(fx.t.pattern(base, base, 12, &[(lower, 300)]));
            let excludes_zero = success(fx.t.pattern(base, base, 12, &[(1, 300)]));
            let valid = fx.tuple_strukt("Valid", 0, &[includes_zero]);
            let invalid = fx.tuple_strukt("Invalid", 0, &[excludes_zero]);
            for adt in [valid, invalid] {
                fx.set_attrs(adt, TypeAttrs(TypeAttrs::REPR_C));
            }
            fx.finish();
            let alloc = blaze_own::testing::heap().alloc();
            assert_eq!(success(success(check_zeroable_adt(&fx, valid, TARGET64, alloc))).layout(), None);
            assert!(matches!(
                success(check_zeroable_adt(&fx, invalid, TARGET64, alloc)),
                Err(PodCheckError::Pod(PodViolation::RestrictedBitPattern { field: 0, .. }))
            ));
        }
        Ok(())
    }

    #[test]
    fn default_repr_struct_with_nested_wrappers_is_zeroable_without_exact_layout() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let word = fx.u32();
        let param = fx.param(0);
        let wrapper = fx.tuple_strukt("W", 1, &[param]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
        let inner = fx.adt(wrapper, &[word]);
        let outer = fx.adt(wrapper, &[inner]);
        let adt = fx.tuple_strukt("S", 0, &[byte, outer, byte]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let proof = success(success(check_zeroable_adt(&fx, adt, TARGET64, alloc)));
        assert_eq!(proof.layout(), None);
    }

    #[test]
    fn tuple_permutations_must_preserve_byte_and_scalar_validity() {
        let byte = PNode::Uint(UintTy::U8);
        for (left, right, invariant) in [
            (PNode::Bool, byte, false),
            (PNode::Char, PNode::Uint(UintTy::U32), false),
            (byte, byte, true),
            (PNode::Bool, PNode::Bool, true),
        ] {
            let mut fx = Fx::new();
            let fields = [fx.ty(left), fx.ty(right)];
            let tuple = fx.tuple(&fields);
            let pair = fx.tuple_strukt("S", 0, &fields);
            fx.set_attrs(pair, TypeAttrs(TypeAttrs::REPR_C));
            let ordered = fx.adt(pair, &[]);
            let wrapper = fx.tuple_strukt("Wrapper", 0, &[tuple]);
            fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_TRANSPARENT));
            fx.finish();
            let alloc = blaze_own::testing::heap().alloc();
            for (src, dst) in [(tuple, ordered), (ordered, tuple)] {
                let result = success(check_safe_transmute_call(&fx, fx.t.view(), src, dst, TARGET64, alloc));
                if invariant {
                    assert_eq!(success(result).size(), 2);
                } else {
                    assert_eq!(result, Err(PodCheckError::Transmute(TransmuteViolation::UnsizedOrOpaque)));
                }
            }
            let proof = success(success(check_zeroable_adt(&fx, wrapper, TARGET64, alloc)));
            assert_eq!(proof.layout().is_some(), invariant);
        }
    }

    #[test]
    fn tuple_slots_with_equal_bytes_must_share_scalar_constraints() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let word = fx.u32();
        let nonzero = fx.t.pattern(word, word, 32, &[(1, u128::from(u32::MAX))])?;
        let fields = [nonzero, word];
        let tuple = fx.tuple(&fields);
        let pair = fx.tuple_strukt("Pair", 0, &fields);
        fx.set_attrs(pair, TypeAttrs(TypeAttrs::REPR_C));
        let ordered = fx.adt(pair, &[]);
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        for (src, dst) in [(ordered, tuple), (tuple, ordered)] {
            assert_eq!(
                check_safe_transmute_call(&fx, fx.t.view(), src, dst, TARGET64, alloc)?,
                Err(PodCheckError::Transmute(TransmuteViolation::UnsizedOrOpaque))
            );
        }
        Ok(())
    }

    #[test]
    fn tuple_reordering_precludes_exact_layout_but_preserves_zero_validity() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let index = fx.usize();
        let word = fx.u32();
        let reference = fx.r(Mutbl::Not, byte);
        let bytes12 = fx.array(byte, 12);
        let bytes8 = fx.array(byte, 8);
        let mixed = fx.tuple(&[byte, index, byte]);
        let pair = fx.tuple(&[word, word]);
        let invalid = fx.tuple(&[byte, index, reference]);
        let wrapper = fx.tuple_strukt("Mixed", 0, &[mixed]);
        let bad = fx.tuple_strukt("Invalid", 0, &[invalid]);
        fx.set_attrs(wrapper, TypeAttrs(TypeAttrs::REPR_C));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let view = fx.t.view();
        for target in [TargetLayout::new(PtrBytes::B4), TARGET64] {
            assert_eq!(
                success(check_safe_transmute_call(&fx, view, bytes12, mixed, target, alloc)),
                Err(PodCheckError::Transmute(TransmuteViolation::UnsizedOrOpaque))
            );
            let proof = success(success(check_safe_transmute_call(&fx, view, bytes8, pair, target, alloc)));
            assert_eq!(proof.size(), 8);
            assert!(success(check_pod_adt(&fx, wrapper, target, alloc)).is_err());
            assert!(success(check_no_padding_adt(&fx, wrapper, target, alloc)).is_err());
            assert_eq!(success(success(check_zeroable_adt(&fx, wrapper, target, alloc))).layout(), None);
            assert!(matches!(
                success(check_zeroable_adt(&fx, bad, target, alloc)),
                Err(PodCheckError::Pod(PodViolation::PointerOrRef { .. }))
            ));
        }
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
        let padded = fx.tuple_strukt("Padded", 0, &[u8_, u32_]);
        fx.set_attrs(padded, TypeAttrs(TypeAttrs::REPR_C));
        let padded_ty = fx.adt(padded, &[]);

        // The tag width is known but the three discriminant values are unavailable.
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
        let p_bool_u8 = success(success(check_safe_transmute_call(&fx, view, bool_, u8_, TARGET64, alloc)));
        assert_eq!(p_bool_u8.size(), 1);
        assert!(matches!(
            success(check_safe_transmute_call(&fx, view, u8_, bool_, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::InvalidBitPattern { offset: 0, .. }))
        ));

        let identity = success(success(check_safe_transmute_call(&fx, view, color_ty, color_ty, TARGET64, alloc)));
        assert_eq!(identity.size(), 1);
        // `Color -> u8` allowed; `u8 -> Color` refused!
        assert!(
            success(check_safe_transmute_call(&fx, view, color_ty, u8_, TARGET64, alloc))
                .is_ok()
        );
        assert!(matches!(
            success(check_safe_transmute_call(&fx, view, u8_, color_ty, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch { offset: 0, len: 1 }))
        ));

        // `NonZeroU32 (u32 is 1..=MAX) -> u32` allowed; `u32 -> NonZeroU32` refused!
        assert!(
            success(check_safe_transmute_call(&fx, view, nz_u32, u32_, TARGET64, alloc))
                .is_ok()
        );
        assert_eq!(
            success(check_safe_transmute_call(&fx, view, u32_, nz_u32, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::ScalarConstraintMismatch {
                offset: 0,
                len: 4,
            }))
        );

        // `[u8; 4] <-> u32` allowed both ways!
        let p_b4 = success(success(check_safe_transmute_call(&fx, view, bytes4, u32_, TARGET64, alloc)));
        assert_eq!(p_b4.size(), 4);
        assert!(!p_b4.is_ref_cast_aligned());
        let p_u32_b4 = success(success(check_safe_transmute_call(&fx, view, u32_, bytes4, TARGET64, alloc)));
        assert!(p_u32_b4.is_ref_cast_aligned());

        // A repr(C) struct has a known padding hole that may be written but never read.
        assert_eq!(
            success(check_safe_transmute_call(&fx, view, padded_ty, bytes8, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::PaddingLeak { offset: 1, len: 3 }))
        );
        assert!(
            success(check_safe_transmute_call(&fx, view, bytes8, padded_ty, TARGET64, alloc))
                .is_ok()
        );

        // Size mismatch `u16 -> u32` refused!
        assert_eq!(
            success(check_safe_transmute_call(&fx, view, u16_, u32_, TARGET64, alloc)),
            Err(PodCheckError::Transmute(TransmuteViolation::SizeMismatch {
                src_size: 2,
                dst_size: 4,
            }))
        );
    }

    #[test]
    fn repeated_enum_alignment_visits_share_the_variant_budget() {
        const VARIANTS: usize = 128;
        let mut fx = Fx::new();
        let payload = [fx.u8()];
        let names: [_; VARIANTS] = core::array::from_fn(|i| std::format!("V{i}"));
        let variants = names.each_ref().map(|name| {
            let fields: &[super::PTy] = if name == "V0" { &payload } else { &[] };
            (name.as_str(), fields)
        });
        let (adt, _) = fx.enum_("Many", 0, &variants);
        fx.set_attrs(adt, TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8)));
        let elem = fx.adt(adt, &[]);
        let single = fx.array(elem, 0);
        let repeated = fx.tuple(&[elem; super::MAX_WALK_STEPS / VARIANTS + 1]);
        let empty = fx.array(repeated, 0);
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let layout = |ty| success(layout_for_target(&fx, fx.t.view(), ty, TARGET64, alloc));
        assert!(layout(single).is_ok());
        assert!(matches!(
            layout(empty),
            Err(PodCheckError::StepLimitExceeded)
        ));
    }
}
