//! Unified pointer-provenance and alias analysis for `blaze-lir` (`Rule 30: one-concept-one-home`).
//!
//! Single canonical home for:
//! - [`BaseObj`] root-object classification (`SlotAddr`, immutable `DataAddr`, entry `Param` with
//!   `ParamFactsRec::NOALIAS`, or `Unknown`),
//! - [`may_alias_base_objs`] (used by [`super::memssa::AliasAnalysis`]),
//! - [`provably_noalias_bases`] and [`provably_noalias_bases_with_escape`] (replacing the
//!   duplicated helpers previously spread across `vectorize`, `memssa`, `amac`, `gemm`,
//!   `simd_idioms`, and `loopnest`), and
//! - [`decompose_slab_ptr`] + [`provably_noalias_loop_accesses`] /
//!   [`provably_noalias_loop_accesses_with_escape`], which prove `NoAlias` for disjoint columns
//!   sharing one `Soa` single-slab base pointer — both constant-offset ranges (`|off_a - off_b|
//!   >= access_extent`) and symbolic capacity-strided columns (`base + k1 * cap` vs
//!   `base + k2 * cap`) using dominating [`Op::Assume`] facts (`len <= cap`) and optional
//!   [`ValueInfo`] ranges.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, zero stored-allocator ADTs, bounded
//! iterative walks (Rule 18), deterministic (Rule 25).

use super::{
    decode::{IntMode::Narrow, const_i64},
    bce_hoist::{AssumeRel, assumes_prove_ule},
    dce::NONE,
    value_info::ValueInfo,
    at_u16, at_u32, to_idx,
};
use crate::{
    Block, Flags, IntCond, Op, Ty, View,
    func::{ParamFactsRec, RefId, RefKind, SigId, SlotId},
};

/// Maximum provenance-preserving hops walked when decomposing a pointer.
const MAX_PTR_HOPS: usize = 16;

/// Maximum depth when decomposing an integer offset expression (`Add`/`Mul`/`Shl`/`Zext`).
const MAX_OFFSET_DEPTH: usize = 6;

/// Maximum constant difference between two symbolic column offsets allowed in the wrap-freedom
/// bound (`1 GiB`).
const MAX_CONST_SPAN: i128 = 1i128 << 30;

/// Maximum positive multiplier accepted on a symbolic `Soa` column stride (`1 GiB`).
const MAX_SYM_COEFF: u64 = 1u64 << 30;

/// Canonical root memory object of a pointer SSA value (Rule 30, 74, 76).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BaseObj {
    /// Local stack allocation (`Op::SlotAddr`).
    Slot(SlotId),
    /// Immutable static / rodata / vtable (`Op::DataAddr` of `RefKind::Data` or `RefKind::Vtable`).
    /// Never written by any valid store, bulk memory op, or call.
    DataAddr(RefId),
    /// Function entry parameter pointer (`Op::Param` in entry block `0`).
    /// `is_noalias` is `true` when the entry parameter carries `ParamFactsRec::NOALIAS`.
    Param { index: u32, is_noalias: bool },
    /// Unknown, opaque, or potentially writable static pointer base.
    Unknown,
}

impl BaseObj {
    /// Returns `true` when this base object is immutable read-only data (`BaseObj::DataAddr`).
    #[inline]
    pub const fn is_immutable_data(self) -> bool {
        matches!(self, BaseObj::DataAddr(_))
    }

    /// Returns the local stack slot index (`u32`) if `self` is `BaseObj::Slot`, else `NONE`.
    #[inline]
    pub const fn slot_id(self) -> u32 {
        match self {
            BaseObj::Slot(id) => id.0,
            BaseObj::DataAddr(_) | BaseObj::Param { .. } | BaseObj::Unknown => NONE,
        }
    }
}

/// Returns the root SSA pointer, or `NONE` if the bounded walk cannot resolve it.
#[inline]
pub fn ptr_root(view: &View<'_>, ptr: u32) -> u32 {
    ptr_root_checked(view, ptr).unwrap_or(NONE)
}

fn ptr_root_checked(view: &View<'_>, mut ptr: u32) -> Option<u32> {
    for hops in 0..=MAX_PTR_HOPS {
        let pi = to_idx(ptr);
        if pi >= view.len() {
            return None;
        }
        let op = view.op(pi);
        let indirect = matches!(op, Op::PtrAdd | Op::PtrWithAddr);
        if !indirect && !matches!(op, Op::Freeze | Op::Bitcast | Op::AddrSpaceCast) {
            return Some(ptr);
        }
        if hops == MAX_PTR_HOPS {
            return None;
        }
        let data = *view.data.get(pi)?;
        ptr = if indirect {
            *view.extra.get(to_idx(data))?
        } else {
            data
        };
    }
    None
}

/// Classifies a resolved root SSA pointer value into its canonical [`BaseObj`].
pub fn base_obj_of_root(view: &View<'_>, root: u32) -> BaseObj {
    let ri = to_idx(root);
    if ri >= view.len() {
        return BaseObj::Unknown;
    }
    let op = view.op(ri);
    if op == Op::SlotAddr {
        BaseObj::Slot(SlotId(at_u32(view.data, ri)))
    } else if op == Op::DataAddr {
        let r = at_u32(view.data, ri);
        if view.refs.get(to_idx(r)).is_some_and(|rec| {
            matches!(RefKind::from_word(rec.kind), Some(RefKind::Data | RefKind::Vtable))
        }) {
            BaseObj::DataAddr(RefId(r))
        } else {
            BaseObj::Unknown
        }
    } else if op == Op::Param {
        if view.blocks() == 0 {
            return BaseObj::Unknown;
        }
        // Verification requires block zero to start at instruction zero and its
        // Param prefix to match the signature. Use that stored count directly.
        let sig = view.sig(SigId(view.head.sig));
        let Some(param) = sig.params.get(ri) else {
            return BaseObj::Unknown;
        };
        let is_noalias = view
            .facts(param)
            .is_some_and(|f| (f.bits & ParamFactsRec::NOALIAS) != 0);
        BaseObj::Param { index: root, is_noalias }
    } else {
        BaseObj::Unknown
    }
}

/// Traces `ptr` to its root SSA value and classifies it as a [`BaseObj`].
#[inline]
pub fn base_obj_of(view: &View<'_>, ptr: u32) -> BaseObj {
    base_obj_of_root(view, ptr_root(view, ptr))
}

/// Returns `true` if memory accesses rooted at [`BaseObj`] `a` and `b` may alias, or `false`
/// when they are **provably disjoint** (canonical relation used by `memssa::AliasAnalysis`).
///
/// Disjointness proofs:
/// - Immutable data cannot overlap a stack slot or an exclusive parameter. An ordinary
///   parameter or unknown pointer can read the very same immutable bytes.
/// - `BaseObj::Slot(s1)` vs `BaseObj::Slot(s2)` with `s1 != s2` -> `false`.
/// - Non-escaping `BaseObj::Slot(s)` vs `Param` -> `false`.
/// - Distinct `BaseObj::Param`s (`p1 != p2`) when at least one carries `ParamFactsRec::NOALIAS`
///   -> `false`.
#[inline]
pub fn may_alias_base_objs(
    a: BaseObj,
    b: BaseObj,
    is_slot_non_escaping: impl Fn(u32) -> bool,
) -> bool {
    match (a, b) {
        (BaseObj::DataAddr(_), BaseObj::DataAddr(_) | BaseObj::Unknown)
        | (BaseObj::Unknown, BaseObj::DataAddr(_)) => true,
        (BaseObj::DataAddr(_), BaseObj::Param { is_noalias, .. })
        | (BaseObj::Param { is_noalias, .. }, BaseObj::DataAddr(_)) => !is_noalias,
        (BaseObj::DataAddr(_), BaseObj::Slot(_)) | (BaseObj::Slot(_), BaseObj::DataAddr(_)) => false,
        (BaseObj::Slot(s1), BaseObj::Slot(s2)) => s1 == s2,
        // A local select can derive from a slot without escaping it.
        (BaseObj::Slot(_), BaseObj::Unknown) | (BaseObj::Unknown, BaseObj::Slot(_)) => true,
        (BaseObj::Slot(s), BaseObj::Param { .. })
        | (BaseObj::Param { .. }, BaseObj::Slot(s)) => {
            !is_slot_non_escaping(s.0)
        }
        (
            BaseObj::Param { index: p1, is_noalias: n1 },
            BaseObj::Param { index: p2, is_noalias: n2 },
        ) => p1 == p2 || (!n1 && !n2),
        (BaseObj::Param { .. }, BaseObj::Unknown)
        | (BaseObj::Unknown, BaseObj::Param { .. })
        | (BaseObj::Unknown, BaseObj::Unknown) => true,
    }
}

/// Returns `true` when pointer roots `a` and `b` are provably non-aliasing distinct objects
/// without requiring function-wide escape analysis:
/// - distinct local stack slots (`Op::SlotAddr`),
/// - a local stack slot (`Op::SlotAddr`) and an entry-block parameter (`Op::Param`) or static
///   data (`Op::DataAddr`) — an entry parameter's SSA pointer value existed before the local
///   stack frame was allocated and therefore cannot point into a local stack slot,
/// - distinct entry-block parameters where at least one carries `ParamFactsRec::NOALIAS`,
/// - an entry-block parameter carrying `ParamFactsRec::NOALIAS` and any `Op::DataAddr`, or
/// - immutable `Op::DataAddr` against a distinct immutable reference.
pub fn provably_noalias_bases(view: &View<'_>, a: u32, b: u32) -> bool {
    provably_noalias_bases_with_escape(view, a, b, |_| false)
}

/// Like [`provably_noalias_bases`], plus uses `is_slot_non_escaping(slot_id)` to prove a
/// non-escaping local stack slot disjoint from an `Unknown` (e.g. loaded) pointer root.
pub fn provably_noalias_bases_with_escape(
    view: &View<'_>,
    a: u32,
    b: u32,
    is_slot_non_escaping: impl Fn(u32) -> bool,
) -> bool {
    let Some(ra) = ptr_root_checked(view, a) else { return false };
    let Some(rb) = ptr_root_checked(view, b) else { return false };
    if ra == rb {
        return false;
    }
    // An invalid data reference would otherwise classify as Unknown and be
    // declared disjoint from a valid immutable reference.
    for root in [to_idx(ra), to_idx(rb)] {
        if view.op(root) == Op::DataAddr && to_idx(at_u32(view.data, root)) >= view.refs.len() {
            return false;
        }
    }
    // Local SSA operations (including selects and block parameters) can
    // forward a slot address without escaping it.
    let disjoint_from_slot = |slot: SlotId, root: u32| {
        let op = view.op(to_idx(root));
        op == Op::DataAddr
            || (matches!(
                op,
                Op::Load | Op::AtomicLoad | Op::Call | Op::CallIndirect | Op::Invoke
                    | Op::InvokeIndirect | Op::FromExposed | Op::FuncAddr | Op::TlsAddr
                    | Op::DynAlloca
            ) && is_slot_non_escaping(slot.0))
    };
    let oa = base_obj_of_root(view, ra);
    let ob = base_obj_of_root(view, rb);
    match (oa, ob) {
        (BaseObj::DataAddr(d1), BaseObj::DataAddr(d2)) => {
            d1 != d2 && view.refs.get(to_idx(d1.0)).zip(view.refs.get(to_idx(d2.0)))
                .is_some_and(|(a, b)| a != b)
        }
        (data @ BaseObj::DataAddr(_), other) | (other, data @ BaseObj::DataAddr(_)) => {
            !may_alias_base_objs(data, other, |_| false)
        }
        (BaseObj::Slot(s1), BaseObj::Slot(s2)) => s1 != s2,
        // Entry `Op::Param` SSA pointer existed before this frame's local stack slot was created.
        (BaseObj::Slot(_), BaseObj::Param { .. }) | (BaseObj::Param { .. }, BaseObj::Slot(_)) => {
            true
        }
        (
            BaseObj::Param { index: p1, is_noalias: n1 },
            BaseObj::Param { index: p2, is_noalias: n2 },
        ) => p1 != p2 && (n1 || n2),
        (BaseObj::Slot(s), BaseObj::Unknown) => disjoint_from_slot(s, rb),
        (BaseObj::Unknown, BaseObj::Slot(s)) => disjoint_from_slot(s, ra),
        (BaseObj::Param { is_noalias: true, .. }, BaseObj::Unknown) => {
            let bi = to_idx(rb);
            bi < view.len() && view.op(bi) == Op::DataAddr
        }
        (BaseObj::Unknown, BaseObj::Param { is_noalias: true, .. }) => {
            let ai = to_idx(ra);
            ai < view.len() && view.op(ai) == Op::DataAddr
        }
        (BaseObj::Param { is_noalias: false, .. }, BaseObj::Unknown)
        | (BaseObj::Unknown, BaseObj::Param { is_noalias: false, .. })
        | (BaseObj::Unknown, BaseObj::Unknown) => false,
    }
}

// ---------------------------------------------------------------------------
// Single-slab SoA pointer decomposition & range disjointness prover
// ---------------------------------------------------------------------------

/// Decomposed single-slab pointer expression `root + const_off + sym_coeff * sym_var`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlabPtr {
    /// Root SSA pointer value after peeling `PtrAdd`/`Freeze`/`Bitcast`.
    pub root: u32,
    /// Constant byte offset from `root`.
    pub const_off: i64,
    /// Optional symbolic capacity/stride variable (e.g. `Soa` slab `cap`).
    pub sym_var: Option<u32>,
    /// Positive byte multiplier on `sym_var` (`0` when `sym_var.is_none()`).
    pub sym_coeff: u64,
    /// `true` when every `PtrAdd` step along the chain was decomposed into `const_off + sym_coeff
    /// * sym_var` with no opaque dynamic offset or integer overflow.
    pub exact: bool,
    /// Each symbolic step has an inbounds or unsigned no-wrap pointer promise
    /// and unsigned scaling does not wrap. Separate steps may still overflow
    /// when summed, and individual signed pointer deltas can be negative.
    pub sym_nowrap: bool,
}

/// Affine integer offset term `const_off + sym_coeff * sym_var`.
#[derive(Clone, Copy, Debug)]
struct OffsetTerm {
    const_off: i64,
    sym_var: Option<u32>,
    sym_coeff: u64,
    arith_nowrap: bool,
}

/// Peels a single `Op::Zext` widening hop to expose a narrower integer source (for matching
/// `i32`/`u32` bounds against `Zext(bound)` and checking `<= 32`-bit non-overflow).
#[inline]
fn unwrap_zext(view: &View<'_>, v: u32) -> u32 {
    let vi = to_idx(v);
    if vi < view.len() && view.op(vi) == Op::Zext {
        at_u32(view.data, vi)
    } else {
        v
    }
}

/// Returns `true` if `v` is provably in `0..=u32::MAX` (an `<= 32`-bit scalar integer or `Zext`
/// from one).
#[inline]
pub(super) fn is_narrow_u32(view: &View<'_>, v: u32) -> bool {
    let vi = to_idx(v);
    if vi >= view.len() {
        return false;
    }
    let ty = Ty(at_u16(view.tys, vi));
    if ty.is_scalar() && ty.is_int() && ty.bits(view.head.ptr_bits) <= 32 {
        return true;
    }
    if view.op(vi) == Op::Zext {
        let src = to_idx(at_u32(view.data, vi));
        if src < view.len() {
            let sty = Ty(at_u16(view.tys, src));
            return sty.is_scalar() && sty.is_int() && sty.bits(view.head.ptr_bits) <= 32;
        }
    }
    false
}

/// Returns `true` if `a` and `b` denote the same integer value (identical SSA value, equal
/// integer constant, or identical up to `Op::Zext`).
#[inline]
fn same_sym_var(view: &View<'_>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let ua = unwrap_zext(view, a);
    let ub = unwrap_zext(view, b);
    if ua == ub {
        return true;
    }
    match (Narrow.const_u64(view, to_idx(a)), Narrow.const_u64(view, to_idx(b))) {
        (Some(ca), Some(cb)) => ca == cb,
        (None, _) | (_, None) => false,
    }
}

fn decompose_offset_term(view: &View<'_>, val: u32, depth: usize) -> Option<OffsetTerm> {
    let vi = to_idx(val);
    if vi >= view.len() {
        return None;
    }
    if let Some(c) = const_i64(view, vi) {
        return Some(OffsetTerm {
            const_off: c,
            sym_var: None,
            sym_coeff: 0,
            arith_nowrap: true,
        });
    }
    // A narrow PtrAdd operand is sign-extended. A Zext, in contrast, takes the
    // *result* of narrow arithmetic as unsigned, even when that arithmetic wrapped.
    if Ty(at_u16(view.tys, vi)) != Ty::I64 {
        return None;
    }
    if depth >= MAX_OFFSET_DEPTH {
        return Some(OffsetTerm {
            const_off: 0,
            sym_var: Some(val),
            sym_coeff: 1,
            arith_nowrap: true,
        });
    }
    let flags = view.flags(vi);
    let op = view.op(vi);
    if op == Op::Zext {
        let src = at_u32(view.data, vi);
        Some(OffsetTerm {
            const_off: 0,
            sym_var: Some(src),
            sym_coeff: 1,
            arith_nowrap: true,
        })
    } else if matches!(op, Op::Shl | Op::Mul) {
        let at = to_idx(at_u32(view.data, vi));
        let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
        let (base_v, mult) = if op == Op::Shl {
            let k = Narrow.const_u64(view, to_idx(rhs)).filter(|&k| k < 31)?;
            (lhs, 1u64 << k)
        } else if let Some(c) =
            Narrow.const_u64(view, to_idx(rhs)).filter(|&c| c > 0 && c <= MAX_SYM_COEFF)
        {
            (lhs, c)
        } else if let Some(c) =
            Narrow.const_u64(view, to_idx(lhs)).filter(|&c| c > 0 && c <= MAX_SYM_COEFF)
        {
            (rhs, c)
        } else {
            return Some(OffsetTerm {
                const_off: 0,
                sym_var: Some(val),
                sym_coeff: 1,
                arith_nowrap: true,
            });
        };
        let inner = decompose_offset_term(view, base_v, depth + 1)?;
        let new_const = inner.const_off.checked_mul(i64::try_from(mult).ok()?)?;
        let new_coeff = inner.sym_coeff.checked_mul(mult)?;
        if new_coeff > MAX_SYM_COEFF {
            return None;
        }
        let op_nowrap = mult == 1
            || flags.contains(Flags::NUW)
            || (inner.sym_var.is_some_and(|sv| is_narrow_u32(view, sv)) && inner.const_off == 0);
        Some(OffsetTerm {
            const_off: new_const,
            sym_var: inner.sym_var,
            sym_coeff: new_coeff,
            arith_nowrap: inner.arith_nowrap && op_nowrap,
        })
    } else if op == Op::Add {
        let at = to_idx(at_u32(view.data, vi));
        let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
        let t1 = decompose_offset_term(view, lhs, depth + 1)?;
        let t2 = decompose_offset_term(view, rhs, depth + 1)?;
        let new_const = t1.const_off.checked_add(t2.const_off)?;
        let op_nowrap = flags.contains(Flags::NUW);
        match (t1.sym_var, t2.sym_var) {
            (None, None) => Some(OffsetTerm {
                const_off: new_const,
                sym_var: None,
                sym_coeff: 0,
                arith_nowrap: true,
            }),
            (Some(v), None) => Some(OffsetTerm {
                const_off: new_const,
                sym_var: Some(v),
                sym_coeff: t1.sym_coeff,
                arith_nowrap: t1.arith_nowrap && (t2.const_off == 0 || op_nowrap),
            }),
            (None, Some(v)) => Some(OffsetTerm {
                const_off: new_const,
                sym_var: Some(v),
                sym_coeff: t2.sym_coeff,
                arith_nowrap: t2.arith_nowrap && (t1.const_off == 0 || op_nowrap),
            }),
            (Some(v1), Some(v2)) if same_sym_var(view, v1, v2) => {
                let new_coeff = t1.sym_coeff.checked_add(t2.sym_coeff)?;
                if new_coeff > MAX_SYM_COEFF {
                    return None;
                }
                let narrow_ok = is_narrow_u32(view, v1) && new_const == 0;
                Some(OffsetTerm {
                    const_off: new_const,
                    sym_var: Some(v1),
                    sym_coeff: new_coeff,
                    arith_nowrap: t1.arith_nowrap && t2.arith_nowrap && (op_nowrap || narrow_ok),
                })
            }
            (Some(_), Some(_)) => None,
        }
    } else {
        Some(OffsetTerm {
            const_off: 0,
            sym_var: Some(val),
            sym_coeff: 1,
            arith_nowrap: true,
        })
    }
}

/// Decomposes a pointer `ptr` (plus constant byte offset `extra_const_off`) through up to
/// [`MAX_PTR_HOPS`] `Op::PtrAdd`/`Op::Freeze`/`Op::Bitcast` hops into `root + const_off +
/// sym_coeff * sym_var`.
pub fn decompose_slab_ptr(view: &View<'_>, ptr: u32, extra_const_off: i64) -> SlabPtr {
    let mut cur = ptr;
    let mut const_off = extra_const_off;
    let mut sym_var: Option<u32> = None;
    let mut sym_coeff: u64 = 0;
    let mut exact = true;
    let mut sym_nowrap = true;

    for _ in 0..MAX_PTR_HOPS {
        let pi = to_idx(cur);
        if pi >= view.len() {
            break;
        }
        let op = view.op(pi);
        if matches!(op, Op::Freeze | Op::Bitcast) {
            cur = at_u32(view.data, pi);
        } else if op == Op::PtrAdd {
            let at = to_idx(at_u32(view.data, pi));
            let base = at_u32(view.extra, at);
            let by = at_u32(view.extra, at + 1);
            let ptr_flags = view.flags(pi);
            let step_ptr_nowrap =
                ptr_flags.contains(Flags::INBOUNDS) || ptr_flags.contains(Flags::NUW);
            if exact {
                if let Some(term) = decompose_offset_term(view, by, 0) {
                    if let Some(next_const) = const_off.checked_add(term.const_off) {
                        match (sym_var, term.sym_var) {
                            (_, None) => {
                                const_off = next_const;
                            }
                            (None, Some(v)) => {
                                const_off = next_const;
                                sym_var = Some(v);
                                sym_coeff = term.sym_coeff;
                                sym_nowrap &= step_ptr_nowrap && term.arith_nowrap;
                            }
                            (Some(v1), Some(v2)) if same_sym_var(view, v1, v2) => {
                                if let Some(next_coeff) = sym_coeff
                                    .checked_add(term.sym_coeff)
                                    .filter(|&c| c <= MAX_SYM_COEFF)
                                {
                                    const_off = next_const;
                                    sym_coeff = next_coeff;
                                    sym_nowrap &= step_ptr_nowrap && term.arith_nowrap;
                                } else {
                                    exact = false;
                                }
                            }
                            (Some(_), Some(_)) => {
                                exact = false;
                            }
                        }
                    } else {
                        exact = false;
                    }
                } else {
                    exact = false;
                }
            }
            cur = base;
        } else {
            break;
        }
    }

    let ri = to_idx(cur);
    if ri >= view.len()
        || matches!(
            view.op(ri),
            Op::PtrAdd | Op::PtrWithAddr | Op::Freeze | Op::Bitcast | Op::AddrSpaceCast
        )
    {
        exact = false;
    }
    SlabPtr {
        root: cur,
        const_off,
        sym_var,
        sym_coeff,
        exact,
        sym_nowrap,
    }
}

/// Iteration-space bounds for a counted loop `iv in [iv_init, bound)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoopExtent {
    /// Loop start index SSA value (`NONE` if unknown).
    pub iv_init: u32,
    /// Loop exclusive upper bound SSA value (`NONE` if unknown).
    pub bound: u32,
    /// `true` if the loop exit comparison is signed (`Slt`/`Sgt`); `false` for unsigned.
    pub is_signed: bool,
}

/// One unit-stride loop memory access `base + (row_idx_off + iv) * elem_bytes + const_off`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoopMemAccess {
    /// Loop-invariant base pointer SSA value.
    pub base: u32,
    /// Optional loop-invariant element-index offset (e.g. `r * cols` after 2D interchange).
    pub row_idx_off: Option<u32>,
    /// Constant byte offset added to the element address.
    pub const_off: i64,
    /// Element byte stride (`1, 2, 4, 8, ...`).
    pub elem_bytes: u64,
    /// `true` if the in-loop `Op::PtrAdd` computing this access carries `Flags::INBOUNDS`.
    pub inner_inbounds: bool,
}

/// Returns `true` if dominating `Op::Assume`s prove `0 <=s val` (signed non-negative).
fn assumes_prove_nonneg_signed(view: &View<'_>, assumes: &[AssumeRel], val: u32) -> bool {
    if let Some(c) = const_i64(view, to_idx(val)) {
        return c >= 0;
    }
    for &f in assumes {
        // `0 <=s val` or `0 <s val`
        if const_i64(view, to_idx(f.a)).is_some_and(|c| c >= 0)
            && f.b == val
            && matches!(f.cond, IntCond::Sle | IntCond::Slt | IntCond::Eq)
        {
            return true;
        }
        // `val >=s 0` or `val >s 0`
        if f.a == val
            && const_i64(view, to_idx(f.b)).is_some_and(|c| c >= 0)
            && matches!(f.cond, IntCond::Sge | IntCond::Sgt | IntCond::Eq)
        {
            return true;
        }
    }
    false
}

/// Returns `true` if `lhs <=u rhs` is proven by equality (modulo `Zext`), direct `Op::Assume`,
/// 1-hop transitive `Op::Assume` (`lhs <=u mid <=u rhs`), or non-negative signed `Op::Assume`.
fn proves_ule(view: &View<'_>, assumes: &[AssumeRel], lhs: u32, rhs: u32) -> bool {
    if lhs == NONE || rhs == NONE {
        return false;
    }
    if same_sym_var(view, lhs, rhs) {
        return true;
    }
    if let (Some(cl), Some(cr)) = (Narrow.const_u64(view, to_idx(lhs)), Narrow.const_u64(view, to_idx(rhs))) {
        return cl <= cr;
    }
    if assumes_prove_ule_direct(view, assumes, lhs, rhs) {
        return true;
    }
    // 1-hop transitivity: `lhs <=u mid` AND `mid <=u rhs` (e.g. `bound <= len && len <= cap`).
    for &f in assumes {
        let mid_opt = if same_sym_var(view, f.a, lhs)
            && matches!(f.cond, IntCond::Ult | IntCond::Ule | IntCond::Eq)
        {
            Some(f.b)
        } else if same_sym_var(view, f.b, lhs)
            && matches!(f.cond, IntCond::Ugt | IntCond::Uge | IntCond::Eq)
        {
            Some(f.a)
        } else {
            None
        };
        if mid_opt.is_some_and(|mid| {
            same_sym_var(view, mid, rhs) || assumes_prove_ule_direct(view, assumes, mid, rhs)
        }) {
            return true;
        }
    }
    false
}

fn assumes_prove_ule_direct(view: &View<'_>, assumes: &[AssumeRel], lhs: u32, rhs: u32) -> bool {
    if assumes_prove_ule(view, assumes, lhs, rhs) {
        return true;
    }
    let ul = unwrap_zext(view, lhs);
    let ur = unwrap_zext(view, rhs);
    if (ul != lhs || ur != rhs) && assumes_prove_ule(view, assumes, ul, ur) {
        return true;
    }
    for &f in assumes {
        if same_sym_var(view, f.a, lhs) && same_sym_var(view, f.b, rhs) {
            if matches!(f.cond, IntCond::Ult | IntCond::Ule | IntCond::Eq) {
                return true;
            }
            if matches!(f.cond, IntCond::Slt | IntCond::Sle)
                && assumes_prove_nonneg_signed(view, assumes, f.a)
            {
                return true;
            }
        }
        if same_sym_var(view, f.a, rhs) && same_sym_var(view, f.b, lhs) {
            if matches!(f.cond, IntCond::Ugt | IntCond::Uge | IntCond::Eq) {
                return true;
            }
            if matches!(f.cond, IntCond::Sgt | IntCond::Sge)
                && assumes_prove_nonneg_signed(view, assumes, f.b)
            {
                return true;
            }
        }
    }
    false
}

/// Returns a provable unsigned upper bound `hi` (`val <=u hi`) from constants, `Zext` of a
/// narrow integer, dominating `Op::Assume`s, or [`ValueInfo`] ranges.
fn proven_u64_upper_bound(
    view: &View<'_>,
    val: u32,
    assumes: &[AssumeRel],
    value_info: Option<&ValueInfo<'_>>,
    block: Block,
) -> Option<u64> {
    if val == NONE {
        return None;
    }
    let vi = to_idx(val);
    if vi >= view.len() {
        return None;
    }
    let mut best: Option<u64> = Narrow.const_u64(view, vi);
    let mut tighten = |cand: u64| {
        best = Some(match best {
            Some(prev) => prev.min(cand),
            None => cand,
        });
    };

    // Narrow integer (`<= 32`-bit scalar or `Zext` from one) has a tight static ceiling.
    let inner = unwrap_zext(view, val);
    let ii = to_idx(inner);
    if ii < view.len() {
        let ty = Ty(at_u16(view.tys, ii));
        if ty.is_scalar() && ty.is_int() {
            let bits = ty.bits(view.head.ptr_bits);
            if bits > 0 && bits <= 32 {
                tighten((1u64 << bits) - 1);
            }
        }
    }

    if let Some(info) = value_info {
        let r = info.range(block, vi);
        if let Ok(hi) = u64::try_from(r.hi) {
            tighten(hi);
        }
    }

    for &f in assumes {
        if same_sym_var(view, f.a, val) {
            if let Some(c) = Narrow.const_u64(view, to_idx(f.b)) {
                let signed = i64::from_ne_bytes(c.to_ne_bytes());
                match f.cond {
                    IntCond::Ule | IntCond::Eq => tighten(c),
                    IntCond::Ult if c > 0 => tighten(c - 1),
                    IntCond::Sle if signed >= 0 && assumes_prove_nonneg_signed(view, assumes, f.a) => {
                        tighten(c)
                    }
                    IntCond::Slt if signed > 0 && assumes_prove_nonneg_signed(view, assumes, f.a) => {
                        tighten(c - 1)
                    }
                    IntCond::Ne | IntCond::Ult | IntCond::Ugt | IntCond::Uge
                    | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {}
                }
            }
        } else if same_sym_var(view, f.b, val) {
            if let Some(c) = Narrow.const_u64(view, to_idx(f.a)) {
                let signed = i64::from_ne_bytes(c.to_ne_bytes());
                match f.cond {
                    IntCond::Uge | IntCond::Eq => tighten(c),
                    IntCond::Ugt if c > 0 => tighten(c - 1),
                    IntCond::Sge if signed >= 0 && assumes_prove_nonneg_signed(view, assumes, f.b) => {
                        tighten(c)
                    }
                    IntCond::Sgt if signed > 0 && assumes_prove_nonneg_signed(view, assumes, f.b) => {
                        tighten(c - 1)
                    }
                    IntCond::Ne | IntCond::Ult | IntCond::Ule | IntCond::Ugt
                    | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {}
                }
            }
        }
    }

    best
}

/// Returns `true` when two unit-stride loop accesses `a` and `b` are provably non-aliasing
/// across the entire loop iteration space `[extent.iv_init, extent.bound)`.
///
/// Proves `NoAlias` via:
/// 1. Distinct root objects ([`provably_noalias_bases`]).
/// 2. Same-root constant-offset disjoint ranges (`|off_a - off_b| >= access_extent`) when
///    `extent.bound` has a proven upper bound (constant, `Op::Assume`, or `ValueInfo`).
/// 3. Same-root `Soa` single-slab symbolic columns (`base + k1 * cap` vs `base + k2 * cap` with
///    `k1 + elem_1 <= k2`, `const_1 <= const_2`, `bound <=u cap` proven by equality or dominating
///    `Op::Assume`, and wrap-freedom proven by a `cap` upper bound).
pub fn provably_noalias_loop_accesses(
    view: &View<'_>,
    a: LoopMemAccess,
    b: LoopMemAccess,
    extent: LoopExtent,
    assumes: &[AssumeRel],
    value_info: Option<&ValueInfo<'_>>,
    block: Block,
) -> bool {
    provably_noalias_loop_accesses_with_escape(
        view,
        a,
        b,
        extent,
        assumes,
        value_info,
        block,
        |_| false,
    )
}

/// Like [`provably_noalias_loop_accesses`], plus uses `is_slot_non_escaping(slot_id)` for
/// non-escaping local stack slots against unknown pointer roots.
pub fn provably_noalias_loop_accesses_with_escape(
    view: &View<'_>,
    a: LoopMemAccess,
    b: LoopMemAccess,
    extent: LoopExtent,
    assumes: &[AssumeRel],
    value_info: Option<&ValueInfo<'_>>,
    block: Block,
    is_slot_non_escaping: impl Fn(u32) -> bool,
) -> bool {
    if provably_noalias_bases_with_escape(view, a.base, b.base, is_slot_non_escaping) {
        return true;
    }

    // Same-root disjointness requires identical loop-invariant `row_idx_off` shift (or none).
    if a.row_idx_off != b.row_idx_off {
        return false;
    }
    if a.row_idx_off.is_some() && a.elem_bytes != b.elem_bytes {
        return false;
    }
    // Column arithmetic below assumes a 64-bit address space and scalar byte
    // strides small enough that even u64::MAX iterations fit in i128.
    if view.head.ptr_bits != 64 || !(1..=MAX_SYM_COEFF).contains(&a.elem_bytes)
        || !(1..=MAX_SYM_COEFF).contains(&b.elem_bytes)
    {
        return false;
    }

    let pa = decompose_slab_ptr(view, a.base, a.const_off);
    let pb = decompose_slab_ptr(view, b.base, b.const_off);
    if !pa.exact || !pb.exact || pa.root != pb.root {
        return false;
    }

    // Ensure non-negative start for signed loops.
    if extent.is_signed
        && (extent.iv_init == NONE || !assumes_prove_nonneg_signed(view, assumes, extent.iv_init))
    {
        return false;
    }

    // Case 1: Both offsets are purely constant relative to `pa.root` (`sym_var == None`).
    if pa.sym_var.is_none() && pb.sym_var.is_none() {
        let Some(hi_i) = proven_u64_upper_bound(view, extent.bound, assumes, value_info, block)
        else {
            return false;
        };
        let lo_i = if extent.iv_init == NONE {
            0u64
        } else if let Some(c) = Narrow.const_u64(view, to_idx(extent.iv_init)) {
            if extent.is_signed && i64::from_ne_bytes(c.to_ne_bytes()) < 0 {
                return false;
            }
            c
        } else {
            0u64
        };
        if lo_i > hi_i {
            // Empty loop executes zero iterations.
            return true;
        }
        let a_start = i128::from(pa.const_off) + i128::from(lo_i) * i128::from(a.elem_bytes);
        let a_end = i128::from(pa.const_off) + i128::from(hi_i) * i128::from(a.elem_bytes);
        let b_start = i128::from(pb.const_off) + i128::from(lo_i) * i128::from(b.elem_bytes);
        let b_end = i128::from(pb.const_off) + i128::from(hi_i) * i128::from(b.elem_bytes);
        let min_s = a_start.min(b_start);
        let max_e = a_end.max(b_end);
        if max_e - min_s > i128::from(i64::MAX) {
            return false;
        }
        return a_end <= b_start || b_end <= a_start;
    }

    // Case 2: Symbolic `Soa` single-slab columns (`root + coeff_a * cap + const_a` vs
    // `root + coeff_b * cap + const_b`).
    let cap = match (pa.sym_var, pb.sym_var) {
        (Some(va), Some(vb)) if same_sym_var(view, va, vb) => va,
        (Some(va), None) => va,
        (None, Some(vb)) => vb,
        (Some(_), Some(_)) | (None, None) => return false,
    };
    if pa.sym_coeff == pb.sym_coeff {
        // Same symbolic column (`k1 == k2`): falls back to constant-offset disjointness only if
        // `bound` has a proven constant upper bound.
        let Some(hi_i) = proven_u64_upper_bound(view, extent.bound, assumes, value_info, block)
        else {
            return false;
        };
        let lo_i = if extent.iv_init == NONE {
            0u64
        } else if let Some(c) = Narrow.const_u64(view, to_idx(extent.iv_init)) {
            c
        } else {
            0u64
        };
        if lo_i > hi_i {
            return true;
        }
        let a_start = i128::from(pa.const_off) + i128::from(lo_i) * i128::from(a.elem_bytes);
        let a_end = i128::from(pa.const_off) + i128::from(hi_i) * i128::from(a.elem_bytes);
        let b_start = i128::from(pb.const_off) + i128::from(lo_i) * i128::from(b.elem_bytes);
        let b_end = i128::from(pb.const_off) + i128::from(hi_i) * i128::from(b.elem_bytes);
        let min_s = a_start.min(b_start);
        let max_e = a_end.max(b_end);
        if max_e - min_s > i128::from(i64::MAX) {
            return false;
        }
        return a_end <= b_start || b_end <= a_start;
    }

    // Order columns so `lo_p.sym_coeff < hi_p.sym_coeff`.
    let (lo_p, lo_acc, hi_p, hi_acc) = if pa.sym_coeff < pb.sym_coeff {
        (pa, a, pb, b)
    } else {
        (pb, b, pa, a)
    };

    // Column geometry: `[lo_coeff * cap + lo_const, (lo_coeff + lo_elem) * cap + lo_const)`
    // must end at or before `hi_coeff * cap + hi_const`.
    let Some(lo_end_coeff) = lo_p.sym_coeff.checked_add(lo_acc.elem_bytes) else {
        return false;
    };
    if lo_end_coeff > hi_p.sym_coeff {
        return false;
    }
    if lo_p.const_off > hi_p.const_off {
        return false;
    }
    let const_span = i128::from(hi_p.const_off) - i128::from(lo_p.const_off);
    if const_span < 0 || const_span > MAX_CONST_SPAN {
        return false;
    }

    // Iteration bound proof: `0 <= iv_init <= i < bound <=u cap`.
    if !proves_ule(view, assumes, extent.bound, cap) {
        return false;
    }

    // Wrap-freedom proof (sound against 64-bit modular overflow of `coeff * cap`):
    // NUW allows cap*4 == 2^64-4. PtrAdd interprets that as -4, which can
    // still be INBOUNDS at an interior pointer and overlap the first column.
    let Some(max_total_coeff) = hi_p.sym_coeff.checked_add(hi_acc.elem_bytes) else {
        return false;
    };
    proven_u64_upper_bound(view, cap, assumes, value_info, block)
        .is_some_and(|cap_max| {
            u128::from(max_total_coeff)
                .checked_mul(u128::from(cap_max))
                .and_then(|bytes| bytes.checked_add(const_span.unsigned_abs()))
                .is_some_and(|total| total <= u128::from(i64::MAX.unsigned_abs()))
        })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        BaseObj, Block, Flags, IntCond, LoopExtent, LoopMemAccess, MAX_PTR_HOPS, NONE, Op, ParamFactsRec,
        RefId, RefKind, Ty, View, decompose_slab_ptr, may_alias_base_objs, provably_noalias_bases,
        provably_noalias_bases_with_escape, provably_noalias_loop_accesses, ptr_root, to_idx,
    };
    use crate::{
        tests::must_ok_msg,
        BlockKind, Func,
        body::{Bodies, BodyId},
        builder::{Builder, Facts, Full, MemAttrs, Param, Variadic},
        cfg::CfgAnalysis,
        eval::{Outcome, Val, run_calls_in},
        func::{Conv, SlotKind},
        legalize::{QuadRoutines, SoftFloat, legalize},
        simplify::{
            auto_vectorize_loops,
            bce_hoist::collect_dominating_assumes,
            fuse_adjacent_loops,
        },
        verify,
    };

    struct NoRoutines;
    impl QuadRoutines for NoRoutines {
        fn routine(&self, _: SoftFloat) -> Option<RefId> {
            None
        }
    }

    struct OneCallee<'a> {
        view: View<'a>,
    }

    impl Bodies for OneCallee<'_> {
        fn callee(&self, _from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            match reference {
                RefId(0) => Some((BodyId([2; 32]), self.view)),
                RefId(_) => None,
            }
        }
    }

    /// Prepares a LIR function for `blaze_lir::eval`: legalizes vector ops to scalar ops and
    /// clears `NUW` promise flags on `Shl`/`Mul`/`Add` (since `eval::promises` models `PtrAdd
    /// INBOUNDS` only, not integer `NUW`).
    fn prepare_for_eval(func: &Func<TestHeap>) -> Func<TestHeap> {
        let heap = blaze_own::testing::heap().alloc();
        let mut f = func.view().to_func_in(heap);
        for inst in 0..f.ops.len() {
            if matches!(Op::from_byte(f.ops[inst]), Some(Op::Shl | Op::Mul | Op::Add)) {
                f.flags[inst] = Flags::NONE.0;
            }
        }
        must_ok_msg(legalize(&mut f, &NoRoutines, heap), "legalize succeeds");
        must_ok_msg(verify(f.view()), "legalized fn verifies");
        f.view().to_func_in(TestHeap)
    }

    /// Builds a single-slab `Soa` loop:
    ///   `fn soa_map(slab: ptr, len: i64, cap: i64)`
    ///   optional `assume(len <= cap)`, optional `assume(cap <= max_cap)`
    ///   `col_a = slab` (offset `0`), `col_b = slab + col_b_coeff * cap`
    ///   `for i in 0..len { col_b[i] = col_a[i] * 3 + 7 }`
    fn build_soa_symbolic_loop(
        with_len_le_cap: bool,
        with_cap_bound: Option<u64>,
        use_inbounds_nuw: bool,
        use_mul: bool,
        col_b_coeff: u64,
    ) -> Func<TestHeap> {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let slab = b.param(Ty::PTR);
        let len = b.param(Ty::I64);
        let cap = b.param(Ty::I64);
        if with_len_le_cap {
            let le = b.icmp(IntCond::Ule, len, cap);
            b.assume(le);
        }
        if let Some(max_c) = with_cap_bound {
            let k_max = b.iconst(Ty::I64, u128::from(max_c));
            let c_ok = b.icmp(IntCond::Ule, cap, k_max);
            b.assume(c_ok);
        }
        let scale_flags = if use_inbounds_nuw { Flags::NUW } else { Flags::NONE };
        let ptr_flags = if use_inbounds_nuw { Flags::INBOUNDS } else { Flags::NONE };
        let col_b_bytes = if use_mul {
            let k_coeff = b.iconst(Ty::I64, u128::from(col_b_coeff));
            b.binary(Op::Mul, scale_flags, cap, k_coeff)
        } else {
            let shift = col_b_coeff.trailing_zeros();
            let k_sh = b.iconst(Ty::I64, u128::from(shift));
            b.binary(Op::Shl, scale_flags, cap, k_sh)
        };
        let col_b = b.ptr_add(ptr_flags, slab, col_b_bytes);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));

        b.begin(header);
        let iv = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, iv, len);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let two = b.iconst(Ty::I64, 2);
        let byte_off = b.binary(Op::Shl, Flags::NONE, iv, two);
        let p_a = b.ptr_add(ptr_flags, slab, byte_off);
        let p_b = b.ptr_add(ptr_flags, col_b, byte_off);
        let x = b.load(Ty::I32, Flags::NONE, p_a, 0, MemAttrs::aligned(2));
        let k3 = b.iconst(Ty::I32, 3);
        let k7 = b.iconst(Ty::I32, 7);
        let mul = b.binary(Op::Mul, Flags::NONE, x, k3);
        let res = b.binary(Op::Add, Flags::NONE, mul, k7);
        b.store(Flags::NONE, res, p_b, 0, MemAttrs::aligned(2));
        let one = b.iconst(Ty::I64, 1);
        let iv_next = b.binary(Op::Add, Flags::NONE, iv, one);
        b.jump((header, &[iv_next]));

        b.begin(exit);
        b.ret(&[]);
        must_ok_msg(b.finish_checked(), "valid SoA symbolic loop")
    }

    /// Evaluates a `fn(slab: ptr, len: i64, cap: i64)` on a fresh slab initialized with known
    /// `i32` values in column A and sentinel values in column B, returning the checksum over all
    /// `total_elems` `i32` words of the slab.
    fn run_soa_driver(
        callee: &Func<TestHeap>,
        len: u64,
        cap: u64,
        total_elems: usize,
        col_b_elem_start: usize,
    ) -> i64 {
        let slab_bytes = must_ok_msg(u32::try_from(total_elems * 4), "slab bytes fit u32");
        let mut d = Builder::<_, Full>::new_in(64, TestHeap);
        let d_sig = d.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        d.set_signature(d_sig);
        let c_sig = d.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        let c_ref = d.reference(RefKind::Func, 0);
        let entry = d.create_block(BlockKind::Normal);
        d.begin(entry);

        let slot = d.slot(slab_bytes, 2, SlotKind::Named);
        let base = d.slot_addr(slot);
        for idx in 0..total_elems {
            let init_v: i32 = if idx < col_b_elem_start {
                must_ok_msg(i32::try_from(idx * 5 + 11), "fixture value fits")
            } else {
                -999
            };
            let v = d.iconst(Ty::I32, u128::from(u32::from_ne_bytes(init_v.to_ne_bytes())));
            let off = must_ok_msg(i32::try_from(idx * 4), "fixture value fits");
            d.store(Flags::NONE, v, base, off, MemAttrs::aligned(2));
        }
        let v_len = d.iconst(Ty::I64, u128::from(len));
        let v_cap = d.iconst(Ty::I64, u128::from(cap));
        d.call(Flags::NONE, c_ref, c_sig, &[base, v_len, v_cap]);

        let mut acc = d.iconst(Ty::I64, 0);
        for idx in 0..total_elems {
            let off = must_ok_msg(i32::try_from(idx * 4), "fixture value fits");
            let w = d.load(Ty::I32, Flags::NONE, base, off, MemAttrs::aligned(2));
            let w64 = d.convert(Op::Sext, Flags::NONE, Ty::I64, w);
            let weight = d.iconst(Ty::I64, must_ok_msg(u128::try_from(idx + 1), "weight fits"));
            let term = d.binary(Op::Mul, Flags::NONE, w64, weight);
            acc = d.binary(Op::Add, Flags::NONE, acc, term);
        }
        d.ret(&[acc]);
        let driver = must_ok_msg(d.finish_checked(), "valid driver");

        let eval_callee = prepare_for_eval(callee);
        let outcome = must_ok_msg(run_calls_in(
            driver.view(),
            BodyId([1; 32]),
            &[],
            100_000,
            &OneCallee { view: eval_callee.view() },
            TestHeap,
        ), "eval driver runs");
        match outcome {
            Outcome::Returned(vals) => match vals.first().copied() {
                Some(Val::Int(bits)) => i64::from_ne_bytes(must_ok_msg(u64::try_from(bits), "i64 return bits").to_ne_bytes()),
                other => panic!("expected Int return, got {other:?}"),
            },
            other => panic!("expected Returned, got {other:?}"),
        }
    }

    #[test]
    fn soa_slab_symbolic_columns_vectorize_neon_zero_alias_guards_and_match_eval() {
        // 1. Shift-scaled column B (`slab + (cap << 2)` with `INBOUNDS` + `NUW` + `assume(len <= cap)`):
        let scalar = build_soa_symbolic_loop(true, Some(1024), true, false, 4);
        let out = must_ok_msg(auto_vectorize_loops(scalar.view(), TestHeap), "vectorize succeeds");
        let v = out.func.view();
        must_ok_msg(verify(v), "vectorized SoA loop verifies");
        assert_eq!(out.stats.loops_vectorized, 1, "SoA loop must NEON-vectorize");

        let umin_count = (0..v.len()).filter(|&i| v.op(i) == Op::Umin).count();
        let ptr_addr_count = (0..v.len()).filter(|&i| v.op(i) == Op::PtrAddr).count();
        assert_eq!(umin_count, 0, "SoA disjoint columns with assume(len <= cap) must emit 0 Umin alias guards");
        assert_eq!(ptr_addr_count, 0, "SoA disjoint columns must emit 0 PtrAddr alias checks");

        let has_vec_store = (0..v.len()).any(|i| {
            v.op(i) == Op::Store && {
                let sv = v.extra[to_idx(v.data[i])];
                Ty(v.tys[to_idx(sv)]).is_vector()
            }
        });
        assert!(has_vec_store, "vectorized SoA loop must contain NEON vector stores");

        // Differential bit-for-bit proof across scalar tail, exact vector multiples, and cap > len:
        for &(len, cap) in &[(0u64, 0u64), (3, 4), (4, 8), (8, 8), (17, 24), (32, 32)] {
            let total = must_ok_msg(usize::try_from(cap * 2), "fixture value fits").max(8);
            let col_b_start = must_ok_msg(usize::try_from(cap), "fixture value fits");
            let s_res = run_soa_driver(&scalar, len, cap, total, col_b_start);
            let v_res = run_soa_driver(&out.func, len, cap, total, col_b_start);
            assert_eq!(
                v_res, s_res,
                "vectorized SoA loop must match scalar eval bit-for-bit for len={len}, cap={cap}"
            );
        }

        // 2. Non-power-of-two `Mul(NUW, cap, 12)` column prefix (e.g. `{i64, i32, i32}` SoA layout):
        let scalar_mul = build_soa_symbolic_loop(true, Some(1024), true, true, 12);
        let out_mul = must_ok_msg(auto_vectorize_loops(scalar_mul.view(), TestHeap), "vectorize mul SoA");
        let vm = out_mul.func.view();
        must_ok_msg(verify(vm), "mul SoA output verifies");
        assert_eq!(out_mul.stats.loops_vectorized, 1);
        assert_eq!(
            (0..vm.len()).filter(|&i| vm.op(i) == Op::Umin).count(),
            0,
            "Mul-scaled SoA column (12 * cap) must emit 0 Umin alias guards"
        );
        let s_mul = run_soa_driver(&scalar_mul, 17, 20, 80, 60);
        let v_mul = run_soa_driver(&out_mul.func, 17, 20, 80, 60);
        assert_eq!(v_mul, s_mul, "Mul-scaled SoA vectorized output must match scalar eval");

        // 3. Explicit `Op::Assume(cap <= 1_000_000)` proves wrap-freedom even without INBOUNDS/NUW
        // flags (runs directly in `eval` with ZERO flag modifications!):
        let scalar_bounded = build_soa_symbolic_loop(true, Some(1_000_000), false, false, 4);
        let out_bounded = must_ok_msg(auto_vectorize_loops(scalar_bounded.view(), TestHeap), "vectorize bounded SoA");
        let vb = out_bounded.func.view();
        must_ok_msg(verify(vb), "bounded SoA output verifies");
        assert_eq!(out_bounded.stats.loops_vectorized, 1);
        assert_eq!(
            (0..vb.len()).filter(|&i| vb.op(i) == Op::Umin).count(),
            0,
            "assume(len <= cap) + assume(cap <= 1_000_000) must emit 0 Umin alias guards"
        );
        assert_eq!(
            run_soa_driver(&out_bounded.func, 17, 24, 48, 24),
            run_soa_driver(&scalar_bounded, 17, 24, 48, 24),
            "bounded-cap SoA vectorized loop must match scalar eval bit-for-bit"
        );

        // 4. Negative control A: WITHOUT `Op::Assume(len <= cap)`, alias guard MUST still be emitted!
        let scalar_no_assume = build_soa_symbolic_loop(false, Some(1024), true, false, 4);
        let out_no_assume = must_ok_msg(auto_vectorize_loops(scalar_no_assume.view(), TestHeap), "vectorize no-assume SoA");
        let vn = out_no_assume.func.view();
        must_ok_msg(verify(vn), "no-assume SoA verifies");
        assert!(
            (0..vn.len()).filter(|&i| vn.op(i) == Op::Umin).count() >= 1,
            "WITHOUT assume(len <= cap), Umin alias guard MUST still be emitted"
        );

        let negative_delta = build_soa_symbolic_loop(true, None, true, false, 4);
        let guarded = must_ok_msg(auto_vectorize_loops(negative_delta.view(), TestHeap), "vectorize signed delta");
        let vg = guarded.func.view();
        assert!((0..vg.len()).any(|i| vg.op(i) == Op::Umin), "NUW permits a negative byte delta");

        // 5. Negative control B: WITHOUT `INBOUNDS`/`NUW` AND WITHOUT upper bound on `cap`,
        // `cap = 1 << 62` wraps `cap << 2` to `0`, so alias guard MUST still be emitted!
        let scalar_wrap = build_soa_symbolic_loop(true, None, false, false, 4);
        let out_wrap = must_ok_msg(auto_vectorize_loops(scalar_wrap.view(), TestHeap), "vectorize wrapping SoA");
        let vw = out_wrap.func.view();
        must_ok_msg(verify(vw), "wrapping SoA verifies");
        assert!(
            (0..vw.len()).filter(|&i| vw.op(i) == Op::Umin).count() >= 1,
            "unbounded wrapping PtrAdd/Shl without INBOUNDS+NUW MUST conservatively keep Umin guard"
        );
    }

    #[test]
    fn soa_slab_constant_offset_columns_vectorize_zero_alias_guards_and_negative_control() {
        let build = |col_b_byte_off: u64, assumed_max_len: u64| -> Func<TestHeap> {
            let mut b = Builder::<_, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[],
            );
            b.set_signature(sig);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let slab = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let _unused = b.param(Ty::I64);
            let k_max = b.iconst(Ty::I64, u128::from(assumed_max_len));
            let le = b.icmp(IntCond::Ule, len, k_max);
            b.assume(le);
            let k_off = b.iconst(Ty::I64, u128::from(col_b_byte_off));
            let col_b = b.ptr_add(Flags::NONE, slab, k_off);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((header, &[zero]));

            b.begin(header);
            let iv = b.param(Ty::I64);
            let cond = b.icmp(IntCond::Ult, iv, len);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

            b.begin(body);
            let two = b.iconst(Ty::I64, 2);
            let bo = b.binary(Op::Shl, Flags::NONE, iv, two);
            let pa = b.ptr_add(Flags::NONE, slab, bo);
            let pb = b.ptr_add(Flags::NONE, col_b, bo);
            let x = b.load(Ty::I32, Flags::NONE, pa, 0, MemAttrs::aligned(2));
            let k1 = b.iconst(Ty::I32, 1);
            let res = b.binary(Op::Add, Flags::NONE, x, k1);
            b.store(Flags::NONE, res, pb, 0, MemAttrs::aligned(2));
            let one = b.iconst(Ty::I64, 1);
            let iv_next = b.binary(Op::Add, Flags::NONE, iv, one);
            b.jump((header, &[iv_next]));

            b.begin(exit);
            b.ret(&[]);
            must_ok_msg(b.finish_checked(), "valid const-offset SoA loop")
        };

        // Disjoint: `|64 - 0| >= 16 * 4 = 64` -> 0 Umin guards!
        let f_ok = build(64, 16);
        let out_ok = must_ok_msg(auto_vectorize_loops(f_ok.view(), TestHeap), "vectorize const SoA");
        let v_ok = out_ok.func.view();
        must_ok_msg(verify(v_ok), "const SoA verifies");
        assert_eq!(out_ok.stats.loops_vectorized, 1);
        assert_eq!(
            (0..v_ok.len()).filter(|&i| v_ok.op(i) == Op::Umin).count(),
            0,
            "constant-offset disjoint columns (64 >= 16*4) must emit 0 Umin alias guards"
        );
        assert_eq!(
            run_soa_driver(&out_ok.func, 16, 16, 32, 16),
            run_soa_driver(&f_ok, 16, 16, 32, 16)
        );

        // Overlapping: `|64 - 0| < 17 * 4 = 68` -> MUST emit Umin alias guard!
        let f_ov = build(64, 17);
        let out_ov = must_ok_msg(auto_vectorize_loops(f_ov.view(), TestHeap), "vectorize overlapping const SoA");
        let v_ov = out_ov.func.view();
        must_ok_msg(verify(v_ov), "overlapping const SoA verifies");
        assert!(
            (0..v_ov.len()).filter(|&i| v_ov.op(i) == Op::Umin).count() >= 1,
            "overlapping constant-offset columns (64 < 17*4) MUST keep Umin alias guard"
        );
    }

    #[test]
    fn same_column_overlapping_access_is_conservatively_may_alias_and_matches_eval() {
        // Negative soundness test: loop-carried RAW dependence on the SAME column:
        //   `for i in 0..len { base[i + 1] = base[i] + 1 }`
        // reading `base + 4 * i + 0` and writing `base + 4 * i + 4`, even WITH `assume(len <= cap)`!
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let base = b.param(Ty::PTR);
        let len = b.param(Ty::I64);
        let cap = b.param(Ty::I64);
        let le = b.icmp(IntCond::Ule, len, cap);
        b.assume(le);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero]));

        b.begin(header);
        let iv = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, iv, len);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let two = b.iconst(Ty::I64, 2);
        let bo = b.binary(Op::Shl, Flags::NONE, iv, two);
        let p = b.ptr_add(Flags::INBOUNDS, base, bo);
        let x = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
        let k1 = b.iconst(Ty::I32, 1);
        let next = b.binary(Op::Add, Flags::NONE, x, k1);
        // Overlapping write at `base + 4 * iv + 4` (same column, offset +4)!
        b.store(Flags::NONE, next, p, 4, MemAttrs::aligned(2));
        let one = b.iconst(Ty::I64, 1);
        let iv_next = b.binary(Op::Add, Flags::NONE, iv, one);
        b.jump((header, &[iv_next]));

        b.begin(exit);
        b.ret(&[]);
        let scalar = must_ok_msg(b.finish_checked(), "valid overlapping loop");

        // Direct API check: `provably_noalias_loop_accesses` MUST return `false`!
        let sv = scalar.view();
        let cfg = CfgAnalysis::build(&sv, TestHeap);
        let assumes = collect_dominating_assumes(&sv, &cfg, 0, blaze_own::testing::heap().alloc());
        assert!(
            !provably_noalias_loop_accesses(
                &sv,
                LoopMemAccess {
                    base: base.0,
                    row_idx_off: None,
                    const_off: 4,
                    elem_bytes: 4,
                    inner_inbounds: true,
                },
                LoopMemAccess {
                    base: base.0,
                    row_idx_off: None,
                    const_off: 0,
                    elem_bytes: 4,
                    inner_inbounds: true,
                },
                LoopExtent { iv_init: zero.0, bound: len.0, is_signed: false },
                assumes.as_slice(),
                None,
                Block(0),
            ),
            "overlapping same-column accesses (`base+0` vs `base+4`) MUST NOT be marked NoAlias"
        );

        // Vectorizer check 1 (same `base`, inline offset `+4`): statically refused (`loops_vectorized == 0`)!
        let out = must_ok_msg(auto_vectorize_loops(sv, TestHeap), "vectorize overlapping loop");
        let ov = out.func.view();
        must_ok_msg(verify(ov), "overlapping loop output verifies");
        assert_eq!(
            out.stats.loops_vectorized, 0,
            "same-base overlapping loop-carried RAW dep (`base[i+1] = base[i] + 1`) must NOT vectorize"
        );

        // Vectorizer check 2 (derived `col_next = PtrAdd(base, 4)` on the SAME column):
        // distinct SSA base pointers sharing one slab root, overlapping by 4 bytes -> MUST emit
        // runtime `Op::Umin` alias guard so runtime falls back to the scalar loop!
        let mut b2 = Builder::<_, Full>::new_in(64, TestHeap);
        let sig2 = b2.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        b2.set_signature(sig2);
        let [e2, h2, bd2, x2] = [(); 4].map(|_| b2.create_block(BlockKind::Normal));
        b2.begin(e2);
        let base2 = b2.param(Ty::PTR);
        let len2 = b2.param(Ty::I64);
        let cap2 = b2.param(Ty::I64);
        let le2 = b2.icmp(IntCond::Ule, len2, cap2);
        b2.assume(le2);
        let k4 = b2.iconst(Ty::I64, 4);
        let base_plus_4 = b2.ptr_add(Flags::INBOUNDS, base2, k4);
        let z2 = b2.iconst(Ty::I64, 0);
        b2.jump((h2, &[z2]));
        b2.begin(h2);
        let iv2 = b2.param(Ty::I64);
        let cond2 = b2.icmp(IntCond::Ult, iv2, len2);
        b2.br(Flags::NONE, cond2, (bd2, &[]), (x2, &[]));
        b2.begin(bd2);
        let two2 = b2.iconst(Ty::I64, 2);
        let bo2 = b2.binary(Op::Shl, Flags::NONE, iv2, two2);
        let pa2 = b2.ptr_add(Flags::INBOUNDS, base2, bo2);
        let pb2 = b2.ptr_add(Flags::INBOUNDS, base_plus_4, bo2);
        let xv2 = b2.load(Ty::I32, Flags::NONE, pa2, 0, MemAttrs::aligned(2));
        let k1_2 = b2.iconst(Ty::I32, 1);
        let nx2 = b2.binary(Op::Add, Flags::NONE, xv2, k1_2);
        b2.store(Flags::NONE, nx2, pb2, 0, MemAttrs::aligned(2));
        let one2 = b2.iconst(Ty::I64, 1);
        let iv2_next = b2.binary(Op::Add, Flags::NONE, iv2, one2);
        b2.jump((h2, &[iv2_next]));
        b2.begin(x2);
        b2.ret(&[]);
        let scalar_ptr_shift = must_ok_msg(b2.finish_checked(), "valid shifted same-col loop");

        let out_ptr_shift = must_ok_msg(auto_vectorize_loops(scalar_ptr_shift.view(), TestHeap), "vectorize shifted same-col loop");
        let ov2 = out_ptr_shift.func.view();
        must_ok_msg(verify(ov2), "shifted same-col output verifies");
        assert!(
            (0..ov2.len()).filter(|&i| ov2.op(i) == Op::Umin).count() >= 1,
            "overlapping same-column `PtrAdd(base, 4)` MUST emit runtime Umin alias guard"
        );
        assert!(
            (0..ov2.len()).filter(|&i| ov2.op(i) == Op::PtrAddr).count() >= 2,
            "overlapping same-column `PtrAdd(base, 4)` MUST emit runtime PtrAddr overlap guard"
        );

        // Differential eval proof: for `len = 12`, loop-carried propagation must match bit-for-bit!
        let s_res = run_soa_driver(&scalar, 12, 16, 16, 16);
        assert_eq!(
            run_soa_driver(&out.func, 12, 16, 16, 16),
            s_res,
            "overlapping same-column loop MUST preserve exact loop-carried dependence semantics"
        );
        assert_eq!(
            run_soa_driver(&scalar_ptr_shift, 12, 16, 16, 16),
            s_res,
            "shifted same-column scalar baseline must match inline-offset scalar loop"
        );
    }

    #[test]
    fn loopnest_fuses_adjacent_soa_column_loops_using_dominating_assume_and_matches_eval() {
        // Two consecutive loops over one `Soa` slab `(slab, len, cap)`:
        //   Loop 1: `for i in 0..len { col_b[i] = col_a[i] + 5 }`
        //   Loop 2: `for j in 0..len { sum += col_b[j] + col_a[j] }`
        // With `Op::Assume(len <= cap)`, `loopnest::fuse_adjacent_loops` forwards `col_b[j]` from
        // Loop 1's store AND proves `col_a[j]` is disjoint from Loop 1's store to `col_b`!
        let build = |with_assume: bool| -> Func<TestHeap> {
            let mut b = Builder::<_, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, h1, b1, h2, b2, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let slab = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let cap = b.param(Ty::I64);
            // PtrAdd interprets the byte delta as signed. NUW alone still permits the sign bit.
            let limit = b.iconst(Ty::I64, 1024);
            let bounded = b.icmp(IntCond::Ule, cap, limit);
            b.assume(bounded);
            if with_assume {
                let le = b.icmp(IntCond::Ule, len, cap);
                b.assume(le);
            }
            let k3 = b.iconst(Ty::I64, 3);
            let col_b_bytes = b.binary(Op::Shl, Flags::NUW, cap, k3);
            let col_b = b.ptr_add(Flags::INBOUNDS, slab, col_b_bytes);
            let zero = b.iconst(Ty::I64, 0);
            let one = b.iconst(Ty::I64, 1);
            b.jump((h1, &[zero]));

            b.begin(h1);
            let i = b.param(Ty::I64);
            let c1 = b.icmp(IntCond::Ult, i, len);
            b.br(Flags::NONE, c1, (b1, &[]), (h2, &[zero, zero]));

            b.begin(b1);
            let bo1 = b.binary(Op::Shl, Flags::NONE, i, k3);
            let pa1 = b.ptr_add(Flags::INBOUNDS, slab, bo1);
            let pb1 = b.ptr_add(Flags::INBOUNDS, col_b, bo1);
            let va1 = b.load(Ty::I64, Flags::NONE, pa1, 0, MemAttrs::aligned(3));
            let k5 = b.iconst(Ty::I64, 5);
            let prod = b.binary(Op::Add, Flags::NONE, va1, k5);
            b.store(Flags::NONE, prod, pb1, 0, MemAttrs::aligned(3));
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((h1, &[i_next]));

            b.begin(h2);
            let j = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let c2 = b.icmp(IntCond::Ult, j, len);
            b.br(Flags::NONE, c2, (b2, &[]), (exit, &[acc]));

            b.begin(b2);
            let bo2 = b.binary(Op::Shl, Flags::NONE, j, k3);
            let pb2 = b.ptr_add(Flags::INBOUNDS, col_b, bo2);
            let pa2 = b.ptr_add(Flags::INBOUNDS, slab, bo2);
            let vb2 = b.load(Ty::I64, Flags::NONE, pb2, 0, MemAttrs::aligned(3));
            let va2 = b.load(Ty::I64, Flags::NONE, pa2, 0, MemAttrs::aligned(3));
            let both = b.binary(Op::Add, Flags::NONE, vb2, va2);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, both);
            let j_next = b.binary(Op::Add, Flags::NONE, j, one);
            b.jump((h2, &[j_next, acc_next]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            must_ok_msg(b.finish_checked(), "valid adjacent SoA loops")
        };

        let f_assume = build(true);
        let out_assume = must_ok_msg(fuse_adjacent_loops(f_assume.view(), TestHeap), "fuse SoA loops");
        must_ok_msg(verify(out_assume.func.view()), "fused SoA loop verifies");
        assert_eq!(
            out_assume.stats.loops_fused, 1,
            "dominating assume(len <= cap) must unlock SoA adjacent loop fusion"
        );

        // Negative control: without `assume(len <= cap)`, fusion MUST NOT occur!
        let f_no_assume = build(false);
        let out_no_assume = must_ok_msg(fuse_adjacent_loops(f_no_assume.view(), TestHeap), "no-assume fuse");
        assert_eq!(
            out_no_assume.stats.loops_fused, 0,
            "without assume(len <= cap), loopnest must conservatively refuse fusion"
        );

        // Differential eval check on `len = 7, cap = 10`:
        let eval_fn = |callee: &Func<TestHeap>, len: u64, cap: u64| -> i64 {
            let mut d = Builder::<_, Full>::new_in(64, TestHeap);
            let d_sig = d.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            d.set_signature(d_sig);
            let c_sig = d.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let c_ref = d.reference(RefKind::Func, 0);
            let entry = d.create_block(BlockKind::Normal);
            d.begin(entry);
            let slot = d.slot(160, 3, SlotKind::Named);
            let base = d.slot_addr(slot);
            for k in 0..10u64 {
                let v = d.iconst(Ty::I64, u128::from(k * 3 + 2));
                d.store(Flags::NONE, v, base, must_ok_msg(i32::try_from(k * 8), "fixture value fits"), MemAttrs::aligned(3));
            }
            let vl = d.iconst(Ty::I64, u128::from(len));
            let vc = d.iconst(Ty::I64, u128::from(cap));
            let r = d.call(Flags::NONE, c_ref, c_sig, &[base, vl, vc]);
            d.ret(&[r]);
            let drv = must_ok_msg(d.finish_checked(), "valid fusion driver");
            let eval_callee = prepare_for_eval(callee);
            match must_ok_msg(run_calls_in(
                drv.view(),
                BodyId([1; 32]),
                &[],
                50_000,
                &OneCallee { view: eval_callee.view() },
                TestHeap,
            ), "eval runs")
            {
                Outcome::Returned(vals) => match vals.first().copied() {
                    Some(Val::Int(bits)) => i64::from_ne_bytes(must_ok_msg(u64::try_from(bits), "i64 return bits").to_ne_bytes()),
                    other => panic!("unexpected return: {other:?}"),
                },
                other => panic!("unexpected outcome: {other:?}"),
            }
        };
        assert_eq!(eval_fn(&out_assume.func, 7, 10), eval_fn(&f_assume, 7, 10));
        assert_eq!(eval_fn(&out_assume.func, 0, 10), eval_fn(&f_assume, 0, 10));
    }

    #[test]
    fn incomplete_walks_and_local_derivations_cannot_exclude_a_slot() {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond = b.param(Ty::I1);
        let slot = b.slot(32, 3, SlotKind::Named);
        let sa0 = b.slot_addr(slot);
        let one = b.iconst(Ty::I64, 1);
        let mut ptr = sa0;
        for _ in 0..MAX_PTR_HOPS {
            ptr = b.ptr_add(Flags::NONE, ptr, one);
        }
        let deep_ptr = b.ptr_add(Flags::NONE, ptr, one);
        let selected = b.select(Flags::NONE, cond, sa0, ptr);
        let retagged = b.ptr_with_addr(sa0, one);
        b.ret(&[]);
        let f = must_ok_msg(b.finish_checked(), "valid slot derivations");
        let v = f.view();
        assert_eq!(ptr_root(&v, retagged.0), sa0.0);
        assert_eq!(ptr_root(&v, ptr.0), sa0.0);
        assert!(decompose_slab_ptr(&v, ptr.0, 0).exact);
        assert_eq!(ptr_root(&v, deep_ptr.0), NONE);
        assert!(!decompose_slab_ptr(&v, deep_ptr.0, 0).exact);
        for derived in [deep_ptr, selected] {
            assert!(!provably_noalias_bases_with_escape(&v, sa0.0, derived.0, |_| true));
            assert!(!provably_noalias_bases_with_escape(&v, derived.0, sa0.0, |_| true));
        }
    }

    #[test]
    fn immutable_addresses_alias_by_reference_and_symbol() {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let r = b.data(&[1], 0, &[]);
        let other = b.data(&[2], 0, &[]);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.data_addr(r);
        let same = b.data_addr(r);
        let second = b.data_addr(other);
        b.ret(&[]);
        let mut f = must_ok_msg(b.finish_checked(), "valid data addresses");
        assert!(may_alias_base_objs(BaseObj::DataAddr(r), BaseObj::DataAddr(r), |_| true));
        assert!(provably_noalias_bases(&f.view(), a.0, second.0));
        // The builder interns references, but a borrowed view can have duplicate rows.
        f.refs[to_idx(other.0)] = f.refs[to_idx(r.0)];
        let v = f.view();
        for alias in [same, second] {
            assert!(!provably_noalias_bases(&v, a.0, alias.0));
            assert!(!provably_noalias_bases_with_escape(&v, a.0, alias.0, |_| true));
        }
        let truncated = View { refs: &v.refs[..1], ..v };
        assert!(!provably_noalias_bases(&truncated, a.0, second.0));
    }

    #[test]
    fn unified_base_alias_rules_and_chained_slab_decomposition() {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let mut p_noalias = Param::of(Ty::PTR);
        p_noalias.facts = Facts { bits: ParamFactsRec::NOALIAS, ..Facts::default() };
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[p_noalias, Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(sig);
        let data_ref = b.data(&[1, 2, 3, 4, 5, 6, 7, 8], 3, &[]);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p0 = b.param(Ty::PTR);
        let p1 = b.param(Ty::PTR);
        let p2 = b.param(Ty::PTR);
        let cap = b.param(Ty::I64);
        let s0 = b.slot(16, 2, SlotKind::Named);
        let s1 = b.slot(16, 2, SlotKind::Named);
        let sa0 = b.slot_addr(s0);
        let sa1 = b.slot_addr(s1);
        let da = b.data_addr(data_ref);
        let k2 = b.iconst(Ty::I64, 2);
        let k3 = b.iconst(Ty::I64, 3);
        let off4 = b.binary(Op::Shl, Flags::NUW, cap, k2);
        let off8 = b.binary(Op::Shl, Flags::NUW, cap, k3);
        let c1 = b.ptr_add(Flags::INBOUNDS, p1, off4);
        let c2 = b.ptr_add(Flags::INBOUNDS, c1, off8);
        b.ret(&[]);
        let f = must_ok_msg(b.finish_checked(), "valid test fn");
        let v = f.view();

        assert!(provably_noalias_bases(&v, sa0.0, sa1.0), "distinct slots are noalias");
        assert!(!provably_noalias_bases(&v, sa0.0, sa0.0), "same slot aliases");
        assert!(provably_noalias_bases(&v, sa0.0, p1.0), "slot vs entry param is noalias");
        assert!(provably_noalias_bases(&v, p0.0, p1.0), "NOALIAS param vs other param is noalias");
        assert!(!provably_noalias_bases(&v, p1.0, p2.0), "two plain params may alias");
        assert!(!provably_noalias_bases(&v, da.0, p1.0), "a parameter can point at immutable data");

        let d = decompose_slab_ptr(&v, c2.0, 0);
        assert!(d.exact);
        assert!(d.sym_nowrap);
        assert_eq!(d.root, p1.0);
        assert_eq!(d.sym_var, Some(cap.0));
        assert_eq!(d.sym_coeff, 12, "chained PtrAdd(4*cap) + PtrAdd(8*cap) must combine to 12*cap");
    }
}
