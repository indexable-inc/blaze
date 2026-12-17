//! Straight-Line SLP Vectorization (`slp_vectorize`) & SIMD `memchr` Byte-Scan Idiom
//! (`vectorize_memchr_loops`).
//!
//! 1. **SLP (Superword-Level Parallelism) Vectorization**: finds contiguous 128-bit scalar store
//!    groups (`4 x i32/f32` or `2 x i64/f64`) inside any straight-line basic block whose stored
//!    values form an isomorphic pure ALU/load/splat tree, and packs the entire tree into single
//!    128-bit SIMD loads, vector ALU ops (enabling NEON `eor3` / `fmla` and AVX2 3-op ops), and a
//!    single 128-bit SIMD store — no counted loop required!
//! 2. **SIMD `memchr` Byte-Scan Idiom**: detects scalar byte-search loops
//!    (`while i < n { if ptr[i] == needle { return/break i; } i += 1; }`) and prepends a
//!    64-byte SIMD scan over proven readable bytes that hands off to the exact scalar loop
//!    on the matching chunk or remaining suffix.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    decode::IntMode::{Fitting, ZeroIndex},
    SimplifyError,
    dce::{
        EmitVal, Item, NONE, ValFixup, apply_val_fixups, clear_code_columns, copy_remapped_with_fixups,
        dead, each, filled, push_bin, push_br, push_icmp, push_icmp_at, push_iconst, push_inst,
        push_mapped_extra, push_unary_emit, removable,
    },
    at, idx_or_zero as to_idx, set_at, to_u32,
};
use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Scalar, Ty, View,
    func::{ParamFactsRec, RefKind, SigId},
    verify,
};

/// Telemetry returned by [`slp_vectorize`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SlpStats {
    pub trees_vectorized: u32,
}

/// Output of [`slp_vectorize`].
#[derive(Debug)]
pub struct SlpOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: SlpStats,
}

/// Telemetry returned by [`vectorize_memchr_loops`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct MemchrStats {
    pub loops_vectorized: u32,
}

/// Output of [`vectorize_memchr_loops`].
#[derive(Debug)]
pub struct MemchrOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: MemchrStats,
}

/// Decomposes a pointer expression into `(base_ptr, byte_offset)` across one `PtrAdd(base, const)`.
#[inline]
fn decompose_ptr_off(view: &View<'_>, ptr: u32, extra_off: i32) -> (u32, i64) {
    let pi = to_idx(ptr);
    if view.op(pi) == Op::PtrAdd {
        let idx = to_idx(at(view.data, pi));
        let (base, by) = (at(view.extra, idx), at(view.extra, idx + 1));
        if let Some(c) = super::decode::const_i64(view, to_idx(by)) {
            return (base, c.wrapping_add(i64::from(extra_off)));
        }
    }
    (ptr, i64::from(extra_off))
}

#[inline]
fn slp_elem_info(ty: Ty) -> Option<(Ty, usize, i64)> {
    if ty == Ty::I32 {
        Some((Ty::vector(Scalar::I32, 4)?, 4, 4))
    } else if ty == Ty::F32 {
        Some((Ty::vector(Scalar::F32, 4)?, 4, 4))
    } else if ty == Ty::I64 {
        Some((Ty::vector(Scalar::I64, 2)?, 2, 8))
    } else if ty == Ty::F64 {
        Some((Ty::vector(Scalar::F64, 2)?, 2, 8))
    } else {
        None
    }
}

#[inline]
fn is_slp_alu_op(op: Op, elem_ty: Ty) -> bool {
    if elem_ty.is_float() {
        matches!(op, Op::Fadd | Op::Fsub | Op::Fmul)
    } else {
        // NEON mul .4s and x86 vpmulld both compute the low 32 bits per lane.
        matches!(op, Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor)
            || (op == Op::Mul && elem_ty == Ty::I32)
    }
}

#[derive(Clone, Copy)]
enum SlpNode {
    /// Contiguous 128-bit vector load from `(base_ptr, byte_off, mem_attr)`.
    Load { base: u32, off: i32, mem_attr: u32 },
    /// Broadcast a single scalar value across all lanes.
    Splat(u32),
    /// Original SSA bits, either one i128 or the low and high i64 words.
    Packed { lo: u32, hi: Option<u32> },
    /// Binary vector ALU op over two child `SlpNode` indices in `nodes`.
    Bin { op: Op, flags: Flags, lhs: usize, rhs: usize },
}

/// Split a little-endian packed store word. OR, XOR and ADD coincide only
/// because the two extensions occupy disjoint halves of the result.
fn packed_halves(view: &View<'_>, word: u32, half: Ty) -> Option<[u32; 2]> {
    let i = to_idx(word);
    if !matches!(view.op(i), Op::Or | Op::Xor | Op::Add) {
        return None;
    }
    let bits = half.bits(view.head.ptr_bits);
    let pair = |v: usize| {
        let p = to_idx(at(view.data, v));
        (to_idx(at(view.extra, p)), to_idx(at(view.extra, p + 1)))
    };
    let (a, b) = pair(i);
    let (mut lo, sh) = if view.op(a) == Op::Shl { (b, a) } else { (a, b) };
    if view.op(sh) != Op::Shl {
        return None;
    }
    let (hi, amount) = pair(sh);
    if Fitting.const_u64(view, amount) != Some(u64::from(bits)) || !matches!(view.op(hi), Op::Zext | Op::Sext) {
        return None;
    }
    if view.op(lo) == Op::And {
        let (x, y) = pair(lo);
        let mask = Some(u64::MAX >> (64 - bits));
        lo = if Fitting.const_u64(view, x) == mask {
            y
        } else if Fitting.const_u64(view, y) == mask {
            x
        } else {
            return None;
        };
        if !matches!(view.op(lo), Op::Zext | Op::Sext) {
            return None;
        }
    } else if view.op(lo) != Op::Zext {
        return None;
    }
    let halves = [at(view.data, lo), at(view.data, hi)];
    halves.iter().all(|&v| Ty(at(view.tys, to_idx(v))) == half).then_some(halves)
}

/// Recover the input words only for exact, in-order extracts. Reuse their
/// SSA values even across aliasing writes, never reload their addresses.
fn packed_input(view: &View<'_>, vals: &[u32], elem_ty: Ty) -> Option<SlpNode> {
    let extract = |v| {
        let mut t = to_idx(v);
        if elem_ty.is_float() {
            if view.op(t) != Op::Bitcast {
                return None;
            }
            t = to_idx(at(view.data, t));
        }
        if view.op(t) != Op::Trunc || !Ty(at(view.tys, t)).is_scalar() {
            return None;
        }
        Some(at(view.data, t))
    };
    let lo = extract(*vals.first()?)?;
    let ty = Ty(at(view.tys, to_idx(lo)));
    let hi = if ty == Ty::I128 {
        None
    } else if ty == Ty::I64 && vals.len() == 4 {
        let high = extract(*vals.get(2)?)?;
        if Ty(at(view.tys, to_idx(high))) != Ty::I64 {
            return None;
        }
        Some(high)
    } else {
        return None;
    };
    for (k, &v) in vals.iter().enumerate().skip(1) {
        let (word, lane) = match hi {
            Some(high) if k >= 2 => (high, k - 2),
            Some(_) | None => (lo, k),
        };
        if lane == 0 {
            continue;
        }
        let i = to_idx(extract(v)?);
        if !matches!(view.op(i), Op::Lshr | Op::Ashr) {
            return None;
        }
        let p = to_idx(at(view.data, i));
        let shift = to_u32(lane) * elem_ty.bits(view.head.ptr_bits);
        if at(view.extra, p) != word || Fitting.const_u64(view, to_idx(at(view.extra, p + 1))) != Some(u64::from(shift)) {
            return None;
        }
    }
    Some(SlpNode::Packed { lo, hi })
}

enum SlpFrame {
    Visit { vals: [u32; 4], depth: u32 },
    EmitBin { op: Op, flags: Flags },
}

fn build_slp_tree<A: Allocator + Copy>(
    view: &View<'_>,
    block_start: usize,
    first_store: usize,
    root_vals: [u32; 4],
    lanes: usize,
    elem_ty: Ty,
    elem_bytes: i64,
    nodes: &mut Vec<SlpNode, A>,
    alloc: A,
) -> Option<usize> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut frames = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(32) },
        move |v: blaze_own::cap::Vec<SlpFrame>| with alloc = wave_alloc { v.free() },
    );
    let mut results = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(32) },
        move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
    );
    with alloc = wave_alloc { frames.push(SlpFrame::Visit { vals: root_vals, depth: 0 }) };

    while let Some(frame) = frames.pop() {
        match frame {
            SlpFrame::EmitBin { op, flags } => {
                let rhs = results.pop()?;
                let lhs = results.pop()?;
                let idx = nodes.len();
                nodes.push(SlpNode::Bin { op, flags, lhs, rhs });
                with alloc = wave_alloc { results.push(idx) };
            }
            SlpFrame::Visit { vals, depth } => {
                if depth > 8 || nodes.len() > 32 {
                    return None;
                }
                let lanes_vals = vals.get(..lanes)?;
                let v0 = *lanes_vals.first()?;
                // 1. All lanes identical -> `Splat`!
                if lanes_vals.iter().all(|&v| v == v0) {
                    let idx = nodes.len();
                    nodes.push(SlpNode::Splat(v0));
                    with alloc = wave_alloc { results.push(idx) };
                    continue;
                }
                let v0_idx = to_idx(v0);
                let op0 = view.op(v0_idx);
                let fl0 = Flags(at(view.flags, v0_idx));
                if !lanes_vals.iter().all(|&v| {
                    let vi = to_idx(v);
                    view.op(vi) == op0 && Flags(at(view.flags, vi)) == fl0 && Ty(at(view.tys, vi)) == elem_ty
                }) {
                    return None;
                }

                if matches!(op0, Op::Trunc | Op::Bitcast) {
                    let idx = nodes.len();
                    nodes.push(packed_input(view, lanes_vals, elem_ty)?);
                    with alloc = wave_alloc { results.push(idx) };
                    continue;
                }

                // 2. Contiguous 128-bit `Op::Load` group (all inside this block before `first_store`, non-volatile).
                if op0 == Op::Load && !fl0.contains(Flags::VOLATILE) {
                    if !lanes_vals.iter().all(|&v| {
                        let vi = to_idx(v);
                        vi >= block_start && vi < first_store
                    }) {
                        return None;
                    }
                    let at0 = to_idx(at(view.data, v0_idx));
                    let (base0, off0) =
                        decompose_ptr_off(view, at(view.extra, at0), i32::from_ne_bytes(at(view.extra, at0 + 1).to_ne_bytes()));
                    let off0_i32 = i32::try_from(off0).ok()?;
                    for (k, &vk) in lanes_vals.iter().enumerate().skip(1) {
                        let atk = to_idx(at(view.data, to_idx(vk)));
                        let (bk, ok) =
                            decompose_ptr_off(view, at(view.extra, atk), i32::from_ne_bytes(at(view.extra, atk + 1).to_ne_bytes()));
                        let k_i64 = i64::try_from(k).ok()?;
                        if bk != base0 || ok != off0 + k_i64 * elem_bytes {
                            return None;
                        }
                    }
                    let idx = nodes.len();
                    nodes.push(SlpNode::Load {
                        base: base0,
                        off: off0_i32,
                        // Scalar range and initialization facts need not hold for the full vector.
                        mem_attr: if view.mem_attrs(v0_idx).is_some_and(|a| a.range != 0 || a.bits != 0) {
                            0
                        } else {
                            at(view.attrs, v0_idx)
                        },
                    });
                    with alloc = wave_alloc { results.push(idx) };
                    continue;
                }

                // 3. Isomorphic binary vector ALU op!
                if is_slp_alu_op(op0, elem_ty) && op0.info().flags.meanings_only(fl0).0 == 0 {
                    let mut lhs_v = [0u32; 4];
                    let mut rhs_v = [0u32; 4];
                    for (k, &vk) in lanes_vals.iter().enumerate() {
                        let idx = to_idx(at(view.data, to_idx(vk)));
                        set_at(&mut lhs_v, k, at(view.extra, idx));
                        set_at(&mut rhs_v, k, at(view.extra, idx + 1));
                    }
                    with alloc = wave_alloc { frames.push(SlpFrame::EmitBin { op: op0, flags: fl0 }) };
                    with alloc = wave_alloc { frames.push(SlpFrame::Visit { vals: rhs_v, depth: depth + 1 }) };
                    with alloc = wave_alloc { frames.push(SlpFrame::Visit { vals: lhs_v, depth: depth + 1 }) };
                    continue;
                }

                return None;
            }
        }
    }

    results.pop()
}

fn push_jump<A: Allocator>(func: &mut Func<A>, target: u32, args: &[u32]) {
    let idx = to_u32(func.extra.len());
    func.extra.push(target);
    func.extra.push(to_u32(args.len()));
    for &a in args {
        func.extra.push(a);
    }
    push_inst(func, Op::Jump, Flags::NONE, Ty::NONE, idx, 0);
}

struct SlpPlan<A: Allocator> {
    last_store: usize,
    vec_ty: Ty,
    dst_base: u32,
    dst_off: i32,
    dst_attr: u32,
    nodes: Vec<SlpNode, A>,
    root: usize,
}

/// Packs contiguous straight-line 128-bit scalar store trees (`4x i32/f32` or `2x i64/f64`)
/// into native 128-bit SIMD loads, vector ALU ops, and vector stores.
pub fn slp_vectorize<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<SlpOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    // A saved address or packed word may predate a suspend. Rebuilding it
    // from entry parameters after resume would read the next poll's arguments.
    if len < 4 || view.head.ptr_bits != 64 || view.ops.contains(&Op::Suspend.to_byte()) {
        return Ok(SlpOutput { func: view.to_func_in(alloc), stats: SlpStats::default() });
    }
    let mut plans = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<SlpPlan<A>>| with alloc = wave_alloc { v.free() },
    );
    let mut skip_store = filled(len, false, &alloc);

    for b in 0..blocks {
        let range = view.block(Block(to_u32(b)));
        // Retain the safe load window for every candidate, including single i128 stores.
        let mut st_list = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<(usize, usize)>| with alloc = wave_alloc { v.free() },
        );
        let mut seg_start = range.start;
        for inst in range.start..(range.end - 1) {
            let op = view.op(inst);
            if op == Op::Store && !Flags(at(view.flags, inst)).contains(Flags::VOLATILE) {
                with alloc = wave_alloc { st_list.push((inst, seg_start)) };
            }
            if !removable(op) && !(op == Op::Load && !Flags(at(view.flags, inst)).contains(Flags::VOLATILE)) {
                seg_start = inst + 1;
            }
        }

        // Try matching contiguous groups of `lanes` stores in order!
        let mut i = 0;
        while i < st_list.len() {
            let (s0, safe_load_start) = at(&st_list, i);
            let at0 = to_idx(at(view.data, s0));
            let v0 = at(view.extra, at0);
            let store_ty = Ty(at(view.tys, to_idx(v0)));
            let (stores, stride) = if store_ty == Ty::I128 {
                (1, 16)
            } else if let Some((_, count, bytes)) = slp_elem_info(store_ty) {
                (count, bytes)
            } else {
                i += 1;
                continue;
            };
            if i + stores > st_list.len() {
                i += 1;
                continue;
            }
            let (base0, off0) = decompose_ptr_off(&view, at(view.extra, at0 + 1), i32::from_ne_bytes(at(view.extra, at0 + 2).to_ne_bytes()));
            let Ok(off0_i32) = i32::try_from(off0) else {
                i += 1;
                continue;
            };
            let mut group = [s0, 0, 0, 0];
            let mut vals = [v0, 0, 0, 0];
            let mut contiguous = true;
            for k in 1..stores {
                let (sk, _) = at(&st_list, i + k);
                // Sinking the earlier stores past a load could change what it reads.
                if !(at(&group, k - 1) + 1..sk).all(|j| removable(view.op(j))) {
                    contiguous = false;
                    break;
                }
                let atk = to_idx(at(view.data, sk));
                let vk = at(view.extra, atk);
                let (bk, ok) =
                    decompose_ptr_off(&view, at(view.extra, atk + 1), i32::from_ne_bytes(at(view.extra, atk + 2).to_ne_bytes()));
                let k_i64 = i64::try_from(k).unwrap_or(0);
                if Ty(at(view.tys, to_idx(vk))) != store_ty || bk != base0 || ok != off0 + k_i64 * stride {
                    contiguous = false;
                    break;
                }
                set_at(&mut group, k, sk);
                set_at(&mut vals, k, vk);
            }
            if !contiguous {
                i += 1;
                continue;
            }
            let mut elem_ty = store_ty;
            if store_ty == Ty::I128 {
                let Some([lo, hi]) = packed_halves(&view, v0, Ty::I64) else {
                    i += 1;
                    continue;
                };
                vals = [lo, hi, 0, 0];
                elem_ty = Ty::I64;
            }
            if elem_ty == Ty::I64 {
                let [first, second, ..] = vals;
                if let (Some([a, b]), Some([c, d])) = (
                    packed_halves(&view, first, Ty::I32),
                    packed_halves(&view, second, Ty::I32),
                ) {
                    vals = [a, b, c, d];
                    elem_ty = Ty::I32;
                }
                let (count, fp) = if elem_ty == Ty::I32 { (4, Ty::F32) } else { (2, Ty::F64) };
                if vals.iter().take(count).all(|&v| view.op(to_idx(v)) == Op::Bitcast
                    && Ty(at(view.tys, to_idx(at(view.data, to_idx(v))))) == fp)
                {
                    for v in vals.iter_mut().take(count) {
                        *v = at(view.data, to_idx(*v));
                    }
                    elem_ty = fp;
                }
            }
            let Some((vec_ty, lanes, elem_bytes)) = slp_elem_info(elem_ty) else {
                i += 1;
                continue;
            };
            let mut nodes = Vec::new_in(alloc);
            if let Some(root) = build_slp_tree(&view, safe_load_start, s0, vals, lanes, elem_ty, elem_bytes, &mut nodes, alloc) {
                // Only vectorize if the tree actually contains a vector Load or ALU op (not just trivial splat store)!
                let has_work = nodes.iter().any(|n| !matches!(n, SlpNode::Splat(_)));
                if has_work {
                    for &st in group.iter().take(stores) {
                        set_at(&mut skip_store, st, true);
                    }
                    with alloc = wave_alloc { plans.push(SlpPlan {
                        last_store: at(&group, stores - 1),
                        vec_ty,
                        dst_base: base0,
                        dst_off: off0_i32,
                        dst_attr: at(view.attrs, s0),
                        nodes,
                        root,
                    }) };
                    i += stores;
                    continue;
                }
            }
            i += 1;
        }
    }

    if plans.is_empty() {
        return Ok(SlpOutput { func: view.to_func_in(alloc), stats: SlpStats::default() });
    }

    let trees_vectorized = to_u32(plans.len());
    let mut func = view.to_func_in(alloc);
    clear_code_columns(&mut func);

    let mut val_map = filled(len, NONE, &alloc);
    let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);
    let mut next_plan = 0;
    for b in 0..blocks {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        for inst in view.block(Block(to_u32(b))) {
            if let Some(plan) = plans.get(next_plan).filter(|p| p.last_store == inst) {
                next_plan += 1;
                // Emit packed 128-bit SIMD tree + single 128-bit vector store!
                let mut emitted_nodes = blaze_own::LinearGuard::new(
                    with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.nodes.len()) },
                    move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
                );
                for &node in &plan.nodes {
                    let v = match node {
                        SlpNode::Load { base, off, mem_attr } => {
                            let idx = to_u32(func.extra.len());
                            push_mapped_extra(&mut func, &val_map, base, &mut fixups);
                            func.extra.push(u32::from_ne_bytes(off.to_ne_bytes()));
                            push_inst(&mut func, Op::Load, Flags::NONE, plan.vec_ty, idx, mem_attr)
                        }
                        SlpNode::Splat(s) => {
                            push_unary_emit(&mut func, Op::Splat, plan.vec_ty, EmitVal::resolve(&val_map, s), &mut fixups)
                        }
                        SlpNode::Packed { lo, hi } => {
                            let src = EmitVal::resolve(&val_map, lo);
                            let bits = if let Some(hi) = hi {
                                let pair = Ty::vector(Scalar::I64, 2).ok_or(SimplifyError::Refused {
                                    inst, what: "cannot represent packed i64 pair",
                                })?;
                                let lo = push_unary_emit(&mut func, Op::Splat, pair, src, &mut fixups);
                                let idx = to_u32(func.extra.len());
                                func.extra.push(lo);
                                push_mapped_extra(&mut func, &val_map, hi, &mut fixups);
                                func.extra.push(1);
                                EmitVal::New(push_inst(&mut func, Op::Insert, Flags::NONE, pair, idx, 0))
                            } else {
                                src
                            };
                            push_unary_emit(&mut func, Op::Bitcast, plan.vec_ty, bits, &mut fixups)
                        }
                        SlpNode::Bin { op, flags, lhs, rhs } => {
                            push_bin(&mut func, op, flags, plan.vec_ty, at(&emitted_nodes, lhs), at(&emitted_nodes, rhs))
                        }
                    };
                    with alloc = wave_alloc { emitted_nodes.push(v) };
                }
                let idx = to_u32(func.extra.len());
                func.extra.push(at(&emitted_nodes, plan.root));
                push_mapped_extra(&mut func, &val_map, plan.dst_base, &mut fixups);
                func.extra.push(u32::from_ne_bytes(plan.dst_off.to_ne_bytes()));
                set_at(&mut val_map, inst, push_inst(&mut func, Op::Store, Flags::NONE, Ty::NONE, idx, plan.dst_attr));
                continue;
            }
            if at(&skip_store, inst) {
                continue;
            }
            let mapped = copy_remapped_with_fixups(&view, inst, &val_map, None, &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in slp_vectorize")?;

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;
    Ok(SlpOutput {
        func: cleaned,
        stats: SlpStats { trees_vectorized },
    })
}

struct MemchrPlan {
    preheader: u32,
    header: u32,
    iv_init: u32,
    bound: u32,
    base_ptr: u32,
    needle: u32,
    deref_bytes: u64,
}

/// A first-match exit can leave every later byte unread. Bound speculative loads
/// independently of the loop limit, which only guards the next scalar access.
fn memchr_extent(view: &View<'_>, ptr: u32, preheader: Block) -> Option<u64> {
    let (root, offset) = decompose_ptr_off(view, ptr, 0);
    let i = to_idx(root);
    let bytes = if view.op(i) == Op::Param {
        // Verified entry parameters occupy exactly 0..sig.params.len().
        let sig = view.sig(SigId(view.head.sig));
        let facts = view.facts(sig.params.get(i)?)?;
        if facts.bits & ParamFactsRec::DEREF_OR_NULL != 0 {
            return None;
        }
        // Dereferenceability alone permits uninitialized bytes past an early
        // match. Require a constant fill immediately before the incoming jump.
        let fill = view.block(preheader).rev().nth(1)?;
        if view.op(fill) != Op::Memset {
            return None;
        }
        let mut args = view.operands(fill);
        if args.value().0 != root {
            return None;
        }
        Fitting.const_u64(view, args.value().index())?;
        let initialized = Fitting.const_u64(view, args.value().index())?;
        facts.deref.min(initialized)
    } else if view.op(i) == Op::DataAddr {
        let r = view.refs.get(to_idx(at(view.data, i)))?;
        if RefKind::from_word(r.kind) != Some(RefKind::Data) {
            return None;
        }
        let data = view.datas.get(to_idx(r.place))?;
        if data.relocs_len != 0 {
            return None;
        }
        u64::from(data.bytes_len)
    } else {
        // A slot's size alone cannot prove the bytes after a match are initialized.
        return None;
    };
    // PtrAdd interprets even an unsigned loop index as a signed offset.
    let Ok(offset) = u64::try_from(offset) else { return None };
    let remaining = bytes.checked_sub(offset)?;
    Some(remaining.min(u64::MAX >> 1))
}

/// Recognizes a scalar `memchr` byte-search loop (`while i < n { if ptr[i] == needle { found(i); } i += 1; }`)
/// and prepends a SIMD scan of complete 64-byte chunks.
pub fn vectorize_memchr_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<MemchrOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    // The memset proving initialization must refer to the same poll's
    // parameter as the base of the saved pointer in memchr_extent.
    if blocks < 4 || view.head.ptr_bits != 64 || view.ops.contains(&Op::Suspend.to_byte()) {
        return Ok(MemchrOutput { func: view.to_func_in(alloc), stats: MemchrStats::default() });
    }

    let mut inst_block = filled(len, 0u32, &alloc);
    let mut preds: Vec<Vec<u32, A>, A> = Vec::with_capacity_in(blocks, alloc);
    for _ in 0..blocks {
        preds.push(Vec::new_in(alloc));
    }
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut inst_block, inst, b_u32);
        }
        let term = view.terminator(Block(b_u32));
        each(&view, term, |item| {
            if let Item::Edge(edge) = item {
                let tb = to_idx(edge.block);
                if let Some(p) = preds.get_mut(tb) {
                    if p.as_slice().last() != Some(&b_u32) {
                        p.push(b_u32);
                    }
                }
            }
        });
    }
    let mut found_plan: Option<MemchrPlan> = None;
    for h in 1..blocks {
        let header = to_u32(h);
        if view.block_kind(Block(header)) != BlockKind::Normal {
            continue;
        }
        let Some(&[p0, p1]) = preds.get(h).map(Vec::as_slice) else { continue };
        let (preheader, latch) = if p0 < header && p1 > header {
            (p0, p1)
        } else if p1 < header && p0 > header {
            (p1, p0)
        } else {
            continue;
        };
        let pre_term = view.terminator(Block(preheader));
        if view.op(pre_term) != Op::Jump {
            continue;
        }
        let pre_at = to_idx(at(view.data, pre_term));
        let h_params = view.params(Block(header));
        if at(view.extra, pre_at) != header || h_params.len() != 1 || at(view.extra, pre_at + 1) != 1 {
            continue;
        }
        let iv_inst = to_u32(h_params.start);
        if Ty(at(view.tys, h_params.start)) != Ty::I64 {
            continue;
        }
        let iv_init = at(view.extra, pre_at + 2);

        // Header checks `i < n` and branches to `check` vs `not_found`.
        let h_term = view.terminator(Block(header));
        if view.op(h_term) != Op::Br
            || !(h_params.end..h_term).all(|k| matches!(view.op(k), Op::Icmp | Op::Iconst | Op::IconstWide))
        {
            continue;
        }
        let hat = to_idx(at(view.data, h_term));
        let h_cv = to_idx(at(view.extra, hat));
        let check_blk = at(view.extra, hat + 1);
        let t_argc = to_idx(at(view.extra, hat + 2));
        if t_argc != 0 || view.op(h_cv) != Op::Icmp || preds.get(to_idx(check_blk)).map(Vec::len) != Some(1) {
            continue;
        }
        let hcat = to_idx(at(view.data, h_cv));
        if IntCond::from_word(at(view.extra, hcat)) != Some(IntCond::Ult) || at(view.extra, hcat + 1) != iv_inst {
            continue;
        }
        let bound = at(view.extra, hcat + 2);
        let bound_blk = at(&inst_block, to_idx(bound));
        if bound_blk == header || bound_blk == check_blk || bound_blk == latch {
            continue;
        }

        // `check_blk` loads `u8` at `PtrAdd(base_ptr, i)`, compares `== needle` (or `!=`), and branches to `latch` on miss!
        let crange = view.block(Block(check_blk));
        let cterm = crange.end - 1;
        if view.op(cterm) != Op::Br || !view.params(Block(check_blk)).is_empty() {
            continue;
        }
        let cat = to_idx(at(view.data, cterm));
        let c_cv = to_idx(at(view.extra, cat));
        let ct_blk = at(view.extra, cat + 1);
        let ct_argc = to_idx(at(view.extra, cat + 2));
        let ce_blk = at(view.extra, cat + 3 + ct_argc);
        if view.op(c_cv) != Op::Icmp {
            continue;
        }
        let ccat = to_idx(at(view.data, c_cv));
        let Some(ccond) = IntCond::from_word(at(view.extra, ccat)) else { continue };
        let step_matches = (ccond == IntCond::Eq && ce_blk == latch && ct_blk != latch)
            || (ccond == IntCond::Ne && ct_blk == latch && ce_blk != latch);
        if !step_matches {
            continue;
        }
        let (ca_u32, cb_u32) = (at(view.extra, ccat + 1), at(view.extra, ccat + 2));
        let (ca, cb) = (to_idx(ca_u32), to_idx(cb_u32));
        let (load_i, needle) = if view.op(ca) == Op::Load && at(&inst_block, ca) == check_blk {
            (ca, cb_u32)
        } else if view.op(cb) == Op::Load && at(&inst_block, cb) == check_blk {
            (cb, ca_u32)
        } else {
            continue;
        };
        if Ty(at(view.tys, load_i)) != Ty::I8 || Flags(at(view.flags, load_i)).contains(Flags::VOLATILE) {
            continue;
        }
        let needle_blk = at(&inst_block, to_idx(needle));
        if needle_blk == header || needle_blk == check_blk || needle_blk == latch {
            continue;
        }
        let lat = to_idx(at(view.data, load_i));
        let ptr_v = to_idx(at(view.extra, lat));
        let off = i32::from_ne_bytes(at(view.extra, lat + 1).to_ne_bytes());
        if off != 0 || view.op(ptr_v) != Op::PtrAdd {
            continue;
        }
        let pat = to_idx(at(view.data, ptr_v));
        let (base_ptr, idx_v) = (at(view.extra, pat), at(view.extra, pat + 1));
        let base_blk = at(&inst_block, to_idx(base_ptr));
        if idx_v != iv_inst || base_blk == header || base_blk == check_blk || base_blk == latch {
            continue;
        }

        // `latch` increments `i2 = i + 1` and jumps back to `header(i2)` (no side effects!).
        let lrange = view.block(Block(latch));
        let lterm = lrange.end - 1;
        if preds.get(to_idx(latch)).map(Vec::len) != Some(1)
            || !view.params(Block(latch)).is_empty()
            || view.op(lterm) != Op::Jump
        {
            continue;
        }
        let ljat = to_idx(at(view.data, lterm));
        if at(view.extra, ljat) != header || at(view.extra, ljat + 1) != 1 {
            continue;
        }
        let iv_next = to_idx(at(view.extra, ljat + 2));
        if view.op(iv_next) != Op::Add {
            continue;
        }
        let aat = to_idx(at(view.data, iv_next));
        let (al, ar) = (at(view.extra, aat), at(view.extra, aat + 1));
        let step1 = (al == iv_inst && ZeroIndex.const_u64(&view, to_idx(ar)) == Some(1))
            || (ar == iv_inst && ZeroIndex.const_u64(&view, to_idx(al)) == Some(1));
        if !step1 {
            continue;
        }
        // Check `check_blk` and `latch` have no side-effecting instructions other than `load_i`.
        let pure_check = (crange.start..cterm).all(|k| k == load_i || matches!(view.op(k), Op::PtrAdd | Op::Icmp | Op::Iconst));
        let pure_latch = (lrange.start..lterm).all(|k| matches!(view.op(k), Op::Add | Op::Iconst));
        if !pure_check || !pure_latch {
            continue;
        }
        let Some(deref_bytes) = memchr_extent(&view, base_ptr, Block(preheader)) else {
            continue;
        };
        if deref_bytes < 64 {
            continue;
        }

        found_plan = Some(MemchrPlan {
            preheader,
            header,
            iv_init,
            bound,
            base_ptr,
            needle,
            deref_bytes,
        });
        break;
    }

    let Some(plan) = found_plan else {
        return Ok(MemchrOutput { func: view.to_func_in(alloc), stats: MemchrStats::default() });
    };

    let (Some(vec_ty), Some(mask_ty)) = (Ty::vector(Scalar::I8, 16), Ty::vector(Scalar::I1, 16)) else {
        return Ok(MemchrOutput { func: view.to_func_in(alloc), stats: MemchrStats::default() });
    };

    // Splice 3 blocks (`vpre`, `vloop`, `vstep`) right after `plan.preheader`!
    let insert_at = to_idx(plan.preheader) + 1;
    let vpre_blk = to_u32(insert_at);
    let vloop_blk = to_u32(insert_at + 1);
    let vstep_blk = to_u32(insert_at + 2);
    let mut blk_map = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for b in 0..blocks {
        with alloc = wave_alloc { blk_map.push(if b < insert_at { to_u32(b) } else { to_u32(b + 3) }) };
    }
    let orig_hdr_new = at(&blk_map, to_idx(plan.header));

    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let mut val_map = filled(len, NONE, &alloc);
    let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));
        if b_u32 == plan.preheader {
            let term = range.end - 1;
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            let iv_init = at(&val_map, to_idx(plan.iv_init));
            let bound = at(&val_map, to_idx(plan.bound));
            let base_ptr = at(&val_map, to_idx(plan.base_ptr));
            let needle = at(&val_map, to_idx(plan.needle));
            if iv_init == NONE || bound == NONE || base_ptr == NONE || needle == NONE {
                return Ok(MemchrOutput { func: view.to_func_in(alloc), stats: MemchrStats::default() });
            }

            let extent = push_iconst(&mut func, Ty::I64, plan.deref_bytes);
            let scan_bound = push_bin(&mut func, Op::Umin, Flags::NONE, Ty::I64, bound, extent);
            let has_rem = push_icmp(&mut func, IntCond::Ult, iv_init, scan_bound);
            let rem = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, scan_bound, iv_init);
            let k64 = push_iconst(&mut func, Ty::I64, 64);
            let enough = push_icmp(&mut func, IntCond::Uge, rem, k64);
            let go_vec = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, has_rem, enough);
            push_br(&mut func, go_vec, vpre_blk, &[], orig_hdr_new, &[iv_init]);

            // --- `vpre`: hoist splats & compute `vec_end = iv_init + (rem & !63)` ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let kmask = push_iconst(&mut func, Ty::I64, !63u64);
            let vcnt = push_bin(&mut func, Op::And, Flags::NONE, Ty::I64, rem, kmask);
            let vend = push_bin(&mut func, Op::Add, Flags::NONE, Ty::I64, iv_init, vcnt);
            let vneedle = push_inst(&mut func, Op::Splat, Flags::NONE, vec_ty, needle, 0);
            let z8 = push_iconst(&mut func, Ty::I8, 0);
            let ff8 = push_iconst(&mut func, Ty::I8, 0xff);
            let vzero = push_inst(&mut func, Op::Splat, Flags::NONE, vec_ty, z8, 0);
            let vff = push_inst(&mut func, Op::Splat, Flags::NONE, vec_ty, ff8, 0);
            push_jump(&mut func, vloop_blk, &[iv_init]);

            // --- `vloop`: scan 64 bytes/iter (4x16B `ldp q, q` x2 + `4x cmeq` + `3x orr` + 1-op `umaxv.16b`!) ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let iv = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            let ptr_ty = Ty(at(view.tys, to_idx(plan.base_ptr)));
            let p = push_bin(&mut func, Op::PtrAdd, Flags::NONE, ptr_ty, base_ptr, iv);
            let mut hits = [0u32; 4];
            for (u, hit) in hits.iter_mut().enumerate() {
                let lat = to_u32(func.extra.len());
                func.extra.push(p);
                func.extra.push(to_u32(u * 16));
                let chunk = push_inst(&mut func, Op::Load, Flags::NONE, vec_ty, lat, 0);
                let vmask = push_icmp_at(&mut func, IntCond::Eq, mask_ty, chunk, vneedle, 0);
                let sat = to_u32(func.extra.len());
                func.extra.push(vmask);
                func.extra.push(vff);
                func.extra.push(vzero);
                *hit = push_inst(&mut func, Op::Select, Flags::NONE, vec_ty, sat, 0);
            }
            let [a, b, c, d] = hits;
            let h01 = push_bin(&mut func, Op::Or, Flags::NONE, vec_ty, a, b);
            let h23 = push_bin(&mut func, Op::Or, Flags::NONE, vec_ty, c, d);
            let hall = push_bin(&mut func, Op::Or, Flags::NONE, vec_ty, h01, h23);
            let any = push_inst(&mut func, Op::ReduceUmax, Flags::NONE, Ty::I8, hall, 0);
            let matched = push_icmp(&mut func, IntCond::Ne, any, z8);
            push_br(&mut func, matched, orig_hdr_new, &[iv], vstep_blk, &[]);

            // --- `vstep`: advance by 64 bytes ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let iv_next = push_bin(&mut func, Op::Add, Flags::NONE, Ty::I64, iv, k64);
            let keep = push_icmp(&mut func, IntCond::Ult, iv_next, vend);
            push_br(&mut func, keep, vloop_blk, &[iv_next], orig_hdr_new, &[iv_next]);
        } else {
            for inst in range {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
        }
    }

    for &fix in &fixups {
        match fix {
            ValFixup::Data { inst, old_val } => {
                let m = at(&val_map, to_idx(old_val));
                if m == NONE {
                    return Err(SimplifyError::Refused { inst, what: "unmapped operand in vectorize_memchr" });
                }
                set_at(&mut func.data, inst, m);
            }
            ValFixup::Extra { pos, old_val } => {
                let m = at(&val_map, to_idx(old_val));
                if m == NONE {
                    return Err(SimplifyError::Refused { inst: pos, what: "unmapped operand in vectorize_memchr" });
                }
                set_at(&mut func.extra, pos, m);
            }
        }
    }

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(MemchrOutput {
        func,
        stats: MemchrStats { loops_vectorized: 1 },
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use super::*;
    use crate::{
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{Conv, MemAttrsRec},
    };

    fn pack_binary<const N: usize>(ty: Ty, op: Op, offsets: [i32; N]) -> SlpOutput<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let dst = b.param(Ty::PTR);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let vals = offsets.map(|off| {
            let va = b.load(ty, Flags::NONE, pa, off, MemAttrs::aligned(4));
            let vb = b.load(ty, Flags::NONE, pb, off, MemAttrs::aligned(4));
            b.binary(op, Flags::NONE, va, vb)
        });
        for (off, val) in offsets.into_iter().zip(vals) {
            b.store(Flags::NONE, val, dst, off, MemAttrs::aligned(4));
        }
        b.ret(&[]);
        let func = b.finish_checked().unwrap();
        slp_vectorize(func.view(), TestHeap).unwrap()
    }

    #[test]
    fn slp_keeps_the_saved_destination_across_suspend() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let [entry, resume, cancel] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let state = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let offset = b.iconst(Ty::I64, 8);
        let saved = b.ptr_add(Flags::NONE, dst, offset);
        b.suspend(0, resume, cancel, &[]);
        b.begin(resume);
        let words = [0, 8].map(|off| b.load(Ty::I64, Flags::NONE, state, off, MemAttrs::default()));
        for (off, word) in [0, 8].into_iter().zip(words) {
            b.store(Flags::NONE, word, saved, off, MemAttrs::default());
        }
        b.ret(&[]);
        b.begin(cancel);
        b.cancelled();
        let f = b.finish_checked().unwrap();
        assert_eq!(slp_vectorize(f.view(), TestHeap).unwrap().stats.trees_vectorized, 0);
    }

    #[test]
    fn slp_packed_f32_pair_stores_require_exact_shifts_and_no_intervening_read() {
        for (shift, read, expected) in [(32, false, 1), (31, false, 0), (32, true, 0)] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::F32)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let delta = b.param(Ty::F32);
            let k = b.iconst(Ty::I64, shift);
            let mask = b.iconst(Ty::I64, 0xffff_ffff);
            let words = [0, 8].map(|off| {
                let word = b.load(Ty::I64, Flags::NONE, ptr, off, MemAttrs::aligned(3));
                let top = b.binary(Op::Lshr, Flags::NONE, word, k);
                let [lo, hi] = [word, top].map(|bits| {
                    let lane = b.convert(Op::Trunc, Flags::NONE, Ty::I32, bits);
                    let x = b.convert(Op::Bitcast, Flags::NONE, Ty::F32, lane);
                    let y = b.binary(Op::Fadd, Flags::NONE, x, delta);
                    let raw = b.convert(Op::Bitcast, Flags::NONE, Ty::I32, y);
                    b.convert(Op::Sext, Flags::NONE, Ty::I64, raw)
                });
                let low = b.binary(Op::And, Flags::NONE, mask, lo);
                let high = b.binary(Op::Shl, Flags::NONE, hi, k);
                b.binary(Op::Or, Flags::NONE, high, low)
            });
            b.store(Flags::NONE, words[0], ptr, 0, MemAttrs::aligned(3));
            if read {
                b.load(Ty::I64, Flags::VOLATILE, ptr, 0, MemAttrs::aligned(3));
            }
            b.store(Flags::NONE, words[1], ptr, 8, MemAttrs::aligned(3));
            b.ret(&[]);
            let f = b.finish_checked().unwrap();
            let out = slp_vectorize(f.view(), TestHeap).unwrap();
            let v = out.func.view();
            verify::verify_in(v, TestHeap).unwrap();
            assert_eq!(out.stats.trees_vectorized, expected);
            let vec_ty = Ty::vector(Scalar::F32, 4).unwrap();
            assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::Fadd && Ty(v.tys[i]) == vec_ty).count(), to_idx(expected));
            assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::Store).count(), 2 - to_idx(expected));
            assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::Load).count(), if read { 3 } else { 2 });
        }
    }

    #[test]
    fn slp_packed_i128_store_combines_two_wrapping_i64_adds() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let delta = b.param(Ty::I64);
        let bits = b.load(Ty::I128, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
        let k = b.iconst(Ty::I128, 64);
        let top = b.binary(Op::Ashr, Flags::NONE, bits, k);
        let [lo, hi] = [bits, top].map(|x| {
            let lane = b.convert(Op::Trunc, Flags::NONE, Ty::I64, x);
            let y = b.binary(Op::Add, Flags::NONE, lane, delta);
            b.convert(Op::Zext, Flags::NONE, Ty::I128, y)
        });
        let shifted = b.binary(Op::Shl, Flags::NONE, hi, k);
        let packed = b.binary(Op::Or, Flags::NONE, lo, shifted);
        b.store(Flags::NONE, packed, ptr, 0, MemAttrs::aligned(3));
        b.ret(&[]);
        let f = b.finish_checked().unwrap();
        let out = slp_vectorize(f.view(), TestHeap).unwrap();
        let v = out.func.view();
        verify::verify_in(v, TestHeap).unwrap();
        assert_eq!(out.stats.trees_vectorized, 1);
        let vec_ty = Ty::vector(Scalar::I64, 2).unwrap();
        assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::Add && Ty(v.tys[i]) == vec_ty).count(), 1);
        assert!((0..v.len()).all(|i| !matches!(v.op(i), Op::Shl | Op::Ashr | Op::Or | Op::Trunc | Op::Zext)));
    }

    #[test]
    fn slp_packs_straight_line_4x_f32_vector_add_into_single_128b_simd() {
        let out = pack_binary(Ty::F32, Op::Fadd, [0, 4, 8, 12]);
        assert_eq!(out.stats.trees_vectorized, 1);
        let vloads = (0..out.func.view().len())
            .filter(|&i| out.func.view().op(i) == Op::Load && Ty(out.func.view().tys[i]).is_vector())
            .count();
        assert_eq!(vloads, 2, "expected 2 packed 128-bit vector loads!");
        let vadds = (0..out.func.view().len())
            .filter(|&i| out.func.view().op(i) == Op::Fadd && Ty(out.func.view().tys[i]).is_vector())
            .count();
        assert_eq!(vadds, 1, "expected 1 packed 128-bit vector fadd!");
    }

    #[test]
    fn slp_packs_i32x4_mul() {
        let out = pack_binary(Ty::I32, Op::Mul, [0, 4, 8, 12]);
        assert_eq!(out.stats.trees_vectorized, 1);
        let view = out.func.view();
        let packed = Ty::vector(Scalar::I32, 4).unwrap();
        let mut muls = (0..view.len()).filter(|&i| view.op(i) == Op::Mul);
        assert_eq!(Ty(view.tys[muls.next().unwrap()]), packed);
        assert_eq!(muls.next(), None);
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Store).count(), 1);
    }

    #[test]
    fn slp_keeps_i64x2_mul_scalar() {
        let out = pack_binary(Ty::I64, Op::Mul, [0, 8]);
        assert_eq!(out.stats.trees_vectorized, 0);
        let view = out.func.view();
        assert!((0..view.len()).all(|i| !Ty(view.tys[i]).is_vector()));
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Mul).count(), 2);
    }

    #[test]
    fn decompose_ptr_off_sign_extends_i32() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let minus_four = b.iconst(Ty::I32, 0xffff_fffc);
        let before = b.ptr_add(Flags::NONE, ptr, minus_four);
        b.ret(&[before]);
        let func = b.finish_checked().unwrap();
        assert_eq!(decompose_ptr_off(&func.view(), before.0, 1), (ptr.0, -3));
    }

    fn byte_search(
        deref: u64,
        bits: u8,
        offset: u32,
        initialized: u64,
        volatile_header: bool,
    ) -> MemchrOutput<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let mut base = Param::of(Ty::PTR);
        base.facts.deref = deref;
        base.facts.bits = bits;
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[base, Param::of(Ty::I64), Param::of(Ty::I8)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, hdr, check, step, found, not_found] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let root = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let needle = b.param(Ty::I8);
        let ptr = if offset == 0 {
            root
        } else {
            let by = b.iconst(Ty::I32, u128::from(offset));
            b.ptr_add(Flags::NONE, root, by)
        };
        let z = b.iconst(Ty::I64, 0);
        if initialized != 0 {
            let byte = b.iconst(Ty::I8, 0);
            let len = b.iconst(Ty::I64, u128::from(initialized));
            b.bulk(Op::Memset, Flags::NONE, root, byte, len, MemAttrs::default());
        }
        b.jump((hdr, &[z]));
        b.begin(hdr);
        let i = b.param(Ty::I64);
        if volatile_header {
            b.load(Ty::I8, Flags::VOLATILE, ptr, 0, MemAttrs::default());
        }
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (check, &[]), (not_found, &[]));
        b.begin(check);
        let p = b.ptr_add(Flags::NONE, ptr, i);
        let attrs = MemAttrs { bits: MemAttrsRec::NOUNDEF, ..MemAttrs::default() };
        let ch = b.load(Ty::I8, Flags::NONE, p, 0, attrs);
        let eq = b.icmp(IntCond::Eq, ch, needle);
        b.br(Flags::NONE, eq, (found, &[]), (step, &[]));
        b.begin(step);
        let one = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i2]));
        b.begin(found);
        b.ret(&[i]);
        b.begin(not_found);
        b.ret(&[n]);
        let func = b.finish_checked().unwrap();
        vectorize_memchr_loops(func.view(), TestHeap).unwrap()
    }

    #[test]
    fn memchr_idiom_vectorizes_scalar_byte_search_loop() {
        let out = byte_search(72, 0, 8, 80, false);
        assert_eq!(out.stats.loops_vectorized, 1);
        let v = out.func.view();
        assert!((0..v.len()).any(|k| v.op(k) == Op::ReduceUmax));
        let clamp = (0..v.len()).find(|&k| v.op(k) == Op::Umin).unwrap();
        let rhs = v.extra[to_idx(v.data[clamp]) + 1];
        assert_eq!(Fitting.const_u64(&v, to_idx(rhs)), Some(64));
        let mut chunks = 0;
        for k in (0..v.len()).filter(|&k| v.op(k) == Op::Load) {
            if Ty(v.tys[k]).is_vector() {
                assert_eq!(v.attrs[k], 0);
                chunks += 1;
            } else {
                assert_eq!(v.mem_attrs(k).unwrap().bits, MemAttrsRec::NOUNDEF);
            }
        }
        assert_eq!(chunks, 4);
    }

    #[test]
    fn memchr_preserves_header_side_effects() {
        assert_eq!(byte_search(64, 0, 0, 64, true).stats.loops_vectorized, 0);
    }

    #[test]
    fn memchr_requires_a_readable_chunk_from_the_actual_base() {
        for (bytes, bits, offset, initialized) in [
            (0, 0, 0, 64),
            (63, 0, 0, 64),
            (64, ParamFactsRec::DEREF_OR_NULL, 0, 64),
            (64, 0, 1, 65),
            (64, 0, u32::MAX, 64),
            (64, 0, 0, 0),
            (72, 0, 8, 71),
        ] {
            assert_eq!(byte_search(bytes, bits, offset, initialized, false).stats.loops_vectorized, 0);
        }
    }
}
