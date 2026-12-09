//! Deterministic Simulation Tests (DST) and planted-bug controls for the Stage B CPU
//! optimization pipeline (`egraph_bce`, `cpu_autovec`, `pgo_inline_outline`).
//!
//! Includes a zero-`std`, zero-`unsafe` Stage B fixture reference evaluator supporting scalar
//! integer/float ops, 128-bit `NEON` and 256-bit `AVX2` vectors, vector loads/stores,
//! reductions, exact trap codes, and direct calls.

use core::fmt;

use blaze_lir::builder::{Builder, MemAttrs, Param, Variadic};
use blaze_lir::eval::{Outcome as LirOutcome, Val as LirVal, run_in as lir_run_in};
use blaze_lir::func::{BlockKind, Conv, RefId, RefKind};
use blaze_lir::{Block, Flags, Func, IntCond, Op, Ty, Value, View};
use blaze_own::cap::Vec;
use blaze_own::testing::heap;
use blaze_own::{Alloc, DropWith};
use blaze_sim::{Broken, Config, Planted, Tape};

use super::cpu_autovec::{
    AutovecFuel, IgnoreRawDependencePlant, NoAutovecPlant, PresburgerDependenceOracle,
    TargetSimdWidth, vectorize_stage_b, vectorize_stage_b_with_policy,
};
use super::egraph_bce::{
    EgraphBceFuel, LeakColorAcrossBranches, NoBcePlant, UnsoundBcePlant,
    optimize_egraph_and_bce_with_policy,
};
use super::pgo_inline_outline::{
    BlockWeight, BranchWeight, CallSiteWeight, CalleeInfo, CalleeProvider, NoCallees,
    PgoInlineOutlineConfig, PgoProfileView, SliceCalleeProvider,
};
use super::{
    OptLevel, StageBOptConfig, const_float_of, const_int_of, eval_fcmp_f64, eval_icmp, guard_vec,
    optimize_stage_b_pipeline, sign_extend, width_mask,
};

// ---------------------------------------------------------------------------
// Stage B Reference Evaluator (Scalar + NEON 128-bit + AVX2 256-bit)
// ---------------------------------------------------------------------------

const MAX_EVAL_STEPS: u64 = 250_000;
const MAX_CALL_DEPTH: u32 = 16;
const BUF_STRIDE_ADDR: u64 = 0x0001_0000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SimVal {
    Scalar(u128),
    Ptr { buf: u32, offset: i64 },
    Vec { bytes: [u8; 32], ty: Ty },
    Uninit,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum EvalOutcome {
    Returned([u128; 2], usize),
    Trapped(u32),
    Unreachable,
    OutOfBounds,
    OutOfFuel,
    EvalFailed(&'static str),
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct EvalReport {
    outcome: EvalOutcome,
    vec_ops_executed: u64,
}

struct MemBuffer {
    bytes: Vec<u8>,
}

struct EvalMem<'a> {
    alloc: Alloc<'a>,
    bufs: Vec<MemBuffer>,
}

impl<'a> EvalMem<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { alloc, bufs: with alloc = alloc { Vec::new() } }
    }

    fn alloc_buf(&mut self, len: usize) -> u32 {
        let id = self.bufs.len() as u32;
        let alloc = self.alloc;
        with alloc = alloc {
            self.bufs.push(MemBuffer { bytes: Vec::from_elem(0u8, len) });
        }
        id
    }

    fn alloc_i32_slice(&mut self, elems: &[i32]) -> u32 {
        let id = self.alloc_buf(elems.len() * 4);
        let dst = &mut self.bufs[id as usize].bytes;
        for (i, &v) in elems.iter().enumerate() {
            let b = v.to_le_bytes();
            dst[i * 4..i * 4 + 4].copy_from_slice(&b);
        }
        id
    }

    fn alloc_i64_slice(&mut self, elems: &[i64]) -> u32 {
        let id = self.alloc_buf(elems.len() * 8);
        let dst = &mut self.bufs[id as usize].bytes;
        for (i, &v) in elems.iter().enumerate() {
            let b = v.to_le_bytes();
            dst[i * 8..i * 8 + 8].copy_from_slice(&b);
        }
        id
    }

    fn alloc_f32_slice(&mut self, elems: &[f32]) -> u32 {
        let id = self.alloc_buf(elems.len() * 4);
        let dst = &mut self.bufs[id as usize].bytes;
        for (i, &v) in elems.iter().enumerate() {
            let b = v.to_bits().to_le_bytes();
            dst[i * 4..i * 4 + 4].copy_from_slice(&b);
        }
        id
    }

    fn read_bytes(&self, buf: u32, offset: i64, len: usize) -> Option<&[u8]> {
        let b = self.bufs.get(buf as usize)?;
        let start = usize::try_from(offset).ok()?;
        let end = start.checked_add(len)?;
        b.bytes.as_slice().get(start..end)
    }

    fn write_bytes(&mut self, buf: u32, offset: i64, data: &[u8]) -> bool {
        let index = buf as usize;
        if index >= self.bufs.len() {
            return false;
        }
        let b = &mut self.bufs[index];
        let Ok(start) = usize::try_from(offset) else {
            return false;
        };
        let Some(end) = start.checked_add(data.len()) else {
            return false;
        };
        if end > b.bytes.len() {
            return false;
        }
        b.bytes.as_mut_slice()[start..end].copy_from_slice(data);
        true
    }

    fn ptr_addr(buf: u32, offset: i64) -> u64 {
        let base = u64::from(buf + 1).wrapping_mul(BUF_STRIDE_ADDR);
        base.wrapping_add(offset as u64)
    }

    fn free(mut self) {
        let alloc = self.alloc;
        while let Some(buf) = self.bufs.pop() {
            buf.bytes.drop_with(alloc);
        }
        self.bufs.drop_with(alloc);
    }
}

fn eval_int_bin(op: Op, a: u128, b: u128, width: u32) -> Result<u128, u32> {
    let m = width_mask(width);
    let ua = a & m;
    let ub = b & m;
    let sa = sign_extend(ua, width);
    let sb = sign_extend(ub, width);
    let res = match op {
        Op::Add => ua.wrapping_add(ub),
        Op::Sub => ua.wrapping_sub(ub),
        Op::Mul => ua.wrapping_mul(ub),
        Op::Udiv => {
            if ub == 0 {
                return Err(0);
            }
            ua / ub
        }
        Op::Urem => {
            if ub == 0 {
                return Err(0);
            }
            ua % ub
        }
        Op::Sdiv => {
            let min_s = if width >= 128 { i128::MIN } else { -(1i128 << (width - 1)) };
            if sb == 0 || (sa == min_s && sb == -1) {
                return Err(0);
            }
            (sa / sb) as u128
        }
        Op::Srem => {
            let min_s = if width >= 128 { i128::MIN } else { -(1i128 << (width - 1)) };
            if sb == 0 || (sa == min_s && sb == -1) {
                return Err(0);
            }
            (sa % sb) as u128
        }
        Op::And => ua & ub,
        Op::Or => ua | ub,
        Op::Xor => ua ^ ub,
        Op::Shl => ua.wrapping_shl((ub as u32) & (width - 1)),
        Op::Lshr => ua.wrapping_shr((ub as u32) & (width - 1)),
        Op::Ashr => (sa.wrapping_shr((ub as u32) & (width - 1))) as u128,
        Op::Umin => ua.min(ub),
        Op::Umax => ua.max(ub),
        Op::Smin => sa.min(sb) as u128,
        Op::Smax => sa.max(sb) as u128,
        _ => return Err(u32::MAX),
    };
    Ok(res & m)
}

fn eval_float_bin(op: Op, ty: Ty, a_bits: u128, b_bits: u128) -> Result<u128, &'static str> {
    if ty == Ty::F32 {
        let a = f32::from_bits(a_bits as u32);
        let b = f32::from_bits(b_bits as u32);
        let r = match op {
            Op::Fadd => a + b,
            Op::Fsub => a - b,
            Op::Fmul => a * b,
            Op::Fdiv => a / b,
            Op::FminNum => a.min(b),
            Op::FmaxNum => a.max(b),
            _ => return Err("unsupported f32 binary op"),
        };
        Ok(u128::from(r.to_bits()))
    } else if ty == Ty::F64 {
        let a = f64::from_bits(a_bits as u64);
        let b = f64::from_bits(b_bits as u64);
        let r = match op {
            Op::Fadd => a + b,
            Op::Fsub => a - b,
            Op::Fmul => a * b,
            Op::Fdiv => a / b,
            Op::FminNum => a.min(b),
            Op::FmaxNum => a.max(b),
            _ => return Err("unsupported f64 binary op"),
        };
        Ok(u128::from(r.to_bits()))
    } else {
        Err("unsupported float type")
    }
}

fn read_lane(bytes: &[u8; 32], lane: usize, lane_bytes: usize) -> u128 {
    let start = lane * lane_bytes;
    let mut acc = 0u128;
    for i in (0..lane_bytes).rev() {
        acc = (acc << 8) | u128::from(bytes[start + i]);
    }
    acc
}

fn write_lane(bytes: &mut [u8; 32], lane: usize, lane_bytes: usize, val: u128) {
    let start = lane * lane_bytes;
    for i in 0..lane_bytes {
        bytes[start + i] = ((val >> (i * 8)) & 0xff) as u8;
    }
}

fn eval_stage_b<C: CalleeProvider>(
    view: View<'_>,
    args: &[SimVal],
    mem: &mut EvalMem<'_>,
    callees: &C,
    depth: u32,
    alloc: Alloc<'_>,
) -> EvalReport {
    let fail = |why: &'static str, vops: u64| EvalReport {
        outcome: EvalOutcome::EvalFailed(why),
        vec_ops_executed: vops,
    };
    if depth > MAX_CALL_DEPTH {
        return EvalReport { outcome: EvalOutcome::OutOfFuel, vec_ops_executed: 0 };
    }
    let n_insts = view.len();
    let mut vals = guard_vec(
        with alloc = alloc { Vec::from_elem(SimVal::Uninit, n_insts) },
        alloc,
    );
    let mut slot_bufs = guard_vec(
        with alloc = alloc { Vec::with_capacity(view.slots.len()) },
        alloc,
    );
    for slot in view.slots {
        let id = mem.alloc_buf(slot.size as usize);
        with alloc = alloc {
            slot_bufs.push(id);
        }
    }

    let entry_params = view.params(Block(0));
    if args.len() != entry_params.len() {
        return fail("argument count mismatch", 0);
    }
    for (k, p) in entry_params.enumerate() {
        vals[p] = args[k];
    }

    let mut cur_block = 0u32;
    let mut fuel = MAX_EVAL_STEPS;
    let mut vec_ops_executed = 0u64;
    let mut edge_scratch = guard_vec(with alloc = alloc { Vec::new() }, alloc);

    loop {
        let range = view.block(Block(cur_block));
        let p_end = view.params(Block(cur_block)).end;
        let mut transferred = false;
        for inst in p_end..range.end {
            if fuel == 0 {
                return EvalReport { outcome: EvalOutcome::OutOfFuel, vec_ops_executed };
            }
            fuel -= 1;

            let op = view.op(inst);
            let ty = view.ty(Value(inst as u32));
            let mut o = view.operands(inst);

            match op {
                Op::Iconst | Op::IconstWide => {
                    if let Some((c, _)) = const_int_of(view, inst) {
                        vals[inst] = SimVal::Scalar(c);
                    }
                }
                Op::Fconst | Op::FconstWide => {
                    if let Some((bits, _)) = const_float_of(view, inst) {
                        vals[inst] = SimVal::Scalar(bits);
                    }
                }
                Op::Uninit => vals[inst] = SimVal::Uninit,
                Op::SlotAddr => {
                    let s = o.slot();
                    vals[inst] = SimVal::Ptr { buf: slot_bufs[s.index()], offset: 0 };
                }
                Op::Assume => {
                    let SimVal::Scalar(cond) = vals[o.value().index()] else {
                        return fail("assume of non-scalar", vec_ops_executed);
                    };
                    if cond == 0 {
                        return fail("violated assume", vec_ops_executed);
                    }
                }
                Op::SlotLive | Op::SlotDead => {}
                Op::PtrAdd => {
                    let p = vals[o.value().index()];
                    let off_v = o.value();
                    let off_w = view.ty(off_v).bits(view.head.ptr_bits);
                    let SimVal::Ptr { buf, offset } = p else {
                        return fail("ptr_add non-ptr", vec_ops_executed);
                    };
                    let SimVal::Scalar(raw_off) = vals[off_v.index()] else {
                        return fail("ptr_add non-scalar offset", vec_ops_executed);
                    };
                    let delta = sign_extend(raw_off, off_w) as i64;
                    vals[inst] = SimVal::Ptr { buf, offset: offset.wrapping_add(delta) };
                }
                Op::PtrAddr => {
                    let SimVal::Ptr { buf, offset } = vals[o.value().index()] else {
                        return fail("ptr_addr non-ptr", vec_ops_executed);
                    };
                    vals[inst] = SimVal::Scalar(u128::from(EvalMem::ptr_addr(buf, offset)));
                }
                Op::Load => {
                    let p = vals[o.value().index()];
                    let imm_off = i64::from(o.offset());
                    let SimVal::Ptr { buf, offset } = p else {
                        return fail("load non-ptr", vec_ops_executed);
                    };
                    let total_off = offset.wrapping_add(imm_off);
                    let bits = ty.bits(view.head.ptr_bits);
                    if ty.is_vector() && bits > 256 {
                        return fail("vector load wider than 256 bits", vec_ops_executed);
                    }
                    let byte_len = bits.div_ceil(8) as usize;
                    let Some(slice) = mem.read_bytes(buf, total_off, byte_len) else {
                        return EvalReport { outcome: EvalOutcome::OutOfBounds, vec_ops_executed };
                    };
                    if ty.is_vector() {
                        let mut bytes = [0u8; 32];
                        bytes[..byte_len].copy_from_slice(slice);
                        vals[inst] = SimVal::Vec { bytes, ty };
                        vec_ops_executed += 1;
                    } else {
                        let mut acc = 0u128;
                        for &b in slice.iter().rev() {
                            acc = (acc << 8) | u128::from(b);
                        }
                        vals[inst] = SimVal::Scalar(acc & width_mask(bits));
                    }
                }
                Op::Store => {
                    let stored_v = o.value();
                    let p = vals[o.value().index()];
                    let imm_off = i64::from(o.offset());
                    let SimVal::Ptr { buf, offset } = p else {
                        return fail("store non-ptr", vec_ops_executed);
                    };
                    let total_off = offset.wrapping_add(imm_off);
                    let sty = view.ty(stored_v);
                    let bits = sty.bits(view.head.ptr_bits);
                    if sty.is_vector() && bits > 256 {
                        return fail("vector store wider than 256 bits", vec_ops_executed);
                    }
                    let byte_len = bits.div_ceil(8) as usize;
                    let mut tmp = [0u8; 32];
                    match vals[stored_v.index()] {
                        SimVal::Scalar(val_bits) => {
                            let masked = val_bits & width_mask(bits);
                            for i in 0..byte_len {
                                tmp[i] = ((masked >> (i * 8)) & 0xff) as u8;
                            }
                        }
                        SimVal::Vec { bytes, .. } => {
                            tmp[..byte_len].copy_from_slice(&bytes[..byte_len]);
                            vec_ops_executed += 1;
                        }
                        _ => return fail("store uninit or ptr", vec_ops_executed),
                    }
                    if !mem.write_bytes(buf, total_off, &tmp[..byte_len]) {
                        return EvalReport { outcome: EvalOutcome::OutOfBounds, vec_ops_executed };
                    }
                }
                Op::Add
                | Op::Sub
                | Op::Mul
                | Op::Udiv
                | Op::Sdiv
                | Op::Urem
                | Op::Srem
                | Op::And
                | Op::Or
                | Op::Xor
                | Op::Shl
                | Op::Lshr
                | Op::Ashr
                | Op::Umin
                | Op::Umax
                | Op::Smin
                | Op::Smax => {
                    let va = vals[o.value().index()];
                    let vb = vals[o.value().index()];
                    if ty.is_vector() {
                        if ty.bits(view.head.ptr_bits) > 256 {
                            return fail("vector op wider than 256 bits", vec_ops_executed);
                        }
                        let (SimVal::Vec { bytes: ba, .. }, SimVal::Vec { bytes: bb, .. }) =
                            (va, vb)
                        else {
                            return fail("vector binop non-vector operand", vec_ops_executed);
                        };
                        let lanes = ty.lanes() as usize;
                        let lw = ty.elem().bits(view.head.ptr_bits);
                        if lw < 8 || lw % 8 != 0 {
                            return fail("sub-byte vector lane", vec_ops_executed);
                        }
                        let lb = (lw / 8) as usize;
                        let mut out = [0u8; 32];
                        for l in 0..lanes {
                            let la = read_lane(&ba, l, lb);
                            let lb_v = read_lane(&bb, l, lb);
                            let Ok(r) = eval_int_bin(op, la, lb_v, lw) else {
                                return EvalReport {
                                    outcome: EvalOutcome::Trapped(0),
                                    vec_ops_executed,
                                };
                            };
                            write_lane(&mut out, l, lb, r);
                        }
                        vals[inst] = SimVal::Vec { bytes: out, ty };
                        vec_ops_executed += 1;
                    } else {
                        let (SimVal::Scalar(a), SimVal::Scalar(b)) = (va, vb) else {
                            return fail("scalar binop non-scalar", vec_ops_executed);
                        };
                        let w = ty.bits(view.head.ptr_bits);
                        match eval_int_bin(op, a, b, w) {
                            Ok(r) => vals[inst] = SimVal::Scalar(r),
                            Err(code) => {
                                return EvalReport {
                                    outcome: EvalOutcome::Trapped(code),
                                    vec_ops_executed,
                                };
                            }
                        }
                    }
                }
                Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum => {
                    let va = vals[o.value().index()];
                    let vb = vals[o.value().index()];
                    if ty.is_vector() {
                        if ty.bits(view.head.ptr_bits) > 256 {
                            return fail("vector float op wider than 256 bits", vec_ops_executed);
                        }
                        let (SimVal::Vec { bytes: ba, .. }, SimVal::Vec { bytes: bb, .. }) =
                            (va, vb)
                        else {
                            return fail("vector float binop non-vector", vec_ops_executed);
                        };
                        let lanes = ty.lanes() as usize;
                        let lane_ty = ty.lane();
                        let lb = (lane_ty.bits(view.head.ptr_bits) / 8) as usize;
                        let mut out = [0u8; 32];
                        for l in 0..lanes {
                            let la = read_lane(&ba, l, lb);
                            let lb_v = read_lane(&bb, l, lb);
                            let Ok(r) = eval_float_bin(op, lane_ty, la, lb_v) else {
                                return fail("unsupported vector float op", vec_ops_executed);
                            };
                            write_lane(&mut out, l, lb, r);
                        }
                        vals[inst] = SimVal::Vec { bytes: out, ty };
                        vec_ops_executed += 1;
                    } else {
                        let (SimVal::Scalar(a), SimVal::Scalar(b)) = (va, vb) else {
                            return fail("scalar float binop non-scalar", vec_ops_executed);
                        };
                        let Ok(r) = eval_float_bin(op, ty, a, b) else {
                            return fail("unsupported scalar float op", vec_ops_executed);
                        };
                        vals[inst] = SimVal::Scalar(r);
                    }
                }
                Op::Neg => {
                    let SimVal::Scalar(a) = vals[o.value().index()] else {
                        return fail("neg non-scalar", vec_ops_executed);
                    };
                    let w = ty.bits(view.head.ptr_bits);
                    vals[inst] = SimVal::Scalar(a.wrapping_neg() & width_mask(w));
                }
                Op::Not => {
                    let SimVal::Scalar(a) = vals[o.value().index()] else {
                        return fail("not non-scalar", vec_ops_executed);
                    };
                    let w = ty.bits(view.head.ptr_bits);
                    vals[inst] = SimVal::Scalar((!a) & width_mask(w));
                }
                Op::Zext | Op::Trunc => {
                    let SimVal::Scalar(a) = vals[o.value().index()] else {
                        return fail("zext/trunc non-scalar", vec_ops_executed);
                    };
                    let w = ty.bits(view.head.ptr_bits);
                    vals[inst] = SimVal::Scalar(a & width_mask(w));
                }
                Op::Sext => {
                    let sv = o.value();
                    let SimVal::Scalar(a) = vals[sv.index()] else {
                        return fail("sext non-scalar", vec_ops_executed);
                    };
                    let from_w = view.ty(sv).bits(view.head.ptr_bits);
                    let to_w = ty.bits(view.head.ptr_bits);
                    vals[inst] =
                        SimVal::Scalar((sign_extend(a, from_w) as u128) & width_mask(to_w));
                }
                Op::Icmp => {
                    let cond = o.int_cond();
                    let av = o.value();
                    let bv = o.value();
                    let a_ty = view.ty(av);
                    let w = a_ty.bits(view.head.ptr_bits);
                    let (SimVal::Scalar(a), SimVal::Scalar(b)) =
                        (vals[av.index()], vals[bv.index()])
                    else {
                        return fail("icmp non-scalar", vec_ops_executed);
                    };
                    vals[inst] = SimVal::Scalar(u128::from(eval_icmp(cond, a, b, w)));
                }
                Op::Fcmp => {
                    let cond = o.float_cond();
                    let av = o.value();
                    let bv = o.value();
                    let a_ty = view.ty(av);
                    let (SimVal::Scalar(a), SimVal::Scalar(b)) =
                        (vals[av.index()], vals[bv.index()])
                    else {
                        return fail("fcmp non-scalar", vec_ops_executed);
                    };
                    let (fa, fb) = if a_ty == Ty::F32 {
                        (f64::from(f32::from_bits(a as u32)), f64::from(f32::from_bits(b as u32)))
                    } else {
                        (f64::from_bits(a as u64), f64::from_bits(b as u64))
                    };
                    vals[inst] = SimVal::Scalar(u128::from(eval_fcmp_f64(cond, fa, fb)));
                }
                Op::Select => {
                    let SimVal::Scalar(c) = vals[o.value().index()] else {
                        return fail("select non-scalar cond", vec_ops_executed);
                    };
                    let a = vals[o.value().index()];
                    let b = vals[o.value().index()];
                    vals[inst] = if c != 0 { a } else { b };
                }
                Op::Splat => {
                    let SimVal::Scalar(x) = vals[o.value().index()] else {
                        return fail("splat non-scalar", vec_ops_executed);
                    };
                    if ty.bits(view.head.ptr_bits) > 256 {
                        return fail("splat wider than 256 bits", vec_ops_executed);
                    }
                    let lanes = ty.lanes() as usize;
                    let lb = (ty.elem().bits(view.head.ptr_bits) / 8) as usize;
                    let mut out = [0u8; 32];
                    for l in 0..lanes {
                        write_lane(&mut out, l, lb, x);
                    }
                    vals[inst] = SimVal::Vec { bytes: out, ty };
                    vec_ops_executed += 1;
                }
                Op::Insert => {
                    let vv = vals[o.value().index()];
                    let SimVal::Scalar(x) = vals[o.value().index()] else {
                        return fail("insert non-scalar", vec_ops_executed);
                    };
                    let lane = o.imm() as usize;
                    let lb = (ty.elem().bits(view.head.ptr_bits) / 8) as usize;
                    let mut out = match vv {
                        SimVal::Vec { bytes, .. } => bytes,
                        SimVal::Uninit => [0u8; 32],
                        _ => return fail("insert non-vector", vec_ops_executed),
                    };
                    write_lane(&mut out, lane, lb, x);
                    vals[inst] = SimVal::Vec { bytes: out, ty };
                    vec_ops_executed += 1;
                }
                Op::Extract => {
                    let SimVal::Vec { bytes, ty: vty } = vals[o.value().index()] else {
                        return fail("extract non-vector", vec_ops_executed);
                    };
                    let lane = o.imm() as usize;
                    let lb = (vty.elem().bits(view.head.ptr_bits) / 8) as usize;
                    vals[inst] = SimVal::Scalar(read_lane(&bytes, lane, lb));
                    vec_ops_executed += 1;
                }
                Op::ReduceAdd
                | Op::ReduceMul
                | Op::ReduceAnd
                | Op::ReduceOr
                | Op::ReduceXor
                | Op::ReduceUmin
                | Op::ReduceUmax
                | Op::ReduceSmin
                | Op::ReduceSmax => {
                    let SimVal::Vec { bytes, ty: vty } = vals[o.value().index()] else {
                        return fail("reduce non-vector", vec_ops_executed);
                    };
                    let lanes = vty.lanes() as usize;
                    let lw = vty.elem().bits(view.head.ptr_bits);
                    let lb = (lw / 8) as usize;
                    let bin_op = match op {
                        Op::ReduceAdd => Op::Add,
                        Op::ReduceMul => Op::Mul,
                        Op::ReduceAnd => Op::And,
                        Op::ReduceOr => Op::Or,
                        Op::ReduceXor => Op::Xor,
                        Op::ReduceUmin => Op::Umin,
                        Op::ReduceUmax => Op::Umax,
                        Op::ReduceSmin => Op::Smin,
                        _ => Op::Smax,
                    };
                    let mut acc = read_lane(&bytes, 0, lb);
                    for l in 1..lanes {
                        let Ok(next) = eval_int_bin(bin_op, acc, read_lane(&bytes, l, lb), lw)
                        else {
                            return EvalReport { outcome: EvalOutcome::Trapped(0), vec_ops_executed };
                        };
                        acc = next;
                    }
                    vals[inst] = SimVal::Scalar(acc);
                    vec_ops_executed += 1;
                }
                Op::ReduceFadd | Op::ReduceFmul => {
                    let SimVal::Scalar(start) = vals[o.value().index()] else {
                        return fail("reduce_f non-scalar start", vec_ops_executed);
                    };
                    let SimVal::Vec { bytes, ty: vty } = vals[o.value().index()] else {
                        return fail("reduce_f non-vector", vec_ops_executed);
                    };
                    let lanes = vty.lanes() as usize;
                    let lane_ty = vty.lane();
                    let lb = (lane_ty.bits(view.head.ptr_bits) / 8) as usize;
                    let fop = if op == Op::ReduceFadd { Op::Fadd } else { Op::Fmul };
                    let mut acc = start;
                    for l in 0..lanes {
                        let Ok(next) = eval_float_bin(fop, lane_ty, acc, read_lane(&bytes, l, lb))
                        else {
                            return fail("unsupported float reduction", vec_ops_executed);
                        };
                        acc = next;
                    }
                    vals[inst] = SimVal::Scalar(acc);
                    vec_ops_executed += 1;
                }
                Op::Call => {
                    let ref_id = o.reference();
                    let _sig = o.sig();
                    let cargs = o.values();
                    let Some(info) = callees.lookup_callee(ref_id) else {
                        return fail("missing callee in directory", vec_ops_executed);
                    };
                    let mut arg_vals = guard_vec(
                        with alloc = alloc { Vec::with_capacity(cargs.len()) },
                        alloc,
                    );
                    for a in cargs.iter() {
                        with alloc = alloc {
                            arg_vals.push(vals[a.index()]);
                        }
                    }
                    // Execute the callee directly so even panic callees report their real trap code.
                    let sub =
                        eval_stage_b(info.view, arg_vals.as_slice(), mem, callees, depth + 1, alloc);
                    vec_ops_executed += sub.vec_ops_executed;
                    match sub.outcome {
                        EvalOutcome::Returned(rv, count) => {
                            if count >= 1 {
                                vals[inst] = SimVal::Scalar(rv[0]);
                            }
                        }
                        other => return EvalReport { outcome: other, vec_ops_executed },
                    }
                }
                Op::Jump => {
                    let t = o.target();
                    let dst_params = view.params(t.block);
                    edge_scratch.clear();
                    for a in t.args.iter() {
                        with alloc = alloc {
                            edge_scratch.push(vals[a.index()]);
                        }
                    }
                    for (k, p) in dst_params.enumerate() {
                        vals[p] = edge_scratch[k];
                    }
                    cur_block = t.block.0;
                    transferred = true;
                    break;
                }
                Op::Br => {
                    let SimVal::Scalar(c) = vals[o.value().index()] else {
                        return fail("br non-scalar cond", vec_ops_executed);
                    };
                    let t_then = o.target();
                    let t_else = o.target();
                    let chosen = if c != 0 { t_then } else { t_else };
                    let dst_params = view.params(chosen.block);
                    edge_scratch.clear();
                    for a in chosen.args.iter() {
                        with alloc = alloc {
                            edge_scratch.push(vals[a.index()]);
                        }
                    }
                    for (k, p) in dst_params.enumerate() {
                        vals[p] = edge_scratch[k];
                    }
                    cur_block = chosen.block.0;
                    transferred = true;
                    break;
                }
                Op::Return => {
                    let rvals = o.values();
                    if rvals.len() > 2 {
                        return fail("return arity > 2", vec_ops_executed);
                    }
                    let mut out = [0u128; 2];
                    for (k, v) in rvals.iter().enumerate() {
                        let SimVal::Scalar(bits) = vals[v.index()] else {
                            return fail("non-scalar return", vec_ops_executed);
                        };
                        out[k] = bits;
                    }
                    return EvalReport {
                        outcome: EvalOutcome::Returned(out, rvals.len()),
                        vec_ops_executed,
                    };
                }
                Op::Trap => {
                    let code = o.imm();
                    return EvalReport { outcome: EvalOutcome::Trapped(code), vec_ops_executed };
                }
                Op::Unreachable => {
                    return EvalReport { outcome: EvalOutcome::Unreachable, vec_ops_executed };
                }
                _ => return fail("unsupported op in fixture evaluator", vec_ops_executed),
            }
        }
        if !transferred {
            return fail("block ended without terminator", vec_ops_executed);
        }
    }
}

/// Returns `true` if `view` contains any `Op::Trap` with immediate `code`.
fn has_trap_code(view: View<'_>, code: u32) -> bool {
    (0..view.len()).any(|i| view.op(i) == Op::Trap && view.data[i] == code)
}

/// Returns `true` if `view` contains any instruction producing a vector of width `bits`.
fn has_vector_width(view: View<'_>, bits: u32) -> bool {
    (0..view.len()).any(|i| {
        let ty = view.ty(Value(i as u32));
        ty.is_vector() && ty.bits(view.head.ptr_bits) == bits
    })
}

// ---------------------------------------------------------------------------
// Fixture Builders for All 4 Kernel Families
// ---------------------------------------------------------------------------

/// Family 1: Algebraic + strength-reduction expression (`x * 2^k`, `x % 2^m`, `(x + c1) + c2`,
/// `select`/`cmp` folding).
fn build_algebraic_kernel<'a>(k: u32, m: u32, c1: i64, c2: i64, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let pow_k = b.iconst(Ty::I64, 1u128 << k);
    let mul_p2 = b.binary(Op::Mul, Flags::NONE, x, pow_k);
    let pow_m = b.iconst(Ty::I64, 1u128 << m);
    let rem_p2 = b.binary(Op::Urem, Flags::NONE, x, pow_m);
    let k1 = b.iconst(Ty::I64, c1 as u64 as u128);
    let k2 = b.iconst(Ty::I64, c2 as u64 as u128);
    let add1 = b.binary(Op::Add, Flags::NONE, mul_p2, k1);
    let add2 = b.binary(Op::Add, Flags::NONE, add1, k2);
    let eq_self = b.icmp(IntCond::Eq, x, x);
    let picked = b.select(Flags::NONE, eq_self, add2, k1);
    let combined = b.binary(Op::Xor, Flags::NONE, picked, rem_p2);
    let zero = b.iconst(Ty::I64, 0);
    let res = b.binary(Op::Add, Flags::NONE, combined, zero);
    b.ret(&[res]);
    b.finish_verified().expect("valid algebraic fixture").into_func()
}

/// Family 2a: Countable slice indexing loop with explicit in-loop bounds check (`if i >= len { trap(1) }`).
fn build_bce_slice_loop<'a>(use_ule_oob_bug_shape: bool, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let check_bb = b.create_block(BlockKind::Normal);
    let trap_bb = b.create_block(BlockKind::Cold);
    let body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let ptr = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero, zero]));

    b.begin(header);
    let iv = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let header_cond = if use_ule_oob_bug_shape { IntCond::Ule } else { IntCond::Ult };
    let cont = b.icmp(header_cond, iv, len);
    b.br(Flags::NONE, cont, (check_bb, &[]), (exit, &[acc]));

    b.begin(check_bb);
    let in_bounds = b.icmp(IntCond::Ult, iv, len);
    b.br(Flags::NONE, in_bounds, (body, &[]), (trap_bb, &[]));

    b.begin(trap_bb);
    b.trap(1);

    b.begin(body);
    let eight = b.iconst(Ty::I64, 8);
    let off = b.binary(Op::Mul, Flags::NONE, iv, eight);
    let elem_ptr = b.ptr_add(Flags::NONE, ptr, off);
    let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(0));
    let next_acc = b.binary(Op::Add, Flags::NONE, acc, val);
    let one = b.iconst(Ty::I64, 1);
    let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
    b.jump((header, &[next_iv, next_acc]));

    b.begin(exit);
    let final_acc = b.param(Ty::I64);
    b.ret(&[final_acc]);

    b.finish_verified().expect("valid BCE loop fixture").into_func()
}

/// Family 2b: Known-bits masked-index bounds check: `(x & (2^k - 1)) < 2^k` with explicit `Trap(7)`.
fn build_known_bits_masked_bce<'a>(k: u32, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let len_val = 1u128 << k;
    let mask_val = len_val - 1;
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let ok_bb = b.create_block(BlockKind::Normal);
    let trap_bb = b.create_block(BlockKind::Cold);

    b.begin(entry);
    let ptr = b.param(Ty::PTR);
    let x = b.param(Ty::I64);
    let mask_c = b.iconst(Ty::I64, mask_val);
    let idx = b.binary(Op::And, Flags::NONE, x, mask_c);
    let len_c = b.iconst(Ty::I64, len_val);
    let in_bounds = b.icmp(IntCond::Ult, idx, len_c);
    b.br(Flags::NONE, in_bounds, (ok_bb, &[]), (trap_bb, &[]));

    b.begin(trap_bb);
    b.trap(7);

    b.begin(ok_bb);
    let eight = b.iconst(Ty::I64, 8);
    let off = b.binary(Op::Mul, Flags::NONE, idx, eight);
    let elem_ptr = b.ptr_add(Flags::NONE, ptr, off);
    let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(0));
    b.ret(&[val]);

    b.finish_verified().expect("valid known-bits BCE fixture").into_func()
}

/// Family 3a: Elementwise inner loop `dst[i] = a[i] op b[i]`.
fn build_elementwise_loop<'a>(elem_ty: Ty, op: Op, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let elem_bytes = u128::from(elem_ty.bits(64) / 8);
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let dst = b.param(Ty::PTR);
    let src_a = b.param(Ty::PTR);
    let src_b = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero]));

    b.begin(header);
    let iv = b.param(Ty::I64);
    let cmp = b.icmp(IntCond::Ult, iv, len);
    b.br(Flags::NONE, cmp, (body, &[]), (exit, &[iv]));

    b.begin(body);
    let stride = b.iconst(Ty::I64, elem_bytes);
    let byte_off = b.binary(Op::Mul, Flags::NONE, iv, stride);
    let pa = b.ptr_add(Flags::NONE, src_a, byte_off);
    let pb = b.ptr_add(Flags::NONE, src_b, byte_off);
    let pd = b.ptr_add(Flags::NONE, dst, byte_off);
    let va = b.load(elem_ty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
    let vb = b.load(elem_ty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
    let vr = b.binary(op, Flags::NONE, va, vb);
    b.store(Flags::NONE, vr, pd, 0, MemAttrs::aligned(0));
    let one = b.iconst(Ty::I64, 1);
    let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
    b.jump((header, &[next_iv]));

    b.begin(exit);
    let done = b.param(Ty::I64);
    b.ret(&[done]);

    b.finish_verified().expect("valid elementwise loop").into_func()
}

/// Family 3b: Contiguous stride-1 reduction loop `acc = acc op src[i]`.
fn build_reduction_loop<'a>(elem_ty: Ty, red_op: Op, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let elem_bytes = u128::from(elem_ty.bits(64) / 8);
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(elem_ty)],
        &[Param::of(elem_ty)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let src = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let init_acc = b.param(elem_ty);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero, init_acc]));

    b.begin(header);
    let iv = b.param(Ty::I64);
    let acc = b.param(elem_ty);
    let cmp = b.icmp(IntCond::Ult, iv, len);
    b.br(Flags::NONE, cmp, (body, &[]), (exit, &[acc]));

    b.begin(body);
    let stride = b.iconst(Ty::I64, elem_bytes);
    let byte_off = b.binary(Op::Mul, Flags::NONE, iv, stride);
    let ptr = b.ptr_add(Flags::NONE, src, byte_off);
    let val = b.load(elem_ty, Flags::NONE, ptr, 0, MemAttrs::aligned(0));
    let next_acc = b.binary(red_op, Flags::NONE, acc, val);
    let one = b.iconst(Ty::I64, 1);
    let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
    b.jump((header, &[next_iv, next_acc]));

    b.begin(exit);
    let out = b.param(elem_ty);
    b.ret(&[out]);

    b.finish_verified().expect("valid reduction loop").into_func()
}

/// Family 3c: Straight-line `N`-lane `i32` isomorphic SLP kernel (`N = 4` for NEON, `8` for AVX2).
fn build_slp_kernel<'a>(lanes: usize, op: Op, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let dst = b.param(Ty::PTR);
    let a = b.param(Ty::PTR);
    let rhs = b.param(Ty::PTR);
    let mut la = [Value(0); 8];
    let mut lb = [Value(0); 8];
    for k in 0..lanes {
        la[k] = b.load(Ty::I32, Flags::NONE, a, (k * 4) as i32, MemAttrs::aligned(0));
        lb[k] = b.load(Ty::I32, Flags::NONE, rhs, (k * 4) as i32, MemAttrs::aligned(0));
    }
    let mut res = [Value(0); 8];
    for k in 0..lanes {
        res[k] = b.binary(op, Flags::NONE, la[k], lb[k]);
    }
    for k in 0..lanes {
        b.store(Flags::NONE, res[k], dst, (k * 4) as i32, MemAttrs::aligned(0));
    }
    let ret_v = b.load(Ty::I32, Flags::NONE, dst, 0, MemAttrs::aligned(0));
    b.ret(&[ret_v]);
    b.finish_verified().expect("valid SLP fixture").into_func()
}

/// Loop that reads `distance_bytes` before the element it writes.
fn build_raw_dependence_loop<'a>(distance_bytes: u16, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let a = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let first = b.iconst(Ty::I64, u128::from(distance_bytes.div_ceil(4)));
    b.jump((header, &[first]));

    b.begin(header);
    let iv = b.param(Ty::I64);
    let cmp = b.icmp(IntCond::Ult, iv, len);
    b.br(Flags::NONE, cmp, (body, &[]), (exit, &[]));

    b.begin(body);
    let four = b.iconst(Ty::I64, 4);
    let one64 = b.iconst(Ty::I64, 1);
    let cur_off = b.binary(Op::Mul, Flags::NONE, iv, four);
    let cur_ptr = b.ptr_add(Flags::NONE, a, cur_off);
    let prev_val = b.load(Ty::I32, Flags::NONE, cur_ptr, -i32::from(distance_bytes), MemAttrs::aligned(0));
    let one32 = b.iconst(Ty::I32, 1);
    let next_val = b.binary(Op::Add, Flags::NONE, prev_val, one32);
    b.store(Flags::NONE, next_val, cur_ptr, 0, MemAttrs::aligned(0));
    let next_iv = b.binary(Op::Add, Flags::NONE, iv, one64);
    b.jump((header, &[next_iv]));

    b.begin(exit);
    let one_exit = b.iconst(Ty::I64, 1);
    let last_idx = b.binary(Op::Sub, Flags::NONE, len, one_exit);
    let four_exit = b.iconst(Ty::I64, 4);
    let last_off = b.binary(Op::Mul, Flags::NONE, last_idx, four_exit);
    let last_ptr = b.ptr_add(Flags::NONE, a, last_off);
    let out = b.load(Ty::I32, Flags::NONE, last_ptr, 0, MemAttrs::aligned(0));
    b.ret(&[out]);

    b.finish_verified().expect("valid RAW dependence loop").into_func()
}

/// Family 4: Straight-line caller with a medium hot callee (governed purely by `CallSiteWeight`
/// when `tiny_callee_insts = 0`) + cold panic block placed in the middle of the CFG.
fn build_pgo_hot_cold_graph<'a>(
    alloc: Alloc<'a>,
) -> (Func<Alloc<'a>>, Func<Alloc<'a>>, Func<Alloc<'a>>, u32) {
    // Hot helper: `fn hot_step(x: i64) -> i64 { (x << 1) + 3 }`
    let hot_callee = {
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let sh = b.binary(Op::Shl, Flags::NONE, x, one);
        let res = b.binary(Op::Add, Flags::NONE, sh, three);
        b.ret(&[res]);
        b.finish_verified().expect("valid hot callee").into_func()
    };

    // Cold panic callee: `core::panicking::panic_bounds_check` (exits with Trap(99))
    let panic_callee = {
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Cold);
        b.begin(entry);
        let _ = b.param(Ty::I64);
        b.trap(99);
        b.finish_verified().expect("valid panic callee").into_func()
    };

    // Caller with cold panic block deliberately placed at block 1 (before hot straight-line call
    // block 2 and loop at blocks 3..5).
    let mut b = Builder::new_in(64, alloc);
    let sig_self = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig_self);
    let sig_hot = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let sig_panic = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    let ref_hot = b.reference(RefKind::Func, 0);
    let ref_panic = b.reference(RefKind::Func, 1);

    let entry = b.create_block(BlockKind::Normal);
    let cold_panic_bb = b.create_block(BlockKind::Normal);
    let hot_straight_bb = b.create_block(BlockKind::Normal);
    let loop_hdr = b.create_block(BlockKind::Normal);
    let loop_body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let x = b.param(Ty::I64);
    let n = b.param(Ty::I64);
    let max_n = b.iconst(Ty::I64, 1024);
    let ok = b.icmp(IntCond::Ule, n, max_n);
    b.br(Flags::NONE, ok, (hot_straight_bb, &[]), (cold_panic_bb, &[]));

    b.begin(cold_panic_bb);
    let _ = b.call(Flags::COLD, ref_panic, sig_panic, &[n]);
    b.trap(42);

    b.begin(hot_straight_bb);
    let seeded = b.call(Flags::NONE, ref_hot, sig_hot, &[x]);
    let straight_call_inst = seeded.0;
    let zero = b.iconst(Ty::I64, 0);
    b.jump((loop_hdr, &[zero, seeded]));

    b.begin(loop_hdr);
    let iv = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let cmp = b.icmp(IntCond::Ult, iv, n);
    b.br(Flags::NONE, cmp, (loop_body, &[]), (exit, &[acc]));

    b.begin(loop_body);
    let step_val = b.call(Flags::NONE, ref_hot, sig_hot, &[acc]);
    let one = b.iconst(Ty::I64, 1);
    let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
    b.jump((loop_hdr, &[next_iv, step_val]));

    b.begin(exit);
    let final_acc = b.param(Ty::I64);
    b.ret(&[final_acc]);

    let caller = b.finish_verified().expect("valid PGO hot/cold caller").into_func();
    (caller, hot_callee, panic_callee, straight_call_inst)
}

// ---------------------------------------------------------------------------
// Equivalence DST & Causal Witnesses
// ---------------------------------------------------------------------------

#[derive(Debug)]
enum OptMismatch {
    ValueOrMem {
        kernel: &'static str,
        before: EvalOutcome,
        after: EvalOutcome,
        mem_differs: bool,
    },
    StructuralInvariant {
        kernel: &'static str,
        why: &'static str,
    },
}

impl fmt::Display for OptMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ValueOrMem { kernel, before, after, mem_differs } => write!(
                f,
                "Stage B opt mismatch on {kernel}: before={before:?}, after={after:?}, mem_differs={mem_differs}"
            ),
            Self::StructuralInvariant { kernel, why } => {
                write!(f, "Stage B opt structural invariant broken on {kernel}: {why}")
            }
        }
    }
}

/// The invariant: every `-O3` Stage B optimization pass (`pgo_inline_outline`, `egraph_bce`,
/// `cpu_autovec` on both NEON 128-bit and AVX2 256-bit) preserves bit-for-bit return values,
/// memory state (across all input/output buffers), and trap codes across randomized kernels
/// while actually executing vectorized ops and firing every pass counter.
#[test]
fn stage_b_opt_pipeline_equivalence_dst() {
    let alloc = heap().alloc();

    let mut total_egraph_rewrites = 0u64;
    let mut total_bce_eliminated = 0u64;
    let mut total_loops_vec = 0u64;
    let mut total_slp_packs = 0u64;
    let mut total_hot_inlines = 0u64;
    let mut total_cold_outlined = 0u64;
    let mut total_vec_ops_elem = 0u64;
    let mut total_vec_ops_red = 0u64;
    let mut total_vec_ops_slp = 0u64;

    blaze_sim::check(Config::cases(128), |tape: &Tape| {
        let simd_width = if tape.coin("use avx2 256-bit") {
            TargetSimdWidth::Avx2_256
        } else {
            TargetSimdWidth::Neon128
        };

        let cfg = StageBOptConfig {
            opt_level: OptLevel::O3,
            simd_width,
            egraph_fuel: EgraphBceFuel::aggressive(),
            autovec_fuel: AutovecFuel::default(),
            pgo_config: PgoInlineOutlineConfig::aggressive(),
            pgo_profile: PgoProfileView::default(),
            dependence_oracle: PresburgerDependenceOracle,
            callees: NoCallees,
        };

        // --- 1. Algebraic + Strength Reduction kernel ---
        let k = tape.int_in(1u32..=5, "mul_pow2_k");
        let m = tape.int_in(1u32..=6, "rem_pow2_m");
        let c1 = tape.int_in(-500i64..=500, "c1");
        let c2 = tape.int_in(-500i64..=500, "c2");
        let x = tape.int_in(-100_000i64..=100_000, "x");

        let alg = build_algebraic_kernel(k, m, c1, c2, alloc);
        let opt_alg = optimize_stage_b_pipeline(alg.view(), &cfg, alloc).expect("opt alg");
        total_egraph_rewrites += u64::from(opt_alg.stats.egraph_rewrites_applied);

        let lir_res = lir_run_in(alg.view(), &[LirVal::Int(x as u64 as u128)], 10_000, alloc)
            .expect("blaze_lir eval alg");
        let LirOutcome::Returned(lir_vals) = lir_res else {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "algebraic_egraph",
                why: "blaze_lir::eval did not return",
            }));
        };
        let LirVal::Int(lir_expected) = lir_vals[0] else {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "algebraic_egraph",
                why: "blaze_lir::eval did not return scalar int",
            }));
        };

        let mut mem_a = EvalMem::new(alloc);
        let mut mem_b = EvalMem::new(alloc);
        let res_before = eval_stage_b(
            alg.view(),
            &[SimVal::Scalar(x as u64 as u128)],
            &mut mem_a,
            &NoCallees,
            0,
            alloc,
        );
        let res_after = eval_stage_b(
            opt_alg.func.view(),
            &[SimVal::Scalar(x as u64 as u128)],
            &mut mem_b,
            &NoCallees,
            0,
            alloc,
        );
        mem_a.free();
        mem_b.free();

        if res_before.outcome != res_after.outcome
            || res_after.outcome != EvalOutcome::Returned([lir_expected, 0], 1)
        {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "algebraic_egraph",
                before: res_before.outcome,
                after: res_after.outcome,
                mem_differs: false,
            }));
        }

        // --- 2a. Slice Indexing + SCEV BCE Loop kernel ---
        let bce_len = tape.int_in(0usize..=16, "bce_len");
        let mut bce_elems = [0i64; 16];
        let mut expected_sum = 0i64;
        for slot in &mut bce_elems[..bce_len] {
            *slot = tape.int_in(-10_000i64..=10_000, "bce_elem");
            expected_sum = expected_sum.wrapping_add(*slot);
        }
        let bce_fn = build_bce_slice_loop(false, alloc);
        let opt_bce = optimize_stage_b_pipeline(bce_fn.view(), &cfg, alloc).expect("opt bce");
        total_bce_eliminated += u64::from(opt_bce.stats.bce_checks_eliminated);
        if has_trap_code(opt_bce.func.view(), 1) {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "bce_slice_loop",
                why: "proven in-bounds Trap(1) was not eliminated",
            }));
        }

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let ba = ma.alloc_i64_slice(&bce_elems[..bce_len]);
        let bb = mb.alloc_i64_slice(&bce_elems[..bce_len]);
        let rb = eval_stage_b(
            bce_fn.view(),
            &[SimVal::Ptr { buf: ba, offset: 0 }, SimVal::Scalar(bce_len as u128)],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let ra = eval_stage_b(
            opt_bce.func.view(),
            &[SimVal::Ptr { buf: bb, offset: 0 }, SimVal::Scalar(bce_len as u128)],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        let bce_mem_eq = ma.bufs[ba as usize].bytes.as_slice()
            == mb.bufs[bb as usize].bytes.as_slice();
        ma.free();
        mb.free();
        if rb.outcome != ra.outcome
            || ra.outcome != EvalOutcome::Returned([expected_sum as u64 as u128, 0], 1)
            || !bce_mem_eq
        {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "bce_slice_loop",
                before: rb.outcome,
                after: ra.outcome,
                mem_differs: !bce_mem_eq,
            }));
        }

        // --- 2b. Known-bits masked-index BCE witness `(x & (2^k - 1)) < 2^k` ---
        let mask_k = tape.int_in(1u32..=3, "mask_k");
        let mask_len = 1usize << mask_k;
        let mut mask_arr = [0i64; 8];
        for slot in &mut mask_arr[..mask_len] {
            *slot = tape.int_in(-10_000i64..=10_000, "mask_elem");
        }
        let kb_fn = build_known_bits_masked_bce(mask_k, alloc);
        let opt_kb = optimize_stage_b_pipeline(kb_fn.view(), &cfg, alloc).expect("opt kb bce");
        total_bce_eliminated += u64::from(opt_kb.stats.bce_checks_eliminated);
        if has_trap_code(opt_kb.func.view(), 7) {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "known_bits_masked_bce",
                why: "known-bits masked bounds Trap(7) was not eliminated",
            }));
        }
        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let ba = ma.alloc_i64_slice(&mask_arr[..mask_len]);
        let bb = mb.alloc_i64_slice(&mask_arr[..mask_len]);
        let rb = eval_stage_b(
            kb_fn.view(),
            &[SimVal::Ptr { buf: ba, offset: 0 }, SimVal::Scalar(x as u64 as u128)],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let ra = eval_stage_b(
            opt_kb.func.view(),
            &[SimVal::Ptr { buf: bb, offset: 0 }, SimVal::Scalar(x as u64 as u128)],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        ma.free();
        mb.free();
        if rb.outcome != ra.outcome {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "known_bits_masked_bce",
                before: rb.outcome,
                after: ra.outcome,
                mem_differs: false,
            }));
        }

        // --- 3a. Vectorizable Elementwise Loop (disjoint AND partial-overlap `dst = src_a + 4`!) ---
        let vec_len = tape.int_in(0usize..=18, "vec_len");
        let op_choice = tape.below(5, "vec_op");
        let is_float = op_choice == 4;
        let partial_overlap = tape.coin("partial overlap dst = src_a + 4");
        let (elem_ty, bin_op) = match op_choice {
            0 => (Ty::I32, Op::Add),
            1 => (Ty::I32, Op::Mul),
            2 => (Ty::I32, Op::Xor),
            3 => (Ty::I32, Op::Smax),
            _ => (Ty::F32, Op::Fadd),
        };
        let vec_fn = build_elementwise_loop(elem_ty, bin_op, alloc);
        let opt_vec = optimize_stage_b_pipeline(vec_fn.view(), &cfg, alloc).expect("opt vec");
        total_loops_vec += u64::from(opt_vec.stats.autovec_loops_vectorized);

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let (da, da_off, aa, ba_id, db, db_off, ab, bb_id) = if is_float {
            let mut fa = [0.0f32; 19];
            let mut fb = [0.0f32; 19];
            for i in 0..=vec_len {
                fa[i] = tape.int_in(-100i32..=100, "fa") as f32 * 0.25;
                fb[i] = tape.int_in(-100i32..=100, "fb") as f32 * 0.25;
            }
            let aa = ma.alloc_f32_slice(&fa[..=vec_len]);
            let ba = ma.alloc_f32_slice(&fb[..vec_len]);
            let ab = mb.alloc_f32_slice(&fa[..=vec_len]);
            let bb = mb.alloc_f32_slice(&fb[..vec_len]);
            if partial_overlap {
                (aa, 4i64, aa, ba, ab, 4i64, ab, bb)
            } else {
                let da = ma.alloc_buf((vec_len + 1) * 4);
                let db = mb.alloc_buf((vec_len + 1) * 4);
                (da, 0i64, aa, ba, db, 0i64, ab, bb)
            }
        } else {
            let mut ia = [0i32; 19];
            let mut ib = [0i32; 19];
            for i in 0..=vec_len {
                ia[i] = tape.int_in(-5_000i32..=5_000, "ia");
                ib[i] = tape.int_in(-5_000i32..=5_000, "ib");
            }
            let aa = ma.alloc_i32_slice(&ia[..=vec_len]);
            let ba = ma.alloc_i32_slice(&ib[..vec_len]);
            let ab = mb.alloc_i32_slice(&ia[..=vec_len]);
            let bb = mb.alloc_i32_slice(&ib[..vec_len]);
            if partial_overlap {
                (aa, 4i64, aa, ba, ab, 4i64, ab, bb)
            } else {
                let da = ma.alloc_buf((vec_len + 1) * 4);
                let db = mb.alloc_buf((vec_len + 1) * 4);
                (da, 0i64, aa, ba, db, 0i64, ab, bb)
            }
        };

        let rb = eval_stage_b(
            vec_fn.view(),
            &[
                SimVal::Ptr { buf: da, offset: da_off },
                SimVal::Ptr { buf: aa, offset: 0 },
                SimVal::Ptr { buf: ba_id, offset: 0 },
                SimVal::Scalar(vec_len as u128),
            ],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let ra = eval_stage_b(
            opt_vec.func.view(),
            &[
                SimVal::Ptr { buf: db, offset: db_off },
                SimVal::Ptr { buf: ab, offset: 0 },
                SimVal::Ptr { buf: bb_id, offset: 0 },
                SimVal::Scalar(vec_len as u128),
            ],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        total_vec_ops_elem += ra.vec_ops_executed;
        let mem_eq = ma.bufs[da as usize].bytes.as_slice() == mb.bufs[db as usize].bytes.as_slice()
            && ma.bufs[aa as usize].bytes.as_slice() == mb.bufs[ab as usize].bytes.as_slice()
            && ma.bufs[ba_id as usize].bytes.as_slice()
                == mb.bufs[bb_id as usize].bytes.as_slice();
        ma.free();
        mb.free();
        let vf = simd_width.lanes_for(elem_ty.elem()).unwrap_or(4) as usize;
        if partial_overlap && vec_len >= vf && ra.vec_ops_executed != 0 {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "autovec_partial_overlap",
                why: "overlapping buffers must take scalar fallback path",
            }));
        }
        if !partial_overlap && vec_len >= vf && ra.vec_ops_executed == 0 {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "autovec_elementwise",
                why: "disjoint buffers with len >= vf must execute vector ops",
            }));
        }
        if rb.outcome != ra.outcome || !mem_eq {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "autovec_elementwise",
                before: rb.outcome,
                after: ra.outcome,
                mem_differs: !mem_eq,
            }));
        }

        // --- 3b. Vectorizable Reduction Loop (`+`, `^`, `smin`, `smax`) ---
        let red_choice = tape.below(4, "red_op");
        let red_op = match red_choice {
            0 => Op::Add,
            1 => Op::Xor,
            2 => Op::Smin,
            _ => Op::Smax,
        };
        let red_len = tape.int_in(0usize..=19, "red_len");
        let mut rdata = [0i32; 19];
        for slot in &mut rdata[..red_len] {
            *slot = tape.int_in(-2_000i32..=2_000, "red_elem");
        }
        let init_acc = tape.int_in(-100i32..=100, "red_init") as u32 as u128;
        let red_fn = build_reduction_loop(Ty::I32, red_op, alloc);
        let opt_red = optimize_stage_b_pipeline(red_fn.view(), &cfg, alloc).expect("opt red");
        total_loops_vec += u64::from(opt_red.stats.autovec_loops_vectorized);

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let sa = ma.alloc_i32_slice(&rdata[..red_len]);
        let sb = mb.alloc_i32_slice(&rdata[..red_len]);
        let rb = eval_stage_b(
            red_fn.view(),
            &[
                SimVal::Ptr { buf: sa, offset: 0 },
                SimVal::Scalar(red_len as u128),
                SimVal::Scalar(init_acc),
            ],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let ra = eval_stage_b(
            opt_red.func.view(),
            &[
                SimVal::Ptr { buf: sb, offset: 0 },
                SimVal::Scalar(red_len as u128),
                SimVal::Scalar(init_acc),
            ],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        total_vec_ops_red += ra.vec_ops_executed;
        let red_mem_eq = ma.bufs[sa as usize].bytes.as_slice()
            == mb.bufs[sb as usize].bytes.as_slice();
        ma.free();
        mb.free();
        if rb.outcome != ra.outcome || !red_mem_eq {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "autovec_reduction",
                before: rb.outcome,
                after: ra.outcome,
                mem_differs: !red_mem_eq,
            }));
        }

        // --- 3c. Straight-line SLP packing (4× i32 for NEON, 8× i32 for AVX2) ---
        let slp_lanes = if simd_width == TargetSimdWidth::Avx2_256 { 8 } else { 4 };
        let mut slp_a = [0i32; 8];
        let mut slp_b = [0i32; 8];
        for i in 0..slp_lanes {
            slp_a[i] = tape.int_in(-10_000i32..=10_000, "slp_a");
            slp_b[i] = tape.int_in(-10_000i32..=10_000, "slp_b");
        }
        let slp_fn = build_slp_kernel(slp_lanes, Op::Add, alloc);
        let opt_slp = optimize_stage_b_pipeline(slp_fn.view(), &cfg, alloc).expect("opt slp");
        total_slp_packs += u64::from(opt_slp.stats.autovec_slp_packs);
        if !has_vector_width(opt_slp.func.view(), simd_width.bits()) {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "slp_pack",
                why: "expected target SIMD width vector instruction",
            }));
        }

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let da = ma.alloc_buf(slp_lanes * 4);
        let aa = ma.alloc_i32_slice(&slp_a[..slp_lanes]);
        let ba = ma.alloc_i32_slice(&slp_b[..slp_lanes]);
        let db = mb.alloc_buf(slp_lanes * 4);
        let ab = mb.alloc_i32_slice(&slp_a[..slp_lanes]);
        let bb = mb.alloc_i32_slice(&slp_b[..slp_lanes]);
        let rb = eval_stage_b(
            slp_fn.view(),
            &[
                SimVal::Ptr { buf: da, offset: 0 },
                SimVal::Ptr { buf: aa, offset: 0 },
                SimVal::Ptr { buf: ba, offset: 0 },
            ],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let ra = eval_stage_b(
            opt_slp.func.view(),
            &[
                SimVal::Ptr { buf: db, offset: 0 },
                SimVal::Ptr { buf: ab, offset: 0 },
                SimVal::Ptr { buf: bb, offset: 0 },
            ],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        total_vec_ops_slp += ra.vec_ops_executed;
        let slp_mem_eq = ma.bufs[da as usize].bytes.as_slice()
            == mb.bufs[db as usize].bytes.as_slice()
            && ma.bufs[aa as usize].bytes.as_slice() == mb.bufs[ab as usize].bytes.as_slice()
            && ma.bufs[ba as usize].bytes.as_slice() == mb.bufs[bb as usize].bytes.as_slice();
        ma.free();
        mb.free();
        if rb.outcome != ra.outcome || !slp_mem_eq {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "slp_pack",
                before: rb.outcome,
                after: ra.outcome,
                mem_differs: !slp_mem_eq,
            }));
        }

        // --- 4. PGO Hot-Inline + Cold/Panic Outlining ---
        let (caller, hot_callee, panic_callee, straight_call_inst) =
            build_pgo_hot_cold_graph(alloc);
        let entries = [
            (
                RefId(0),
                CalleeInfo {
                    name: "my_crate::hot_step",
                    is_cold: false,
                    is_panic: false,
                    view: hot_callee.view(),
                },
            ),
            (
                RefId(1),
                CalleeInfo {
                    name: "core::panicking::panic_bounds_check",
                    is_cold: true,
                    is_panic: true,
                    view: panic_callee.view(),
                },
            ),
        ];
        let provider = SliceCalleeProvider { entries: &entries };
        // Straight-line block 2 has block_count=1 (< hot_site_threshold=10) while call_site
        // has count=49_000 and tiny_callee_insts=0: proves PGO call-site count governs inline!
        let blk_weights = [
            BlockWeight { block: 0, count: 1_000 },
            BlockWeight { block: 1, count: 0 },
            BlockWeight { block: 2, count: 1 },
            BlockWeight { block: 3, count: 50_000 },
            BlockWeight { block: 4, count: 49_000 },
            BlockWeight { block: 5, count: 1_000 },
        ];
        let call_weights = [CallSiteWeight { inst: straight_call_inst, count: 49_000 }];
        let br_weights = [BranchWeight { block: 0, taken_count: 1_000, not_taken_count: 0 }];
        let pgo_cfg = StageBOptConfig {
            opt_level: OptLevel::O3,
            simd_width,
            egraph_fuel: EgraphBceFuel::default(),
            autovec_fuel: AutovecFuel::default(),
            pgo_config: PgoInlineOutlineConfig {
                tiny_callee_insts: 0,
                ..PgoInlineOutlineConfig::default()
            },
            pgo_profile: PgoProfileView {
                entry_count: 1_000,
                blocks: &blk_weights,
                call_sites: &call_weights,
                branches: &br_weights,
            },
            dependence_oracle: PresburgerDependenceOracle,
            callees: provider,
        };
        let opt_pgo = optimize_stage_b_pipeline(caller.view(), &pgo_cfg, alloc).expect("opt pgo");
        total_hot_inlines += u64::from(opt_pgo.stats.pgo_hot_inlines);
        total_cold_outlined += u64::from(opt_pgo.stats.cold_blocks_outlined);

        let Some(cold_start) = opt_pgo.cold_tail_start else {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "pgo_inline_outline",
                why: "missing cold_tail_start",
            }));
        };
        let ov = opt_pgo.func.view();
        if cold_start == 0 || (cold_start as usize) >= ov.blocks() {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "pgo_inline_outline",
                why: "invalid cold_tail_start range",
            }));
        }
        let mut panic_call_in_cold_tail = false;
        for b in (cold_start as usize)..ov.blocks() {
            if ov.block_kind(Block(b as u32)) != BlockKind::Cold {
                return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                    kernel: "pgo_inline_outline",
                    why: "trailing block not marked BlockKind::Cold",
                }));
            }
            for inst in ov.block(Block(b as u32)) {
                if ov.op(inst) == Op::Call {
                    let mut o = ov.operands(inst);
                    if o.reference() == RefId(1) {
                        panic_call_in_cold_tail = true;
                    }
                }
            }
        }
        if !panic_call_in_cold_tail {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "pgo_inline_outline",
                why: "cold panic callee missing from outlined cold tail",
            }));
        }

        let pgo_x = tape.int_in(-100i64..=100, "pgo_x");
        let pgo_n = if tape.coin("trigger panic path") {
            2048i64
        } else {
            tape.int_in(0i64..=8, "pgo_n")
        };
        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let rb = eval_stage_b(
            caller.view(),
            &[SimVal::Scalar(pgo_x as u64 as u128), SimVal::Scalar(pgo_n as u64 as u128)],
            &mut ma,
            &provider,
            0,
            alloc,
        );
        let ra = eval_stage_b(
            opt_pgo.func.view(),
            &[SimVal::Scalar(pgo_x as u64 as u128), SimVal::Scalar(pgo_n as u64 as u128)],
            &mut mb,
            &provider,
            0,
            alloc,
        );
        ma.free();
        mb.free();
        if rb.outcome != ra.outcome {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "pgo_inline_outline",
                before: rb.outcome,
                after: ra.outcome,
                mem_differs: false,
            }));
        }

        Ok(())
    });

    // Causal assertions (Rule 23 — prove every pass & actual vector execution fired!).
    assert!(total_egraph_rewrites > 0, "egraph_rewrites_applied must fire");
    assert!(total_bce_eliminated > 0, "bce_checks_eliminated must fire");
    assert!(total_loops_vec > 0, "autovec_loops_vectorized must fire");
    assert!(total_slp_packs > 0, "autovec_slp_packs must fire");
    assert!(total_hot_inlines > 0, "pgo_hot_inlines must fire");
    assert!(total_cold_outlined > 0, "cold_blocks_outlined must fire");
    assert!(total_vec_ops_elem > 0, "elementwise vector ops must execute");
    assert!(total_vec_ops_red > 0, "reduction vector ops must execute");
    assert!(total_vec_ops_slp > 0, "SLP vector ops must execute");
}

// ---------------------------------------------------------------------------
// Planted-Bug Controls (Rule 43 & Rule 53)
// ---------------------------------------------------------------------------

#[derive(Debug)]
enum PlantDivergence {
    UnsoundBce { before: EvalOutcome, after: EvalOutcome, eliminated: u32 },
    ColorLeakedToSibling { tag: i64, before: EvalOutcome, after: EvalOutcome, colored_used: u32 },
    RawDependenceCorrupted { len: usize, loops_vectorized: u32 },
    UnexpectedControlState(&'static str),
}

impl fmt::Display for PlantDivergence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsoundBce { before, after, eliminated } => write!(
                f,
                "unsound BCE eliminated {eliminated} check(s): before={before:?}, after={after:?}"
            ),
            Self::ColorLeakedToSibling { tag, before, after, colored_used } => write!(
                f,
                "colored branch fact leaked across sibling branch for tag={tag} \
                 (colored_used={colored_used}): before={before:?}, after={after:?}"
            ),
            Self::RawDependenceCorrupted { len, loops_vectorized } => write!(
                f,
                "RAW dependence vectorized ({loops_vectorized} loops) corrupted buffer of len {len}"
            ),
            Self::UnexpectedControlState(why) => write!(f, "unexpected control state: {why}"),
        }
    }
}

blaze_sim::plants! {
    enum BceControlPlant breaks PlantDivergence {
        None,
        MisproveOobSafe => PlantDivergence::UnsoundBce { .. },
    }
}

/// The invariant: BCE must NEVER eliminate a bounds check that can fail out-of-bounds (`i == len`).
#[test]
fn the_oracle_catches_unsound_bce() {
    let alloc = heap().alloc();
    let oob_loop = build_bce_slice_loop(true, alloc);

    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: BceControlPlant| {
        let len = tape.int_in(1usize..=12, "oob_len");
        let mut elems = [0i64; 12];
        for slot in &mut elems[..len] {
            *slot = tape.int_in(-100i64..=100, "elem");
        }

        let optimized = if plant.has(BceControlPlant::MisproveOobSafe) {
            optimize_egraph_and_bce_with_policy::<UnsoundBcePlant>(
                oob_loop.view(),
                EgraphBceFuel::default(),
                alloc,
            )
            .expect("planted BCE")
        } else {
            optimize_egraph_and_bce_with_policy::<NoBcePlant>(
                oob_loop.view(),
                EgraphBceFuel::default(),
                alloc,
            )
            .expect("sound BCE")
        };

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let ba = ma.alloc_i64_slice(&elems[..len]);
        let bb = mb.alloc_i64_slice(&elems[..len]);
        let before = eval_stage_b(
            oob_loop.view(),
            &[SimVal::Ptr { buf: ba, offset: 0 }, SimVal::Scalar(len as u128)],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let after = eval_stage_b(
            optimized.func.view(),
            &[SimVal::Ptr { buf: bb, offset: 0 }, SimVal::Scalar(len as u128)],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        ma.free();
        mb.free();

        if before.outcome != EvalOutcome::Trapped(1) {
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "original OOB loop did not hit Trap(1)",
            )));
        }
        if after.outcome != EvalOutcome::Trapped(1) {
            if after.outcome == EvalOutcome::OutOfBounds
                && optimized.stats.bce_checks_eliminated > 0
            {
                return Err(Broken::Oracle(PlantDivergence::UnsoundBce {
                    before: before.outcome,
                    after: after.outcome,
                    eliminated: optimized.stats.bce_checks_eliminated,
                }));
            }
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "unexpected divergence in BCE control",
            )));
        }
        Ok(())
    });
}

blaze_sim::plants! {
    enum AutovecControlPlant breaks PlantDivergence {
        None,
        IgnoreRawDependence => PlantDivergence::RawDependenceCorrupted { .. },
    }
}

#[test]
fn presburger_proves_independence_at_the_target_vector_width() {
    let alloc = heap().alloc();
    for (distance, neon) in [(15, 0), (16, 1), (17, 1)] {
        let func = build_raw_dependence_loop(distance, alloc);
        for (width, expected) in [(TargetSimdWidth::Neon128, neon), (TargetSimdWidth::Avx2_256, 0)] {
            let out = vectorize_stage_b(
                func.view(),
                width,
                &PresburgerDependenceOracle,
                AutovecFuel::default(),
                alloc,
            )
            .expect("autovec with Presburger dependence proofs");
            assert_eq!(out.stats.autovec_loops_vectorized, expected, "{width:?}, {distance} bytes");
        }
    }
}

/// The invariant: `cpu_autovec` must NEVER vectorize a loop carrying a backward RAW dependence
/// (`a[i] = a[i - 1] + 1`).
#[test]
fn the_oracle_catches_raw_dependence_autovec() {
    let alloc = heap().alloc();
    let raw_loop = build_raw_dependence_loop(4, alloc);

    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: AutovecControlPlant| {
        let len = tape.int_in(6usize..=20, "raw_len");
        let seed0 = tape.int_in(-500i32..=500, "seed0");
        let mut init = [0i32; 20];
        init[0] = seed0;

        let planted = plant.has(AutovecControlPlant::IgnoreRawDependence);
        let optimized = if planted {
            vectorize_stage_b_with_policy::<PresburgerDependenceOracle, IgnoreRawDependencePlant>(
                raw_loop.view(),
                TargetSimdWidth::Neon128,
                &PresburgerDependenceOracle,
                AutovecFuel::default(),
                alloc,
            )
            .expect("planted autovec")
        } else {
            vectorize_stage_b_with_policy::<PresburgerDependenceOracle, NoAutovecPlant>(
                raw_loop.view(),
                TargetSimdWidth::Neon128,
                &PresburgerDependenceOracle,
                AutovecFuel::default(),
                alloc,
            )
            .expect("sound autovec")
        };

        if !planted && optimized.stats.autovec_loops_vectorized != 0 {
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "clean oracle vectorized a RAW-dependent loop",
            )));
        }

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let ba = ma.alloc_i32_slice(&init[..len]);
        let bb = mb.alloc_i32_slice(&init[..len]);
        let before = eval_stage_b(
            raw_loop.view(),
            &[SimVal::Ptr { buf: ba, offset: 0 }, SimVal::Scalar(len as u128)],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let after = eval_stage_b(
            optimized.func.view(),
            &[SimVal::Ptr { buf: bb, offset: 0 }, SimVal::Scalar(len as u128)],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        let expected_last = seed0.wrapping_add((len as i32) - 1) as u32 as u128;
        let mem_eq = ma.bufs[ba as usize].bytes.as_slice()
            == mb.bufs[bb as usize].bytes.as_slice();
        ma.free();
        mb.free();

        if before.outcome != EvalOutcome::Returned([expected_last, 0], 1) {
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "scalar RAW loop did not produce expected prefix",
            )));
        }
        if !mem_eq || after.outcome != before.outcome {
            if matches!(after.outcome, EvalOutcome::Returned(_, 1))
                && optimized.stats.autovec_loops_vectorized > 0
            {
                return Err(Broken::Oracle(PlantDivergence::RawDependenceCorrupted {
                    len,
                    loops_vectorized: optimized.stats.autovec_loops_vectorized,
                }));
            }
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "unexpected divergence in RAW control",
            )));
        }
        Ok(())
    });
}

// ---------------------------------------------------------------------------
// Colored Branch-Fact Isolation & Treewidth DP Exact DAG Extraction Tests
// ---------------------------------------------------------------------------

/// Diamond + nested-branch Stage B kernel testing colored branch-fact scoping:
/// ```text
/// fn diamond(ptr: *const i64, idx: u64, len: u64, tag: i64) -> i64 {
///     if tag == 1 {
///         // Colored scope A: `tag == 1`
///         if idx < len {
///             // Nested colored scope A1: `tag == 1` AND `idx < len`
///             if !(idx < len) { trap(2); } // MUST be eliminated via colored scope!
///             let v = ptr[idx];
///             goto merge(v + (tag + 10));  // `tag + 10` MUST fold to `11` here!
///         } else {
///             trap(1);
///         }
///     } else {
///         // Sibling colored scope B: `tag != 1` (MUST NOT inherit `tag == 1` from A!)
///         if idx < len {
///             let v = ptr[idx];
///             goto merge(v + (tag + 10));  // `tag + 10` MUST NOT fold to `11`!
///         } else {
///             trap(3);
///         }
///     }
///     merge(res): return res;
/// }
/// ```
fn build_colored_diamond_kernel<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let then_branch = b.create_block(BlockKind::Normal);
    let then_checked = b.create_block(BlockKind::Normal);
    let then_load = b.create_block(BlockKind::Normal);
    let then_trap_outer = b.create_block(BlockKind::Cold);
    let then_trap_inner = b.create_block(BlockKind::Cold);
    let else_branch = b.create_block(BlockKind::Normal);
    let else_load = b.create_block(BlockKind::Normal);
    let else_trap = b.create_block(BlockKind::Cold);
    let merge = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let ptr = b.param(Ty::PTR);
    let idx = b.param(Ty::I64);
    let len = b.param(Ty::I64);
    let tag = b.param(Ty::I64);
    let c1 = b.iconst(Ty::I64, 1);
    let c8 = b.iconst(Ty::I64, 8);
    let c10 = b.iconst(Ty::I64, 10);
    let is_some = b.icmp(IntCond::Eq, tag, c1);
    b.br(Flags::NONE, is_some, (then_branch, &[]), (else_branch, &[]));

    b.begin(then_branch);
    let c_lt_outer = b.icmp(IntCond::Ult, idx, len);
    b.br(Flags::NONE, c_lt_outer, (then_checked, &[]), (then_trap_outer, &[]));

    b.begin(then_checked);
    // Redundant nested bounds check: provably true via colored scope `then_checked` (`idx < len`).
    let c_lt_inner = b.icmp(IntCond::Ult, idx, len);
    b.br(Flags::NONE, c_lt_inner, (then_load, &[]), (then_trap_inner, &[]));

    b.begin(then_load);
    let off_t = b.binary(Op::Mul, Flags::NONE, idx, c8);
    let p_t = b.ptr_add(Flags::NONE, ptr, off_t);
    let v_t = b.load(Ty::I64, Flags::NONE, p_t, 0, MemAttrs::aligned(0));
    let k_t = b.binary(Op::Add, Flags::NONE, tag, c10);
    let res_t = b.binary(Op::Add, Flags::NONE, v_t, k_t);
    b.jump((merge, &[res_t]));

    b.begin(then_trap_outer);
    b.trap(1);
    b.begin(then_trap_inner);
    b.trap(2);

    b.begin(else_branch);
    let c_lt_else = b.icmp(IntCond::Ult, idx, len);
    b.br(Flags::NONE, c_lt_else, (else_load, &[]), (else_trap, &[]));

    b.begin(else_load);
    let off_e = b.binary(Op::Mul, Flags::NONE, idx, c8);
    let p_e = b.ptr_add(Flags::NONE, ptr, off_e);
    let v_e = b.load(Ty::I64, Flags::NONE, p_e, 0, MemAttrs::aligned(0));
    let k_e = b.binary(Op::Add, Flags::NONE, tag, c10);
    let res_e = b.binary(Op::Add, Flags::NONE, v_e, k_e);
    b.jump((merge, &[res_e]));

    b.begin(else_trap);
    b.trap(3);

    b.begin(merge);
    let merged = b.param(Ty::I64);
    b.ret(&[merged]);

    b.finish_verified().expect("valid colored diamond kernel").into_func()
}

fn count_trap_code(view: View<'_>, code: u32) -> usize {
    let mut count = 0usize;
    for inst in 0..view.len() {
        if view.op(inst) == Op::Trap && view.data[inst] == code {
            count += 1;
        }
    }
    count
}

blaze_sim::plants! {
    enum ColorLeakControlPlant breaks PlantDivergence {
        None,
        LeakColorAcrossBranches => PlantDivergence::ColorLeakedToSibling { .. },
    }
}

/// Proves colored branch facts eliminate nested branch-local bounds checks (`Trap(2)` removed)
/// and fold branch-local constants (`tag + 10 -> 11` strictly inside `then_load`) while NEVER
/// leaking to sibling `else_load` (planted `LeakColorAcrossBranches` caught deterministically!).
#[test]
fn colored_branch_facts_diamond_and_leak_control() {
    let alloc = heap().alloc();
    let kernel = build_colored_diamond_kernel(alloc);

    let clean_opt = optimize_egraph_and_bce_with_policy::<NoBcePlant>(
        kernel.view(),
        EgraphBceFuel::default(),
        alloc,
    )
    .expect("sound colored egraph");
    assert!(
        clean_opt.stats.colored_branch_facts_used >= 2,
        "colored branch facts must eliminate nested check AND fold branch-local tag+10"
    );
    assert!(clean_opt.stats.bce_checks_eliminated >= 1, "nested colored BCE check must fold");
    assert_eq!(count_trap_code(clean_opt.func.view(), 2), 0, "redundant nested Trap(2) must vanish");
    assert_eq!(count_trap_code(clean_opt.func.view(), 1), 1, "outer Trap(1) must stay");
    assert_eq!(count_trap_code(clean_opt.func.view(), 3), 1, "sibling else Trap(3) must stay");

    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: ColorLeakControlPlant| {
        let len = tape.int_in(2usize..=12, "diamond_len");
        let idx = tape.int_in(0usize..=len, "diamond_idx");
        let tag = tape.int_in(0i64..=8, "diamond_tag");
        let mut elems = [0i64; 12];
        for slot in &mut elems[..len] {
            *slot = tape.int_in(-500i64..=500, "elem");
        }

        let planted = plant.has(ColorLeakControlPlant::LeakColorAcrossBranches);
        let optimized = if planted {
            optimize_egraph_and_bce_with_policy::<LeakColorAcrossBranches>(
                kernel.view(),
                EgraphBceFuel::default(),
                alloc,
            )
            .expect("planted colored egraph")
        } else {
            optimize_egraph_and_bce_with_policy::<NoBcePlant>(
                kernel.view(),
                EgraphBceFuel::default(),
                alloc,
            )
            .expect("sound colored egraph")
        };

        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let ba = ma.alloc_i64_slice(&elems[..len]);
        let bb = mb.alloc_i64_slice(&elems[..len]);
        let args_a = [
            SimVal::Ptr { buf: ba, offset: 0 },
            SimVal::Scalar(idx as u128),
            SimVal::Scalar(len as u128),
            SimVal::Scalar(tag as u64 as u128),
        ];
        let args_b = [
            SimVal::Ptr { buf: bb, offset: 0 },
            SimVal::Scalar(idx as u128),
            SimVal::Scalar(len as u128),
            SimVal::Scalar(tag as u64 as u128),
        ];
        let before = eval_stage_b(kernel.view(), &args_a, &mut ma, &NoCallees, 0, alloc);
        let after = eval_stage_b(optimized.func.view(), &args_b, &mut mb, &NoCallees, 0, alloc);
        ma.free();
        mb.free();

        let expected_before = if idx >= len {
            EvalOutcome::Trapped(if tag == 1 { 1 } else { 3 })
        } else {
            EvalOutcome::Returned([elems[idx].wrapping_add(tag.wrapping_add(10)) as u64 as u128, 0], 1)
        };
        if before.outcome != expected_before {
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "original diamond kernel did not match reference semantics",
            )));
        }
        if before.outcome != after.outcome {
            if planted && tag != 1 && idx < len {
                let leaked_expected = EvalOutcome::Returned(
                    [elems[idx].wrapping_add(11) as u64 as u128, 0],
                    1,
                );
                if after.outcome == leaked_expected {
                    return Err(Broken::Oracle(PlantDivergence::ColorLeakedToSibling {
                        tag,
                        before: before.outcome,
                        after: after.outcome,
                        colored_used: optimized.stats.colored_branch_facts_used,
                    }));
                }
            }
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "colored branch fact altered semantics unexpectedly",
            )));
        }
        Ok(())
    });
}

/// Shared-DAG shift-add + cascaded-multiplier Stage B kernel with observable memory effect order:
/// - `t = shl(x, 1)` -> `u = t + y`, `store(u, out[0])`, `mid = load(out[0])`
/// - `v = x * 3` -> `store(v, out[0])` (overwrites `out[0]` so store/load ordering is observable!)
/// - `w = x * 6` (shares either `v << 1` or `(x << 2) + (x << 1)` for cost 2 instead of `Mul` 3)
/// - `q = shl(x, 2)` -> `r = q ^ y`, `z = x * 5` (shares `q` via `q + x` for cost 2 instead of 3)
/// - returns `((w + z) + r) ^ mid`
fn build_shared_dag_shift_add_kernel<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let out = b.param(Ty::PTR);

    let c1 = b.iconst(Ty::I64, 1);
    let c2 = b.iconst(Ty::I64, 2);
    let c3 = b.iconst(Ty::I64, 3);
    let c5 = b.iconst(Ty::I64, 5);
    let c6 = b.iconst(Ty::I64, 6);

    let t = b.binary(Op::Shl, Flags::NONE, x, c1);
    let u = b.binary(Op::Add, Flags::NONE, t, y);
    b.store(Flags::NONE, u, out, 0, MemAttrs::aligned(0));
    let mid = b.load(Ty::I64, Flags::NONE, out, 0, MemAttrs::aligned(0));

    let v = b.binary(Op::Mul, Flags::NONE, x, c3);
    b.store(Flags::NONE, v, out, 0, MemAttrs::aligned(0));

    let w = b.binary(Op::Mul, Flags::NONE, x, c6);
    let q = b.binary(Op::Shl, Flags::NONE, x, c2);
    let r = b.binary(Op::Xor, Flags::NONE, q, y);
    let z = b.binary(Op::Mul, Flags::NONE, x, c5);
    let wz = b.binary(Op::Add, Flags::NONE, w, z);
    let wzr = b.binary(Op::Add, Flags::NONE, wz, r);
    let res = b.binary(Op::Xor, Flags::NONE, wzr, mid);
    b.ret(&[res]);

    b.finish_verified().expect("valid shared-DAG shift-add kernel").into_func()
}

/// Distributivity reverse-sharing Stage B kernel with observable memory effect order:
/// - `m1 = a * k`, `store(m1, out[0])`, `obs = load(out[0])`
/// - `m2 = b * k`, `store(m2, out[0])` (overwrites `out[0]`, proving store order is preserved!)
/// - `s = m1 + m2`, returns `s ^ obs`
/// Greedy local tree extraction factors `s` into `Mul(Add(a, b), k)` (tree cost 5 < 8), wasting
/// `+3` DAG cost because `m1` and `m2` are already effect-pinned roots! Exact Treewidth DP keeps
/// `Add(m1, m2)` and saves `3` exact DAG cost units.
fn build_shared_dag_distributivity_kernel<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let b_param = b.param(Ty::I64);
    let k = b.param(Ty::I64);
    let out = b.param(Ty::PTR);

    let m1 = b.binary(Op::Mul, Flags::NONE, a, k);
    b.store(Flags::NONE, m1, out, 0, MemAttrs::aligned(0));
    let obs = b.load(Ty::I64, Flags::NONE, out, 0, MemAttrs::aligned(0));
    let m2 = b.binary(Op::Mul, Flags::NONE, b_param, k);
    b.store(Flags::NONE, m2, out, 0, MemAttrs::aligned(0));
    let s = b.binary(Op::Add, Flags::NONE, m1, m2);
    let res = b.binary(Op::Xor, Flags::NONE, s, obs);
    b.ret(&[res]);

    b.finish_verified().expect("valid shared-DAG distributivity kernel").into_func()
}

fn count_op(view: View<'_>, target: Op) -> usize {
    let mut count = 0usize;
    for inst in 0..view.len() {
        if view.op(inst) == target {
            count += 1;
        }
    }
    count
}

/// Proves Treewidth / Statewalk DP exact DAG + effect extraction achieves strictly lower exact DAG
/// cost than greedy local extraction (`treewidth_dp_extractions > 0`, `treewidth_dp_cost_saved > 0`,
/// zero fallbacks for `tw <= 6`) with 100% bit-exact return value & observable memory effect order.
#[test]
fn treewidth_dp_shared_dag_beats_greedy_and_preserves_semantics() {
    let alloc = heap().alloc();
    let cfg = StageBOptConfig::for_arch(blaze_tier::Arch::Arm64, OptLevel::O3);

    let shift_dag = build_shared_dag_shift_add_kernel(alloc);
    let shift_opt =
        optimize_stage_b_pipeline(shift_dag.view(), &cfg, alloc).expect("opt shift shared DAG");
    assert!(
        shift_opt.stats.treewidth_dp_extractions > 0,
        "Treewidth DP must extract shift-add shared DAG"
    );
    assert!(
        shift_opt.stats.treewidth_dp_cost_saved > 0,
        "Treewidth DP must save DAG cost over greedy on shift-add shared DAG"
    );
    assert_eq!(shift_opt.stats.treewidth_dp_fallbacks, 0, "small-tw DAG must not fall back");
    assert!(
        count_op(shift_opt.func.view(), Op::Mul) < count_op(shift_dag.view(), Op::Mul),
        "Treewidth DP must eliminate multiplies by sharing shift subexpressions"
    );

    let dist_dag = build_shared_dag_distributivity_kernel(alloc);
    let dist_opt = optimize_stage_b_pipeline(dist_dag.view(), &cfg, alloc)
        .expect("opt distributivity shared DAG");
    assert!(
        dist_opt.stats.treewidth_dp_extractions > 0,
        "Treewidth DP must extract distributivity shared DAG"
    );
    assert!(
        dist_opt.stats.treewidth_dp_cost_saved >= 3,
        "Treewidth DP must save >= 3 DAG cost over greedy when mul roots are already pinned"
    );
    assert_eq!(dist_opt.stats.treewidth_dp_fallbacks, 0, "small-tw DAG must not fall back");

    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let x = tape.int_in(-100_000i64..=100_000, "x");
        let y = tape.int_in(-100_000i64..=100_000, "y");
        let a = tape.int_in(-10_000i64..=10_000, "a");
        let b_val = tape.int_in(-10_000i64..=10_000, "b");
        let k = tape.int_in(-1_000i64..=1_000, "k");

        // 1. Shift-add + cascaded multiplier shared DAG equivalence + observable store/load order.
        let mut ma = EvalMem::new(alloc);
        let mut mb = EvalMem::new(alloc);
        let oa = ma.alloc_i64_slice(&[0]);
        let ob = mb.alloc_i64_slice(&[0]);
        let before = eval_stage_b(
            shift_dag.view(),
            &[
                SimVal::Scalar(x as u64 as u128),
                SimVal::Scalar(y as u64 as u128),
                SimVal::Ptr { buf: oa, offset: 0 },
            ],
            &mut ma,
            &NoCallees,
            0,
            alloc,
        );
        let after = eval_stage_b(
            shift_opt.func.view(),
            &[
                SimVal::Scalar(x as u64 as u128),
                SimVal::Scalar(y as u64 as u128),
                SimVal::Ptr { buf: ob, offset: 0 },
            ],
            &mut mb,
            &NoCallees,
            0,
            alloc,
        );
        let mem_eq = ma.bufs[oa as usize].bytes.as_slice() == mb.bufs[ob as usize].bytes.as_slice();
        ma.free();
        mb.free();
        if !matches!(before.outcome, EvalOutcome::Returned(_, 1))
            || before.outcome != after.outcome
            || !mem_eq
        {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "treewidth_dp_shift_add_dag",
                before: before.outcome,
                after: after.outcome,
                mem_differs: !mem_eq,
            }));
        }

        // 2. Distributivity reverse-sharing DAG equivalence + observable store/load order.
        let mut ma2 = EvalMem::new(alloc);
        let mut mb2 = EvalMem::new(alloc);
        let oa2 = ma2.alloc_i64_slice(&[0]);
        let ob2 = mb2.alloc_i64_slice(&[0]);
        let before2 = eval_stage_b(
            dist_dag.view(),
            &[
                SimVal::Scalar(a as u64 as u128),
                SimVal::Scalar(b_val as u64 as u128),
                SimVal::Scalar(k as u64 as u128),
                SimVal::Ptr { buf: oa2, offset: 0 },
            ],
            &mut ma2,
            &NoCallees,
            0,
            alloc,
        );
        let after2 = eval_stage_b(
            dist_opt.func.view(),
            &[
                SimVal::Scalar(a as u64 as u128),
                SimVal::Scalar(b_val as u64 as u128),
                SimVal::Scalar(k as u64 as u128),
                SimVal::Ptr { buf: ob2, offset: 0 },
            ],
            &mut mb2,
            &NoCallees,
            0,
            alloc,
        );
        let mem_eq2 =
            ma2.bufs[oa2 as usize].bytes.as_slice() == mb2.bufs[ob2 as usize].bytes.as_slice();
        ma2.free();
        mb2.free();
        if !matches!(before2.outcome, EvalOutcome::Returned(_, 1))
            || before2.outcome != after2.outcome
            || !mem_eq2
        {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "treewidth_dp_distributivity_dag",
                before: before2.outcome,
                after: after2.outcome,
                mem_differs: !mem_eq2,
            }));
        }
        Ok(())
    });
}
