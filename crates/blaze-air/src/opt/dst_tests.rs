//! Deterministic Simulation Tests (DST) and planted-bug controls for the Stage B CPU
//! optimization pipeline (`rust_mem_opt`, `egraph_bce`, `cpu_autovec`, `pgo_inline_outline`).
//!
//! Includes a zero-`std`, zero-`unsafe` Stage B fixture reference evaluator supporting scalar
//! integer/float ops, 128-bit `NEON` and 256-bit `AVX2` vectors, vector loads/stores,
//! reductions, exact trap codes, bulk memory, relocated data, and direct calls.
#![blaze::sans_io]

use core::fmt;

use blaze_lir::builder::{Builder, MemAttrs, Param, Variadic};
use blaze_lir::eval::{Outcome as LirOutcome, Val as LirVal, run_in as lir_run_in};
use blaze_lir::func::{BlockKind, Conv, DataId, RefId, RefKind};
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
    OptLevel, RustMemOptConfig, StageBOptConfig, const_float_of, const_int_of, drop_outlined_helpers,
    eval_fcmp_f64, eval_icmp, guard_vec,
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
    ReturnedVals([SimVal; 2], usize),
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
    alive: bool,
    is_stack_slot: bool,
    read_only: bool,
}

#[derive(Clone, Copy)]
struct PtrReloc {
    buf: u32,
    offset: usize,
    len: usize,
    value: SimVal,
}

struct EvalMem<'a> {
    alloc: Alloc<'a>,
    bufs: Vec<MemBuffer>,
    data_ptr_relocs: Vec<PtrReloc>,
}

impl<'a> EvalMem<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            Self { alloc, bufs: Vec::new(), data_ptr_relocs: Vec::new() }
        }
    }

    fn alloc_buf(&mut self, len: usize) -> u32 {
        self.alloc_filled(len, 0)
    }

    fn alloc_filled(&mut self, len: usize, byte: u8) -> u32 {
        let id = self.bufs.len() as u32;
        let alloc = self.alloc;
        with alloc = alloc {
            self.bufs.push(MemBuffer {
                bytes: Vec::from_elem(byte, len),
                alive: true,
                is_stack_slot: false,
                read_only: false,
            });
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

    fn access_range(
        &self,
        buf: u32,
        offset: i64,
        len: usize,
        write: bool,
    ) -> Result<core::ops::Range<usize>, EvalOutcome> {
        let b = self.bufs.get(buf as usize).ok_or(EvalOutcome::OutOfBounds)?;
        if !b.alive {
            return Err(EvalOutcome::EvalFailed("use of dead buffer"));
        }
        if write && b.read_only {
            return Err(EvalOutcome::EvalFailed("write to read-only buffer"));
        }
        let start = usize::try_from(offset).map_err(|_| EvalOutcome::OutOfBounds)?;
        let end = start.checked_add(len).ok_or(EvalOutcome::OutOfBounds)?;
        if end > b.bytes.len() {
            return Err(EvalOutcome::OutOfBounds);
        }
        Ok(start..end)
    }

    fn checked_read(&self, buf: u32, offset: i64, len: usize) -> Result<&[u8], EvalOutcome> {
        let range = self.access_range(buf, offset, len, false)?;
        Ok(&self.bufs[buf as usize].bytes.as_slice()[range])
    }

    fn forget_relocs(&mut self, buf: u32, range: core::ops::Range<usize>) {
        if range.is_empty() {
            return;
        }
        let mut i = 0;
        while i < self.data_ptr_relocs.len() {
            let r = self.data_ptr_relocs[i];
            if r.buf == buf && r.offset < range.end && range.start < r.offset + r.len {
                self.data_ptr_relocs.remove_swap(i);
            } else {
                i += 1;
            }
        }
    }

    fn write_bytes(&mut self, buf: u32, offset: i64, data: &[u8]) -> Result<(), EvalOutcome> {
        let range = self.access_range(buf, offset, data.len(), true)?;
        self.forget_relocs(buf, range.clone());
        self.bufs[buf as usize].bytes.as_mut_slice()[range].copy_from_slice(data);
        Ok(())
    }

    fn record_ptr(&mut self, buf: u32, offset: usize, len: usize, value: SimVal) {
        let alloc = self.alloc;
        with alloc = alloc {
            self.data_ptr_relocs.push(PtrReloc { buf, offset, len, value });
        }
    }

    fn set_slot_liveness(&mut self, id: u32, alive: bool) {
        let b = &mut self.bufs[id as usize];
        b.alive = alive;
        b.bytes.as_mut_slice().fill(if alive { 0xCC } else { 0xDD });
        let len = b.bytes.len();
        self.forget_relocs(id, 0..len);
    }

    fn materialize_data(
        &mut self,
        view: View<'_>,
        reference: RefId,
        data_bufs: &mut [Option<u32>],
    ) -> Result<u32, EvalOutcome> {
        let reference = view.reference(reference);
        if reference.kind != RefKind::Data as u32 {
            return Err(EvalOutcome::EvalFailed("unsupported data relocation target"));
        }
        let data = DataId(reference.place);
        if let Some(buf) = data_bufs[data.index()] {
            return Ok(buf);
        }
        let bytes = view.data_bytes_of(data);
        let buf = self.alloc_buf(bytes.len());
        data_bufs[data.index()] = Some(buf);
        self.write_bytes(buf, 0, bytes)?;
        let ptr_len = view.head.ptr_bits as usize / 8;
        for reloc in view.data_relocs_of(data) {
            let target = self.materialize_data(view, RefId(reloc.target), data_bufs)?;
            let address = Self::ptr_addr(target, reloc.addend).to_le_bytes();
            self.write_bytes(buf, i64::from(reloc.offset), &address[..ptr_len])?;
            self.record_ptr(
                buf,
                reloc.offset as usize,
                ptr_len,
                SimVal::Ptr { buf: target, offset: reloc.addend },
            );
        }
        self.bufs[buf as usize].read_only = true;
        Ok(buf)
    }

    fn eval_bulk(
        &mut self,
        op: Op,
        dst: SimVal,
        src: SimVal,
        len: usize,
    ) -> Result<SimVal, EvalOutcome> {
        if op == Op::Memcmp && len == 0 {
            return Ok(SimVal::Scalar(0));
        }
        let SimVal::Ptr { buf: dst_buf, offset: dst_off } = dst else {
            return Err(EvalOutcome::EvalFailed("bulk memory operation with non-ptr"));
        };
        if op == Op::Memset {
            let SimVal::Scalar(byte) = src else {
                return Err(EvalOutcome::EvalFailed("memset with non-scalar byte"));
            };
            let range = self.access_range(dst_buf, dst_off, len, true)?;
            self.forget_relocs(dst_buf, range.clone());
            self.bufs[dst_buf as usize].bytes.as_mut_slice()[range].fill(byte as u8);
            return Ok(SimVal::Uninit);
        }
        let SimVal::Ptr { buf: src_buf, offset: src_off } = src else {
            return Err(EvalOutcome::EvalFailed("bulk memory operation with non-ptr source"));
        };
        let source = self.checked_read(src_buf, src_off, len)?;
        if op == Op::Memcmp {
            let lhs = self.checked_read(dst_buf, dst_off, len)?;
            let diff = lhs
                .iter()
                .zip(source)
                .find_map(|(&a, &b)| (a != b).then_some(i32::from(a) - i32::from(b)))
                .unwrap_or(0);
            return Ok(SimVal::Scalar(diff as u32 as u128));
        }

        let dest = self.access_range(dst_buf, dst_off, len, true)?;
        let alloc = self.alloc;
        let bytes = guard_vec(with alloc = alloc { Vec::from_slice(source) }, alloc);
        let mut relocs = guard_vec(with alloc = alloc { Vec::new() }, alloc);
        let start = src_off as usize;
        for &r in self.data_ptr_relocs.as_slice() {
            if r.buf == src_buf && r.offset >= start && r.offset + r.len <= start + len {
                with alloc = alloc {
                    relocs.push(r);
                }
            }
        }
        self.write_bytes(dst_buf, dst_off, bytes.as_slice())?;
        for r in relocs.as_slice() {
            self.record_ptr(dst_buf, dest.start + (r.offset - start), r.len, r.value);
        }
        Ok(SimVal::Uninit)
    }

    fn eval_allocator(&mut self, name: &str, args: &[SimVal]) -> Result<SimVal, EvalOutcome> {
        match (name, args) {
            ("__rust_alloc" | "__rust_alloc_zeroed", [SimVal::Scalar(size), SimVal::Scalar(_)]) => {
                let size = usize::try_from(*size).map_err(|_| EvalOutcome::OutOfBounds)?;
                let byte = if name == "__rust_alloc" { 0xAA } else { 0 };
                Ok(SimVal::Ptr { buf: self.alloc_filled(size, byte), offset: 0 })
            }
            (
                "__rust_dealloc",
                [SimVal::Ptr { buf, offset: 0 }, SimVal::Scalar(_), SimVal::Scalar(_)],
            ) => {
                let b = self.bufs.get_mut(*buf as usize).ok_or(EvalOutcome::OutOfBounds)?;
                if b.is_stack_slot || b.read_only {
                    return Err(EvalOutcome::EvalFailed("dealloc of non-heap buffer"));
                }
                if !b.alive {
                    return Err(EvalOutcome::EvalFailed("double free"));
                }
                b.alive = false;
                Ok(SimVal::Uninit)
            }
            _ => Err(EvalOutcome::EvalFailed("invalid allocator call")),
        }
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
        self.data_ptr_relocs.drop_with(alloc);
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
    if depth > MAX_CALL_DEPTH {
        return EvalReport { outcome: EvalOutcome::OutOfFuel, vec_ops_executed: 0 };
    }
    let mut slot_bufs = guard_vec(
        with alloc = alloc { Vec::with_capacity(view.slots.len()) },
        alloc,
    );
    for slot in view.slots {
        let id = mem.alloc_filled(slot.size as usize, 0xCC);
        mem.bufs[id as usize].is_stack_slot = true;
        with alloc = alloc {
            slot_bufs.push(id);
        }
    }
    // Slots without an explicit SlotLive are live for the entire frame.
    for inst in 0..view.len() {
        if view.op(inst) == Op::SlotLive {
            let slot = view.operands(inst).slot();
            mem.set_slot_liveness(slot_bufs[slot.index()], false);
        }
    }
    let report = eval_stage_b_frame(view, args, mem, callees, depth, alloc, slot_bufs.as_slice());
    for &buf in slot_bufs.as_slice() {
        mem.set_slot_liveness(buf, false);
    }
    report
}

fn eval_stage_b_frame<C: CalleeProvider>(
    view: View<'_>,
    args: &[SimVal],
    mem: &mut EvalMem<'_>,
    callees: &C,
    depth: u32,
    alloc: Alloc<'_>,
    slot_bufs: &[u32],
) -> EvalReport {
    let fail = |why: &'static str, vops: u64| EvalReport {
        outcome: EvalOutcome::EvalFailed(why),
        vec_ops_executed: vops,
    };
    let mut vals = guard_vec(
        with alloc = alloc { Vec::from_elem(SimVal::Uninit, view.len()) },
        alloc,
    );
    let mut data_bufs = guard_vec(
        with alloc = alloc { Vec::from_elem(None, view.datas.len()) },
        alloc,
    );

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
                Op::DataAddr => {
                    match mem.materialize_data(view, o.reference(), data_bufs.as_mut_slice()) {
                        Ok(buf) => vals[inst] = SimVal::Ptr { buf, offset: 0 },
                        Err(outcome) => return EvalReport { outcome, vec_ops_executed },
                    }
                }
                Op::Assume => {
                    let SimVal::Scalar(cond) = vals[o.value().index()] else {
                        return fail("assume of non-scalar", vec_ops_executed);
                    };
                    if cond == 0 {
                        return fail("violated assume", vec_ops_executed);
                    }
                }
                Op::SlotLive | Op::SlotDead => {
                    mem.set_slot_liveness(slot_bufs[o.slot().index()], op == Op::SlotLive);
                }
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
                    let slice = match mem.checked_read(buf, total_off, byte_len) {
                        Ok(slice) => slice,
                        Err(outcome) => return EvalReport { outcome, vec_ops_executed },
                    };
                    if ty == Ty::PTR {
                        if let Some(reloc) = mem.data_ptr_relocs.as_slice().iter().find(|r| {
                            r.buf == buf && r.offset == total_off as usize && r.len == byte_len
                        }) {
                            vals[inst] = reloc.value;
                            continue;
                        }
                    }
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
                    let stored = vals[stored_v.index()];
                    match stored {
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
                        SimVal::Ptr { buf, offset } => {
                            let address = EvalMem::ptr_addr(buf, offset).to_le_bytes();
                            tmp[..byte_len].copy_from_slice(&address[..byte_len]);
                        }
                        SimVal::Uninit => return fail("store uninit", vec_ops_executed),
                    }
                    if let Err(outcome) = mem.write_bytes(buf, total_off, &tmp[..byte_len]) {
                        return EvalReport { outcome, vec_ops_executed };
                    }
                    if matches!(stored, SimVal::Ptr { .. }) {
                        mem.record_ptr(buf, total_off as usize, byte_len, stored);
                    }
                }
                Op::Memcpy | Op::Memset | Op::Memcmp => {
                    let dst = vals[o.value().index()];
                    let src = vals[o.value().index()];
                    let SimVal::Scalar(len) = vals[o.value().index()] else {
                        return fail("bulk memory operation with non-scalar length", vec_ops_executed);
                    };
                    let Ok(len) = usize::try_from(len) else {
                        return EvalReport { outcome: EvalOutcome::OutOfBounds, vec_ops_executed };
                    };
                    match mem.eval_bulk(op, dst, src, len) {
                        Ok(value) => vals[inst] = value,
                        Err(outcome) => return EvalReport { outcome, vec_ops_executed },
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
                Op::Call | Op::TailCall => {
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
                    if op == Op::Call
                        && matches!(info.name, "__rust_alloc" | "__rust_alloc_zeroed" | "__rust_dealloc")
                    {
                        match mem.eval_allocator(info.name, arg_vals.as_slice()) {
                            Ok(value) => vals[inst] = value,
                            Err(outcome) => return EvalReport { outcome, vec_ops_executed },
                        }
                        continue;
                    }
                    if op == Op::TailCall {
                        for &buf in slot_bufs {
                            mem.set_slot_liveness(buf, false);
                        }
                    }
                    // Execute the callee directly so even panic callees report their real trap code.
                    let sub =
                        eval_stage_b(info.view, arg_vals.as_slice(), mem, callees, depth + 1, alloc);
                    vec_ops_executed += sub.vec_ops_executed;
                    if op == Op::TailCall {
                        return EvalReport { outcome: sub.outcome, vec_ops_executed };
                    }
                    match sub.outcome {
                        EvalOutcome::Returned(rv, count) => {
                            if count >= 1 {
                                vals[inst] = SimVal::Scalar(rv[0]);
                            }
                        }
                        EvalOutcome::ReturnedVals(rv, count) => {
                            if count >= 1 {
                                vals[inst] = rv[0];
                            }
                        }
                        other => return EvalReport { outcome: other, vec_ops_executed },
                    }
                }
                Op::Jump | Op::Br | Op::Switch => {
                    let chosen = match op {
                        Op::Br => {
                            let SimVal::Scalar(c) = vals[o.value().index()] else {
                                return fail("br non-scalar cond", vec_ops_executed);
                            };
                            let then = o.target();
                            let otherwise = o.target();
                            if c != 0 { then } else { otherwise }
                        }
                        Op::Switch => {
                            let key = o.value();
                            let SimVal::Scalar(value) = vals[key.index()] else {
                                return fail("switch non-scalar key", vec_ops_executed);
                            };
                            let default = o.target();
                            o.cases(key).find(|(words, _)| {
                                words.iter().rev().fold(0u128, |acc, &word| {
                                    (acc << 32) | u128::from(word)
                                }) == value
                            }).map_or(default, |(_, target)| target)
                        }
                        _ => o.target(),
                    };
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
                    let mut scalars = [0u128; 2];
                    let mut values = [SimVal::Uninit; 2];
                    let mut has_ptr = false;
                    for (k, v) in rvals.iter().enumerate() {
                        values[k] = vals[v.index()];
                        match values[k] {
                            SimVal::Scalar(bits) => scalars[k] = bits,
                            SimVal::Ptr { .. } => has_ptr = true,
                            _ => return fail("return of uninit or vector", vec_ops_executed),
                        }
                    }
                    return EvalReport {
                        outcome: if has_ptr {
                            EvalOutcome::ReturnedVals(values, rvals.len())
                        } else {
                            EvalOutcome::Returned(scalars, rvals.len())
                        },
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
            rust_mem_config: RustMemOptConfig::default(),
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
        drop_outlined_helpers(opt_alg.outlined_helpers, alloc);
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
        drop_outlined_helpers(opt_bce.outlined_helpers, alloc);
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
        drop_outlined_helpers(opt_kb.outlined_helpers, alloc);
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
        drop_outlined_helpers(opt_vec.outlined_helpers, alloc);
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
        drop_outlined_helpers(opt_red.outlined_helpers, alloc);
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
        drop_outlined_helpers(opt_slp.outlined_helpers, alloc);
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
                enable_fastpath_split: false,
                enable_sese_outline: false,
                ..PgoInlineOutlineConfig::default()
            },
            rust_mem_config: RustMemOptConfig::default(),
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
        drop_outlined_helpers(opt_pgo.outlined_helpers, alloc);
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

// Keep reference IDs stable across the fixtures and the caller used by the escape control.
fn rust_alloc_refs(b: &mut Builder<Alloc<'_>>) -> [RefId; 3] {
    core::array::from_fn(|place| b.reference(RefKind::Func, place as u32))
}

fn rust_allocator_fixture<'a>(dealloc: bool, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let int = Param::of(Ty::I64);
    let ptr = Param::of(Ty::PTR);
    let sig = if dealloc {
        b.sig(Conv::C, Variadic::No, &[ptr, int, int], &[])
    } else {
        b.sig(Conv::C, Variadic::No, &[int, int], &[ptr])
    };
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    if dealloc {
        let _ = b.param(Ty::PTR);
    }
    let _ = b.param(Ty::I64);
    let _ = b.param(Ty::I64);
    // The evaluator supplies the allocator semantics by name.
    b.trap(99);
    b.finish_verified().expect("valid allocator fixture").into_func()
}

fn rust_allocator_entries<'a>(allocate: View<'a>, deallocate: View<'a>) -> [(RefId, CalleeInfo<'a>); 3] {
    [
        (RefId(0), CalleeInfo { name: "__rust_alloc", is_cold: false, is_panic: false, view: allocate }),
        (RefId(1), CalleeInfo { name: "__rust_alloc_zeroed", is_cold: false, is_panic: false, view: allocate }),
        (RefId(2), CalleeInfo { name: "__rust_dealloc", is_cold: false, is_panic: false, view: deallocate }),
    ]
}

enum RustHeapFixture {
    Stack { zeroed: bool, words: u32 },
    Forward { reverse: bool },
    Escape,
}

fn build_rust_heap_fixture(fixture: RustHeapFixture, alloc: Alloc<'_>) -> Func<Alloc<'_>> {
    let mut b = Builder::new_in(64, alloc);
    let int = Param::of(Ty::I64);
    let ptr = Param::of(Ty::PTR);
    let sig = match fixture {
        RustHeapFixture::Stack { .. } => b.sig(Conv::C, Variadic::No, &[int], &[int]),
        RustHeapFixture::Forward { .. } => {
            b.sig(Conv::C, Variadic::No, &[ptr, ptr, int], &[Param::of(Ty::I32)])
        }
        RustHeapFixture::Escape => b.sig(Conv::C, Variadic::No, &[int, Param::of(Ty::I1)], &[ptr]),
    };
    b.set_signature(sig);
    let [allocate, allocate_zeroed, deallocate] = rust_alloc_refs(&mut b);
    let alloc_sig = b.sig(Conv::C, Variadic::No, &[int, int], &[ptr]);
    let free_sig = b.sig(Conv::C, Variadic::No, &[ptr, int, int], &[]);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let attrs = MemAttrs::aligned(0);
    match fixture {
        RustHeapFixture::Stack { zeroed, words } => {
            let value = b.param(Ty::I64);
            let size = b.iconst(Ty::I64, u128::from(words * 8));
            let align = b.iconst(Ty::I64, 8);
            let allocator = if zeroed { allocate_zeroed } else { allocate };
            let p = b.call(Flags::NONE, allocator, alloc_sig, &[size, align]);
            b.store(Flags::NONE, value, p, 0, attrs);
            let loaded = b.load(Ty::I64, Flags::NONE, p, 0, attrs);
            let result = if zeroed {
                let untouched = b.load(Ty::I64, Flags::NONE, p, ((words - 1) * 8) as i32, attrs);
                b.binary(Op::Add, Flags::NONE, loaded, untouched)
            } else {
                loaded
            };
            let _ = b.call(Flags::NONE, deallocate, free_sig, &[p, size, align]);
            b.ret(&[result]);
        }
        RustHeapFixture::Forward { reverse } => {
            let src = b.param(Ty::PTR);
            let other = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let align = b.iconst(Ty::I64, 1);
            let p = b.call(Flags::NONE, allocate, alloc_sig, &[len, align]);
            b.bulk(Op::Memcpy, Flags::NONE, p, src, len, attrs);
            let (left, right) = if reverse { (other, p) } else { (p, other) };
            let result = b.memcmp(left, right, len, attrs);
            let _ = b.call(Flags::NONE, deallocate, free_sig, &[p, len, align]);
            b.ret(&[result]);
        }
        RustHeapFixture::Escape => {
            let value = b.param(Ty::I64);
            let release = b.param(Ty::I1);
            let free = b.create_block(BlockKind::Normal);
            let escape = b.create_block(BlockKind::Normal);
            let size = b.iconst(Ty::I64, 8);
            let p = b.call(Flags::NONE, allocate, alloc_sig, &[size, size]);
            b.store(Flags::NONE, value, p, 0, attrs);
            b.br(Flags::NONE, release, (free, &[]), (escape, &[]));
            b.begin(free);
            let _ = b.call(Flags::NONE, deallocate, free_sig, &[p, size, size]);
            b.trap(17);
            b.begin(escape);
            b.ret(&[p]);
        }
    }
    b.finish_verified().expect("valid Rust heap fixture").into_func()
}

/// The invariant: heap elimination preserves the loaded value and the byte comparison result.
/// The refinement: both allocator variants become stack slots, and the read-only copy forwards.
#[test]
fn dst_rust_mem_heap2stack_and_heapfwd_equivalence() {
    let alloc = heap().alloc();
    let allocate = rust_allocator_fixture(false, alloc);
    let deallocate = rust_allocator_fixture(true, alloc);
    let entries = rust_allocator_entries(allocate.view(), deallocate.view());
    let defaults = StageBOptConfig::for_arch(blaze_tier::Arch::Arm64, OptLevel::O2);
    let cfg = StageBOptConfig {
        opt_level: defaults.opt_level,
        simd_width: defaults.simd_width,
        egraph_fuel: defaults.egraph_fuel,
        autovec_fuel: defaults.autovec_fuel,
        pgo_config: PgoInlineOutlineConfig { tiny_callee_insts: 0, ..defaults.pgo_config },
        rust_mem_config: defaults.rust_mem_config,
        pgo_profile: defaults.pgo_profile,
        dependence_oracle: defaults.dependence_oracle,
        callees: SliceCalleeProvider { entries: &entries },
    };

    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let value = tape.int_in(i64::MIN..=i64::MAX, "stored word") as u64 as u128;
        let words = tape.int_in(2u32..=8, "allocation words");
        let len = tape.int_in(1usize..=8, "string length");
        let src = [tape.int_in(1u8..=253, "source byte"); 8];
        let mut other = src;
        let delta = tape.int_in(-1i16..=1, "tail byte difference");
        other[len - 1] = (i16::from(other[len - 1]) - delta) as u8;
        let reverse = tape.coin("reverse comparison");
        let expected_cmp = i32::from(if reverse { -delta } else { delta }) as u32 as u128;

        for (kernel, fixture, expected) in [
            ("heap2stack_alloc", RustHeapFixture::Stack { zeroed: false, words }, value),
            ("heap2stack_zeroed", RustHeapFixture::Stack { zeroed: true, words }, value),
            ("heapfwd_string", RustHeapFixture::Forward { reverse }, expected_cmp),
        ] {
            let forwards = matches!(fixture, RustHeapFixture::Forward { .. });
            let func = build_rust_heap_fixture(fixture, alloc);
            let opt = optimize_stage_b_pipeline(func.view(), &cfg, alloc).expect("opt Rust heap fixture");
            let eliminated = if forwards { opt.stats.heapfwd_eliminated } else { opt.stats.heap2stack_eliminated };
            let optimized = opt.drop_helpers_with(alloc);
            if eliminated == 0 {
                return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                    kernel,
                    why: "expected the allocation to be eliminated",
                }));
            }
            let run = |view| {
                let mut mem = EvalMem::new(alloc);
                let result = if forwards {
                    let src = mem.alloc_i64_slice(&[i64::from_le_bytes(src)]);
                    let other = mem.alloc_i64_slice(&[i64::from_le_bytes(other)]);
                    eval_stage_b(view, &[
                        SimVal::Ptr { buf: src, offset: 0 },
                        SimVal::Ptr { buf: other, offset: 0 },
                        SimVal::Scalar(len as u128),
                    ], &mut mem, &cfg.callees, 0, alloc)
                } else {
                    eval_stage_b(view, &[SimVal::Scalar(value)], &mut mem, &cfg.callees, 0, alloc)
                };
                mem.free();
                result.outcome
            };
            let before = run(func.view());
            let after = run(optimized.view());
            if before != EvalOutcome::Returned([expected, 0], 1) || before != after {
                return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                    kernel, before, after, mem_differs: false,
                }));
            }
        }
        Ok(())
    });
}

#[derive(Debug)]
enum EscapeControlFailure {
    UseAfterReturn,
    Unexpected(EvalOutcome, EvalOutcome),
}

impl fmt::Display for EscapeControlFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UseAfterReturn => f.write_str("promoting the escaping allocation caused use after return"),
            Self::Unexpected(before, after) => write!(f, "unexpected escape control result {before:?} -> {after:?}"),
        }
    }
}

blaze_sim::plants! {
    enum EscapeControlPlant breaks EscapeControlFailure {
        None,
        PromoteEscape => EscapeControlFailure::UseAfterReturn,
    }
}

/// The invariant: a pointer returned by an allocating callee remains readable in its caller.
/// The refinement: permitting the otherwise rejected promotion causes a dead-buffer read.
#[test]
fn the_oracle_catches_escape_unsafe_heap2stack() {
    use super::rust_mem_opt::{EscapeUnsafeHeap2Stack, NoRustMemPlant, optimize_rust_mem_with_policy};

    let alloc = heap().alloc();
    let allocate = rust_allocator_fixture(false, alloc);
    let deallocate = rust_allocator_fixture(true, alloc);
    let allocator_entries = rust_allocator_entries(allocate.view(), deallocate.view());
    let allocators = SliceCalleeProvider { entries: &allocator_entries };
    let escaping = build_rust_heap_fixture(RustHeapFixture::Escape, alloc);
    let mut b = Builder::new_in(64, alloc);
    let int = Param::of(Ty::I64);
    let sig = b.sig(Conv::C, Variadic::No, &[int], &[int]);
    let escape_sig = b.sig(Conv::C, Variadic::No, &[int, Param::of(Ty::I1)], &[Param::of(Ty::PTR)]);
    b.set_signature(sig);
    let _ = rust_alloc_refs(&mut b);
    let escape_ref = b.reference(RefKind::Func, 3);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let value = b.param(Ty::I64);
    let no_release = b.iconst(Ty::I1, 0);
    let p = b.call(Flags::NONE, escape_ref, escape_sig, &[value, no_release]);
    let loaded = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(0));
    b.ret(&[loaded]);
    let caller = b.finish_verified().expect("valid caller of escaping fixture").into_func();

    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: EscapeControlPlant| {
        let value = tape.int_in(i64::MIN..=i64::MAX, "escaping word") as u64 as u128;
        let config = super::RustMemOptConfig::default();
        let optimized = if plant.has(EscapeControlPlant::PromoteEscape) {
            optimize_rust_mem_with_policy::<EscapeUnsafeHeap2Stack, _>(escaping.view(), &allocators, config, alloc)
        } else {
            optimize_rust_mem_with_policy::<NoRustMemPlant, _>(escaping.view(), &allocators, config, alloc)
        }.expect("opt escaping allocation");
        let run = |view| {
            let [allocate, zeroed, deallocate] = allocator_entries;
            let entries = [
                allocate,
                zeroed,
                deallocate,
                (escape_ref, CalleeInfo { name: "escape_fixture", is_cold: false, is_panic: false, view }),
            ];
            let provider = SliceCalleeProvider { entries: &entries };
            let mut mem = EvalMem::new(alloc);
            let result = eval_stage_b(caller.view(), &[SimVal::Scalar(value)], &mut mem, &provider, 0, alloc);
            mem.free();
            result.outcome
        };
        let before = run(escaping.view());
        let after = run(optimized.func.view());
        if before == EvalOutcome::Returned([value, 0], 1) {
            if after == before {
                return Ok(());
            }
            if optimized.stats.heap2stack_eliminated > 0
                && after == EvalOutcome::EvalFailed("use of dead buffer")
            {
                return Err(Broken::Oracle(EscapeControlFailure::UseAfterReturn));
            }
        }
        Err(Broken::Oracle(EscapeControlFailure::Unexpected(before, after)))
    });
}

fn build_outline_dst<'a>(fastpath: bool, limit: u128, alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let params = [Param::of(Ty::I64); 2];
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &params[..if fastpath { 1 } else { 2 }],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let helper = fastpath.then(|| b.reference(RefKind::Func, 0));
    let entry = b.create_block(BlockKind::Normal);
    let hot = b.create_block(BlockKind::Normal);
    let cold = b.create_block(BlockKind::Normal);
    let merge = (!fastpath).then(|| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I64);
    let rare_flag = (!fastpath).then(|| b.param(Ty::I64));
    let bound = b.iconst(Ty::I64, limit);
    let ordinary = if let Some(flag) = rare_flag {
        let zero = b.iconst(Ty::I64, 0);
        b.icmp(IntCond::Eq, flag, zero)
    } else {
        b.icmp(IntCond::Ult, x, bound)
    };
    b.br(Flags::NONE, ordinary, (hot, &[]), (cold, &[]));

    b.begin(hot);
    let one = b.iconst(Ty::I64, 1);
    let incremented = b.binary(Op::Add, Flags::NONE, x, one);
    if let Some(merge) = merge {
        b.jump((merge, &[incremented]));
    } else {
        b.ret(&[incremented]);
    }

    b.begin(cold);
    if let Some(helper) = helper {
        let result = b.call(Flags::NONE, helper, sig, &[x]);
        b.ret(&[result]);
    } else if let Some(merge) = merge {
        let difference = b.binary(Op::Sub, Flags::NONE, x, bound);
        let squared = b.binary(Op::Mul, Flags::NONE, difference, difference);
        let result = b.binary(Op::Xor, Flags::NONE, squared, x);
        b.jump((merge, &[result]));
        b.begin(merge);
        let result = b.param(Ty::I64);
        b.ret(&[result]);
    }
    b.finish_verified().expect("valid outlining fixture").into_func()
}

/// The invariant: extracted cold helpers preserve results on both edges of the original branch.
/// The refinement: fastpath splitting leaves a call-free caller with a tail call to the slow
/// helper, and SESE outlining moves the cold computation behind a helper call before rejoining.
#[test]
fn dst_fastpath_split_and_sese_cold_outline_equivalence() {
    use super::pgo_inline_outline::OutlinedKind;

    let alloc = heap().alloc();
    // This fixture's original hot helper has the unary signature required by the slow path.
    let (_, original_helper, _, _) = build_pgo_hot_cold_graph(alloc);
    let original_entries = [(RefId(0), CalleeInfo {
        name: "outline_dst_slow_step",
        is_cold: false,
        is_panic: false,
        view: original_helper.view(),
    })];
    blaze_sim::check(Config::cases(32), |tape: &Tape| {
        let limit = tape.int_in(1u64..=64, "outline limit");
        let hot = tape.int_in(0..=limit - 1, "hot input");
        let cold = limit + tape.int_in(0u64..=64, "cold input offset");
        for (fastpath, kernel) in [(true, "fastpath_split"), (false, "sese_cold_outline")] {
            let before = build_outline_dst(fastpath, u128::from(limit), alloc);
            let originals = if fastpath { &original_entries[..] } else { &[] };
            let weights = [
                BlockWeight { block: 0, count: 1000 },
                BlockWeight { block: 1, count: 1000 },
                BlockWeight { block: 2, count: 0 },
            ];
            let provider = SliceCalleeProvider { entries: originals };
            let cfg = StageBOptConfig {
                opt_level: OptLevel::O3,
                simd_width: TargetSimdWidth::for_arch(blaze_tier::Arch::Arm64),
                // Keep block indices stable until the outlining pass consumes the profile.
                egraph_fuel: EgraphBceFuel { max_rewrites: 0, ..EgraphBceFuel::default() },
                autovec_fuel: AutovecFuel::default(),
                pgo_config: PgoInlineOutlineConfig {
                    max_inlines_per_func: 0,
                    ..PgoInlineOutlineConfig::default()
                },
                rust_mem_config: RustMemOptConfig::default(),
                pgo_profile: PgoProfileView {
                    entry_count: 1000,
                    blocks: &weights,
                    call_sites: &[],
                    branches: &[],
                },
                dependence_oracle: PresburgerDependenceOracle,
                callees: provider,
            };
            let opt = optimize_stage_b_pipeline(before.view(), &cfg, alloc).expect("opt outlining");
            let result = (|| {
                let [helper] = opt.outlined_helpers.as_slice() else {
                    return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                        kernel, why: "expected one outlined helper",
                    }));
                };
                let view = opt.func.view();
                let extracted = if fastpath {
                    opt.stats.fastpath_splits > 0
                        && helper.kind == OutlinedKind::FastPathSlow
                        && count_op(view, Op::Call) == 0
                        && count_op(view, Op::TailCall) == 1
                        && (0..view.len()).any(|i| view.op(i) == Op::TailCall
                            && view.operands(i).reference() == helper.ref_id)
                } else {
                    opt.stats.sese_cold_outlined > 0
                        && matches!(helper.kind, OutlinedKind::SeseCold(_))
                };
                if !extracted {
                    return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                        kernel, why: "missing expected cold extraction",
                    }));
                }
                let outlined_entry = (helper.ref_id, CalleeInfo {
                    name: if fastpath { "f.slow" } else { "f.cold" },
                    is_cold: true,
                    is_panic: false,
                    view: helper.func.view(),
                });
                let entries = [outlined_entry, original_entries[0]];
                let after_provider = SliceCalleeProvider {
                    entries: &entries[..1 + originals.len()],
                };
                for (rare_flag, input) in [hot, cold].into_iter().enumerate() {
                    let args = [SimVal::Scalar(u128::from(input)), SimVal::Scalar(rare_flag as u128)];
                    let args = &args[..if fastpath { 1 } else { 2 }];
                    let mut before_mem = EvalMem::new(alloc);
                    let mut after_mem = EvalMem::new(alloc);
                    let before = eval_stage_b(
                        before.view(), args, &mut before_mem, &cfg.callees, 0, alloc,
                    ).outcome;
                    let after = eval_stage_b(
                        view, args, &mut after_mem, &after_provider, 0, alloc,
                    ).outcome;
                    before_mem.free();
                    after_mem.free();
                    if !matches!(before, EvalOutcome::Returned(_, 1)) || before != after {
                        return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                            kernel, before, after, mem_differs: false,
                        }));
                    }
                }
                Ok(())
            })();
            drop_outlined_helpers(opt.outlined_helpers, alloc);
            result?;
        }
        Ok(())
    });
}

fn build_dst_enum_tag_phi<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let slot = b.slot(1, 0, blaze_lir::func::SlotKind::Temp);
    let entry = b.create_block(BlockKind::Normal);
    let zero_arm = b.create_block(BlockKind::Normal);
    let one_arm = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);
    let check = b.create_block(BlockKind::Normal);
    let zero_result = b.create_block(BlockKind::Normal);
    let one_result = b.create_block(BlockKind::Normal);
    let inconsistent = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let x = b.param(Ty::I32);
    b.slot_live(slot);
    let addr = b.slot_addr(slot);
    let zero = b.iconst(Ty::I8, 0);
    let one = b.iconst(Ty::I8, 1);
    let zero32 = b.iconst(Ty::I32, 0);
    let cond = b.icmp(IntCond::Eq, x, zero32);
    b.br(Flags::NONE, cond, (zero_arm, &[]), (one_arm, &[]));

    for (arm, tag) in [(zero_arm, zero), (one_arm, one)] {
        b.begin(arm);
        b.store(Flags::NONE, tag, addr, 0, MemAttrs::aligned(0));
        b.jump((merge, &[]));
    }

    b.begin(merge);
    let tag = b.load(Ty::I8, Flags::NONE, addr, 0, MemAttrs::aligned(0));
    let is_zero = b.icmp(IntCond::Eq, tag, zero);
    b.br(Flags::NONE, is_zero, (check, &[]), (one_result, &[]));

    b.begin(check);
    let tag = b.load(Ty::I8, Flags::NONE, addr, 0, MemAttrs::aligned(0));
    let still_zero = b.icmp(IntCond::Eq, tag, zero);
    b.br(Flags::NONE, still_zero, (zero_result, &[]), (inconsistent, &[]));

    for (block, value) in [(zero_result, 19), (one_result, 47), (inconsistent, 83)] {
        b.begin(block);
        b.slot_dead(slot);
        let value = b.iconst(Ty::I32, value);
        b.ret(&[value]);
    }
    b.finish_verified().expect("valid enum tag phi fixture").into_func()
}

fn build_dst_pointer_bump<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let loop_block = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let count = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let stride = b.iconst(Ty::I64, 8);
    b.jump((loop_block, &[base, count, zero]));

    b.begin(loop_block);
    let ptr = b.param(Ty::PTR);
    let left = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let next = b.ptr_add(Flags::NONE, ptr, stride);
    let item = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(0));
    let sum = b.binary(Op::Add, Flags::NONE, acc, item);
    let remaining = b.binary(Op::Sub, Flags::NONE, left, one);
    let again = b.icmp(IntCond::Ne, remaining, zero);
    b.br(Flags::NONE, again, (loop_block, &[next, remaining, sum]), (exit, &[sum]));

    b.begin(exit);
    let result = b.param(Ty::I64);
    b.ret(&[result]);
    b.finish_verified().expect("valid pointer bump fixture").into_func()
}

fn build_dst_slicecmp<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let lhs = b.param(Ty::PTR);
    let rhs = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let cmp = b.memcmp(lhs, rhs, len, MemAttrs::aligned(0));
    let zero = b.iconst(Ty::I32, 0);
    let lt = b.icmp(IntCond::Slt, cmp, zero);
    let gt = b.icmp(IntCond::Sgt, cmp, zero);
    let lt = b.convert(Op::Zext, Flags::NONE, Ty::I32, lt);
    let gt = b.convert(Op::Zext, Flags::NONE, Ty::I32, gt);
    let sign = b.binary(Op::Sub, Flags::NONE, gt, lt);
    b.ret(&[sign]);
    b.finish_verified().expect("valid slice comparison fixture").into_func()
}

const DST_SWITCH_STRINGS: [&[u8]; 5] = [b"a", b"berry", b"cat", b"drizzle", b"fallback"];

fn build_dst_switch_lut<'a>(
    ints: &[u32],
    strings: bool,
    alloc: Alloc<'a>,
) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let inputs = [Param::of(Ty::I32)];
    let int_result = [Param::of(Ty::I32)];
    let str_result = [Param::of(Ty::PTR), Param::of(Ty::I64)];
    let results: &[Param] = if strings { &str_result } else { &int_result };
    let sig = b.sig(Conv::C, Variadic::No, &inputs, results);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let default = b.create_block(BlockKind::Normal);
    let n = if strings { 4 } else { ints.len() - 1 };
    let mut cases: [(u128, (Block, &[Value])); 8] = [(0, (default, &[])); 8];
    for (key, case) in cases[..n].iter_mut().enumerate() {
        *case = (key as u128, (b.create_block(BlockKind::Normal), &[]));
    }
    b.begin(entry);
    let key = b.param(Ty::I32);
    b.switch(key, (default, &[]), &cases[..n]);
    for (index, block) in cases[..n]
        .iter()
        .map(|&(_, (block, _))| block)
        .chain(core::iter::once(default))
        .enumerate()
    {
        b.begin(block);
        if strings {
            let bytes = DST_SWITCH_STRINGS[index];
            let data = b.data(bytes, 0, &[]);
            let ptr = b.data_addr(data);
            let len = b.iconst(Ty::I64, bytes.len() as u128);
            b.ret(&[ptr, len]);
        } else {
            let value = b.iconst(Ty::I32, u128::from(ints[index]));
            b.ret(&[value]);
        }
    }
    b.finish_verified().expect("valid dense switch fixture").into_func()
}

fn check_idiom_scalar(
    kernel: &'static str,
    before: View<'_>,
    after: View<'_>,
    args: &[SimVal],
    expected: u128,
    mem: &mut EvalMem<'_>,
    alloc: Alloc<'_>,
) -> Result<(), Broken<OptMismatch>> {
    let before = eval_stage_b(before, args, mem, &NoCallees, 0, alloc).outcome;
    let after = eval_stage_b(after, args, mem, &NoCallees, 0, alloc).outcome;
    if before != EvalOutcome::Returned([expected, 0], 1) || before != after {
        return Err(Broken::Oracle(OptMismatch::ValueOrMem {
            kernel,
            before,
            after,
            mem_differs: false,
        }));
    }
    Ok(())
}

fn dst_returned_string<'m>(outcome: &EvalOutcome, mem: &'m EvalMem<'_>) -> Option<&'m [u8]> {
    let EvalOutcome::ReturnedVals([SimVal::Ptr { buf, offset }, SimVal::Scalar(len)], 2) =
        *outcome
    else {
        return None;
    };
    mem.checked_read(buf, offset, usize::try_from(len).ok()?).ok()
}

/// The invariant: the pipeline exercises each rewrite on an observable fixture.
/// The refinement: tag promotion, pointer bumping, slice comparison, and dense lookups preserve
/// the scalar result or the live bytes and length of a returned static string.
#[test]
fn dst_tagphi_bump_slicecmp_switch_lut_equivalence() {
    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let alloc = heap().alloc();
        let cfg = StageBOptConfig::for_arch(blaze_tier::Arch::Arm64, OptLevel::O3);
        let n = tape.int_in(1usize..=8, "pointer iteration length");
        let words = core::array::from_fn::<_, 8, _>(|_| tape.int_in(-900i64..=900, "word"));
        let lhs = core::array::from_fn::<_, 8, _>(|_| tape.int_in(1u8..=254, "slice byte"));
        let strided_len = tape.int_in(2usize..=8, "slice length");
        let arm_count = tape.int_in(4usize..=8, "switch arm count");
        let ints = core::array::from_fn::<_, 9, _>(|_| tape.int_in(0u32..=1_000_000, "switch result"));
        let input = tape.int_in(1u32..=1000, "nonzero enum input");

        let tagphi = build_dst_enum_tag_phi(alloc);
        let bump = build_dst_pointer_bump(alloc);
        let compare = build_dst_slicecmp(alloc);
        let switch_int = build_dst_switch_lut(&ints[..=arm_count], false, alloc);
        let switch_str = build_dst_switch_lut(&[], true, alloc);

        for (kernel, baseline) in [
            ("tagphi", tagphi),
            ("bump", bump),
            ("slicecmp", compare),
            ("integer switch LUT", switch_int),
            ("string switch LUT", switch_str),
        ] {
            let optimized = optimize_stage_b_pipeline(baseline.view(), &cfg, alloc)
                .expect("optimize Rust idiom");
            let reached = match kernel {
                "tagphi" => optimized.stats.tagphi_promoted,
                "bump" => optimized.stats.bump_rewrites,
                "slicecmp" => optimized.stats.slicecmp_inlined,
                _ => optimized.stats.switch_lut_emitted,
            };
            let optimized = optimized.drop_helpers_with(alloc);
            if reached == 0 {
                return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                    kernel,
                    why: "expected rewrite was not reached",
                }));
            }

            let mut mem = EvalMem::new(alloc);
            let result = (|| {
                let scalar = |args: &[SimVal], expected, mem: &mut EvalMem<'_>| {
                    check_idiom_scalar(
                        kernel, baseline.view(), optimized.view(), args, expected, mem, alloc,
                    )
                };
                match kernel {
                    "tagphi" => {
                        scalar(&[SimVal::Scalar(0)], 19, &mut mem)?;
                        scalar(&[SimVal::Scalar(u128::from(input))], 47, &mut mem)?;
                    }
                    "bump" => {
                        let buf = mem.alloc_i64_slice(&words);
                        let expected = words[..n].iter().sum::<i64>() as u64 as u128;
                        check_idiom_scalar(
                            kernel,
                            baseline.view(),
                            optimized.view(),
                            &[SimVal::Ptr { buf, offset: 0 }, SimVal::Scalar(n as u128)],
                            expected,
                            &mut mem,
                            alloc,
                        )?;
                    }
                    "slicecmp" => {
                        scalar(&[SimVal::Scalar(0); 3], 0, &mut mem)?;
                        let a = mem.alloc_buf(lhs.len());
                        let b = mem.alloc_buf(lhs.len());
                        mem.write_bytes(a, 0, &lhs).expect("initialize left slice");
                        for (len, diff, expected) in [
                            (1, Some((0, 1i16)), u32::MAX),
                            (strided_len, Some((0, -1)), 1),
                            (strided_len, Some((strided_len - 1, 1)), u32::MAX),
                            (strided_len, None, 0),
                        ] {
                            let mut rhs = lhs;
                            if let Some((index, delta)) = diff {
                                rhs[index] = (i16::from(rhs[index]) + delta) as u8;
                            }
                            mem.write_bytes(b, 0, &rhs).expect("initialize right slice");
                            scalar(
                                &[
                                    SimVal::Ptr { buf: a, offset: 0 },
                                    SimVal::Ptr { buf: b, offset: 0 },
                                    SimVal::Scalar(len as u128),
                                ],
                                u128::from(expected),
                                &mut mem,
                            )?;
                        }
                    }
                    "integer switch LUT" => {
                        for key in (0..=arm_count).chain(core::iter::once(u32::MAX as usize)) {
                            scalar(
                                &[SimVal::Scalar(key as u128)],
                                u128::from(ints[key.min(arm_count)]),
                                &mut mem,
                            )?;
                        }
                    }
                    _ => {
                        for key in (0..=4).chain(core::iter::once(u32::MAX as usize)) {
                            let args = [SimVal::Scalar(key as u128)];
                            let before =
                                eval_stage_b(baseline.view(), &args, &mut mem, &NoCallees, 0, alloc)
                                    .outcome;
                            let after =
                                eval_stage_b(optimized.view(), &args, &mut mem, &NoCallees, 0, alloc)
                                    .outcome;
                            let expected = Some(DST_SWITCH_STRINGS[key.min(4)]);
                            if dst_returned_string(&before, &mem) != expected
                                || dst_returned_string(&after, &mem) != expected
                            {
                                return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                                    kernel,
                                    before,
                                    after,
                                    mem_differs: true,
                                }));
                            }
                        }
                    }
                }
                Ok(())
            })();
            mem.free();
            result?;
        }
        Ok(())
    });
}

fn build_stackcolor_fixture(slots: usize, overlap: bool, alloc: Alloc<'_>) -> Func<Alloc<'_>> {
    use blaze_lir::func::SlotKind;

    let mut b = Builder::new_in(64, alloc);
    let params = [Param::of(Ty::I64), Param::of(Ty::I64)];
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let lhs = b.param(Ty::I64);
    let rhs = b.param(Ty::I64);
    let attrs = MemAttrs::aligned(3);
    if overlap {
        let a = b.slot(8, 3, SlotKind::Temp);
        let c = b.slot(8, 3, SlotKind::Temp);
        b.slot_live(a);
        b.slot_live(c);
        let pa = b.slot_addr(a);
        let pc = b.slot_addr(c);
        b.store(Flags::NONE, lhs, pa, 0, attrs);
        b.store(Flags::NONE, rhs, pc, 0, attrs);
        let sa = b.load(Ty::I64, Flags::NONE, pa, 0, attrs);
        let sc = b.load(Ty::I64, Flags::NONE, pc, 0, attrs);
        b.slot_dead(c);
        b.slot_dead(a);
        let diff = b.binary(Op::Sub, Flags::NONE, sa, sc);
        b.ret(&[diff]);
    } else {
        let mut value = lhs;
        for _ in 0..slots {
            let slot = b.slot(8, 3, SlotKind::Temp);
            b.slot_live(slot);
            let ptr = b.slot_addr(slot);
            b.store(Flags::NONE, value, ptr, 0, attrs);
            let loaded = b.load(Ty::I64, Flags::NONE, ptr, 0, attrs);
            b.slot_dead(slot);
            value = b.binary(Op::Add, Flags::NONE, loaded, rhs);
        }
        b.ret(&[value]);
    }
    b.finish_verified().expect("valid stackcolor fixture").into_func()
}

fn eval_stackcolor_fixture(view: View<'_>, lhs: i64, rhs: i64, alloc: Alloc<'_>) -> EvalOutcome {
    let args = [SimVal::Scalar(lhs as u64 as u128), SimVal::Scalar(rhs as u64 as u128)];
    let mut mem = EvalMem::new(alloc);
    let result = eval_stage_b(view, &args, &mut mem, &NoCallees, 0, alloc);
    mem.free();
    result.outcome
}

/// The invariant: the sequence of loads observes each preceding store.
/// The refinement: exact stack coloring reuses storage across disjoint lifetimes.
#[test]
fn dst_exact_chordal_stackcolor_equivalence() {
    let alloc = heap().alloc();
    let config = StageBOptConfig::for_arch(blaze_tier::Arch::Arm64, OptLevel::O3);
    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let slots = tape.int_in(3usize..=6, "stack slots");
        let input = tape.int_in(-100_000i64..=100_000, "stack input");
        let step = tape.int_in(1i64..=256, "stack step");
        let func = build_stackcolor_fixture(slots, false, alloc);
        let optimized = optimize_stage_b_pipeline(func.view(), &config, alloc).expect("color slots");
        let stats = optimized.stats;
        let colored = optimized.drop_helpers_with(alloc);
        if stats.stackcolor_slots_merged == 0 || stats.stackcolor_bytes_saved == 0 {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "disjoint_stackcolor",
                why: "no slot merge or bytes saved",
            }));
        }
        let before = eval_stackcolor_fixture(func.view(), input, step, alloc);
        let after = eval_stackcolor_fixture(colored.view(), input, step, alloc);
        let expected = EvalOutcome::Returned([(input + slots as i64 * step) as u64 as u128, 0], 1);
        if before != expected || after != before {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "disjoint_stackcolor",
                before,
                after,
                mem_differs: false,
            }));
        }
        Ok(())
    });
}

#[test]
fn stackcolor_preserves_implicit_slot_after_explicit_slot_dies() {
    use blaze_lir::func::SlotKind;
    use super::rust_mem_opt::{RustMemOptConfig, optimize_rust_mem};

    let alloc = heap().alloc();
    let mut b = Builder::new_in(64, alloc);
    let word = Param::of(Ty::I64);
    let sig = b.sig(Conv::C, Variadic::No, &[word, word], &[word]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let lhs = b.param(Ty::I64);
    let rhs = b.param(Ty::I64);
    let attrs = MemAttrs::aligned(3);
    let explicit = b.slot(8, 3, SlotKind::Temp);
    let implicit = b.slot(8, 3, SlotKind::Temp);

    b.slot_live(explicit);
    let ptr = b.slot_addr(explicit);
    b.store(Flags::NONE, lhs, ptr, 0, attrs);
    let lhs = b.load(Ty::I64, Flags::NONE, ptr, 0, attrs);
    b.slot_dead(explicit);

    let ptr = b.slot_addr(implicit);
    b.store(Flags::NONE, rhs, ptr, 0, attrs);
    let rhs = b.load(Ty::I64, Flags::NONE, ptr, 0, attrs);
    let result = b.binary(Op::Add, Flags::NONE, lhs, rhs);
    b.ret(&[result]);
    let baseline = b.finish_verified().expect("valid mixed-lifetime fixture").into_func();
    let optimized = optimize_rust_mem(
        baseline.view(), &NoCallees, RustMemOptConfig::default(), alloc,
    ).expect("color mixed-lifetime slots");

    assert_eq!(optimized.stats.stackcolor_slots_merged, 0);
    assert_eq!(optimized.func.view().slots.len(), 2);
    let before = eval_stackcolor_fixture(baseline.view(), -17, 42, alloc);
    let after = eval_stackcolor_fixture(optimized.func.view(), -17, 42, alloc);
    assert_eq!(before, EvalOutcome::Returned([25, 0], 1));
    assert_eq!(after, before);
}

blaze_sim::plants! {
    enum StackColorControlPlant breaks OptMismatch {
        None,
        Overlap => OptMismatch::ValueOrMem { kernel: "overlap_stackcolor", .. },
    }
}

/// The invariant: simultaneously live slots retain independent values through both reads.
/// The refinement: the overlap plant merges the slots and makes the two reads equal.
#[test]
fn the_oracle_catches_overlap_stack_color_slots() {
    use super::rust_mem_opt::{
        NoRustMemPlant, OverlapStackColorSlots, RustMemOptConfig, optimize_rust_mem_with_policy,
    };

    let alloc = heap().alloc();
    let func = build_stackcolor_fixture(2, true, alloc);
    let config = RustMemOptConfig::default();
    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: StackColorControlPlant| {
        let lhs = tape.int_in(-100_000i64..=-1, "left slot value");
        let rhs = tape.int_in(1i64..=100_000, "right slot value");
        let optimized = if plant.has(StackColorControlPlant::Overlap) {
            optimize_rust_mem_with_policy::<OverlapStackColorSlots, _>(
                func.view(), &NoCallees, config, alloc,
            )
        } else {
            optimize_rust_mem_with_policy::<NoRustMemPlant, _>(
                func.view(), &NoCallees, config, alloc,
            )
        }
        .expect("optimize overlapping slots");
        let before = eval_stackcolor_fixture(func.view(), lhs, rhs, alloc);
        let after = eval_stackcolor_fixture(optimized.func.view(), lhs, rhs, alloc);
        let expected = EvalOutcome::Returned([(lhs - rhs) as u64 as u128, 0], 1);
        if before != expected {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "overlap_stackcolor",
                why: "the original function did not read back both stored values",
            }));
        }
        let merged = optimized.stats.stackcolor_slots_merged;
        if merged == 1 && after == EvalOutcome::Returned([0, 0], 1) {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "overlap_stackcolor",
                before,
                after,
                mem_differs: false,
            }));
        }
        if merged != 0 || after != before {
            return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                kernel: "overlap_stackcolor",
                why: "unexpected outcome or merge count in stack color control",
            }));
        }
        Ok(())
    });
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
    drop_outlined_helpers(shift_opt.outlined_helpers, alloc);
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
    drop_outlined_helpers(dist_opt.outlined_helpers, alloc);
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
