//! Single-pass scalar x86-64 selector. Each SSA index names a fixed frame home.
//! This makes forward block references and calls independent of register state.

use blaze_code::unwind::Frame;
use blaze_lir::{Block, ConversionOp, FloatCond, IntCond, LegalOp, Op, Ty, View, Verified};
use blaze_lir::func::{Conv, Ext, FnAttrs, ParamKind, ParamRec, RefId, Sig, SigId, SigRec};
use blaze_own::{Alloc, Int, cap};
use blaze_tier::{Emitted, Machine, Names, Reloc, RelocKind, TierError};
use crate::{ScratchVecGuard, guard_scratch};
use crate::lower_shared::{ConversionPlan, ConversionReject, ConversionShape, emit_x64_fp_to_i128, i128_to_fp_name};
use crate::opt::CallMode;
use crate::opt::enc_x64::{self as x64, Cc, RAX, RBP, RCX, RDI, RDX, RSI, RSP, R10, R11, XReg};
use crate::opt::x86_64::{
    X64Abi, X64ArgLoc, X64EmitCtx, cc_of, emit_fp_to_integer, emit_int_to_fp,
    emit_scalar_count, emit_scalar_div, emit_scalar_fcmp, emit_scalar_round,
    emit_scalar_minmax, emit_x64_intrinsic_trap, extract_const_u64, mem_bytes_of,
    next_x64_arg, patch_rel32, resolve_x64_func,
};
use crate::scalar::{align_u32, to_idx, u32_or_max as u32_of};

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum TpdeX64Bail {
    Limit,
    Abi,
    Unsupported(Op),
    Conversion { op: Op, reason: ConversionReject },
    Error(TierError),
}

type Bail = TpdeX64Bail;

// Stay below a guard page including the frame record. Larger bodies need
// the full selector's frame layout and spill-slot reuse.
const MAX_FRAME: u32 = 4064;
const MAX_BLOCKS: usize = 256;

fn home(v: u32) -> i32 {
    // Verified SSA references satisfy v < view.len(). The MAX_FRAME gate in
    // emit bounds every eight-byte home, including its negative displacement.
    -8 * (v.cast_signed() + 1)
}

// High words follow the low-word bank. The last i128 SSA index bounds this
// second bank, so ordinary scalar frames retain their original layout.
fn high_home(view: &View<'_>, low: i32) -> i32 {
    low - u32_of(view.len()).cast_signed() * 8
}

fn scalar_ty(ty: Ty) -> bool {
    matches!(ty, Ty::I1 | Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR | Ty::F32 | Ty::F64)
}

fn signature(sig: Sig<'_>) -> Result<(X64Abi, bool), Bail> {
    let abi = X64Abi::of_signature(sig).ok_or(Bail::Abi)?;
    let max_results = if abi == X64Abi::Win64 { 1 } else { 2 };
    if sig.bits & SigRec::VARIADIC != 0 || sig.rets.len() > max_results {
        return Err(Bail::Abi);
    }
    if sig.params.len() > 64 {
        return Err(Bail::Limit);
    }
    for (k, p) in sig.params.iter().chain(sig.rets.iter()).enumerate() {
        let ty = Ty(p.ty);
        match ParamKind::from_byte(p.kind) {
            Some(ParamKind::Value) if scalar_ty(ty) => {}
            Some(ParamKind::Value) if ty == Ty::I128 && abi == X64Abi::SysV64
                && (k < sig.params.len() || sig.rets.len() == 1) => {}
            Some(ParamKind::Sret) if k == 0 && ty == Ty::PTR && sig.rets.is_empty() => {}
            Some(ParamKind::Value | ParamKind::Sret | ParamKind::Byval) | None => return Err(Bail::Abi),
        }
    }
    Ok((abi, Conv::from_byte(sig.conv) == Some(Conv::BlazeResult)))
}

// The ABI can leave high bits undefined. Every frame home, including a float
// passed in a stack slot, holds a zero-extended bit pattern.
fn receive(code: &mut cap::Vec<u8>, ty: Ty, reg: XReg, dst: i32) using alloc: Alloc<'_> {
    if matches!(ty, Ty::F32 | Ty::F64) {
        x64::mov_xmm_to_gpr(code, ty == Ty::F64, R10, reg);
        x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, dst);
    } else {
        X64EmitCtx::narrow_x64(code, reg, ty.bits(64));
        x64::store_disp(&mut (&mut *code, alloc), 8, reg, RBP, dst);
    }
}

fn send_gpr(code: &mut cap::Vec<u8>, p: &ParamRec, reg: XReg, src: i32) using alloc: Alloc<'_> {
    x64::load_disp(&mut (&mut *code, alloc), 8, reg, RBP, src);
    if Ext::from_byte(p.ext) == Some(Ext::Sext) && Ty(p.ty).bits(64) < 64 {
        X64EmitCtx::extend_x64(code, reg, reg, Ty(p.ty).bits(64), true);
    }
}

/// The same ABI cursor assigns incoming and outgoing arguments. No register
/// move can destroy another source, since either all sources or all destinations
/// are frame homes. R10 is outside both argument banks.
fn arguments(
    code: &mut cap::Vec<u8>, view: &View<'_>, sig: Sig<'_>, abi: X64Abi, outgoing: Option<&[u32]>,
) -> Result<u32, Bail> using alloc: Alloc<'_> {
    let (mut gp, mut fp, mut stack) = (0, 0, 0);
    for (k, p) in sig.params.iter().enumerate() {
        let loc = next_x64_arg(view, abi, k, p, &mut gp, &mut fp, &mut stack);
        let ty = Ty(p.ty);
        let slot = home(match outgoing {
            Some(args) => *args.get(k).ok_or(Bail::Abi)?,
            None => u32_of(k),
        });
        match loc {
            X64ArgLoc::Gpr(r) => {
                if outgoing.is_some() {
                    send_gpr(code, p, r, slot);
                } else {
                    receive(code, ty, r, slot);
                }
            }
            X64ArgLoc::Xmm(r) => {
                if outgoing.is_some() {
                    x64::load_fp_disp(code, ty == Ty::F64, r, RBP, slot);
                } else {
                    receive(code, ty, r, slot);
                }
            }
            X64ArgLoc::Stack(off) => {
                let base = if outgoing.is_some() { abi.shadow_bytes() } else { abi.incoming_stack_base() };
                let disp = base.checked_add_unsigned(off).ok_or(Bail::Error(TierError::TooLarge {
                    tier: blaze_tier::TierName::Fast, what: "x86-64 stack argument displacement",
                }))?;
                if outgoing.is_some() {
                    send_gpr(code, p, R10, slot);
                    x64::store_disp(&mut (&mut *code, alloc), 8, R10, RSP, disp);
                } else {
                    x64::load_disp(&mut (&mut *code, alloc), 8, R10, RBP, disp);
                    X64EmitCtx::narrow_x64(code, R10, ty.bits(64));
                    x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, slot);
                }
            }
            X64ArgLoc::GprPair(lo, hi) => {
                for (reg, disp) in [(lo, slot), (hi, high_home(view, slot))] {
                    if outgoing.is_some() {
                        x64::load_disp(&mut (&mut *code, alloc), 8, reg, RBP, disp);
                    } else {
                        x64::store_disp(&mut (&mut *code, alloc), 8, reg, RBP, disp);
                    }
                }
            }
            X64ArgLoc::StackPair(off) => {
                let base = if outgoing.is_some() { abi.shadow_bytes() } else { abi.incoming_stack_base() };
                let disp = base.checked_add_unsigned(off).ok_or(Bail::Limit)?;
                for (local, remote) in [(slot, disp), (high_home(view, slot), disp.checked_add(8).ok_or(Bail::Limit)?)] {
                    if outgoing.is_some() {
                        x64::load_disp(&mut (&mut *code, alloc), 8, R10, RBP, local);
                        x64::store_disp(&mut (&mut *code, alloc), 8, R10, RSP, remote);
                    } else {
                        x64::load_disp(&mut (&mut *code, alloc), 8, R10, RBP, remote);
                        x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, local);
                    }
                }
            }
            X64ArgLoc::SysVByval { .. }
            | X64ArgLoc::Win64ByvalGpr { .. } | X64ArgLoc::Win64ByvalStack { .. } => return Err(Bail::Abi),
        }
    }
    stack.checked_add_signed(abi.shadow_bytes()).ok_or(Bail::Limit)
}

fn results(
    code: &mut cap::Vec<u8>, view: &View<'_>, sig: Sig<'_>, carry: bool, homes: &[i32; 2], returning: bool,
) using alloc: Alloc<'_> {
    if carry {
        let &[first, second] = homes;
        let ok = if let [value, _] = sig.rets { Some(value) } else { None };
        let flag = if ok.is_some() { second } else { first };
        if returning {
            if let Some(p) = ok {
                send_gpr(code, p, RAX, first);
            }
            // R10 survives frame teardown. Shift bit zero into CF immediately before RET.
            x64::load_disp(&mut (&mut *code, alloc), 8, R10, RBP, flag);
        } else {
            // Narrowing the success value can clobber CF.
            x64::setcc_zext(code, Cc::B, R10);
            x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, flag);
            if let Some(p) = ok {
                receive(code, Ty(p.ty), RAX, first);
            }
        }
        return;
    }
    let (mut gp, mut fp) = (0, 0);
    for (p, &slot) in sig.rets.iter().zip(homes) {
        let ty = Ty(p.ty);
        if ty == Ty::I128 {
            // signature() guarantees a single SysV result in RDX:RAX.
            for (reg, disp) in [(RAX, slot), (RDX, high_home(view, slot))] {
                if returning {
                    x64::load_disp(&mut (&mut *code, alloc), 8, reg, RBP, disp);
                } else {
                    x64::store_disp(&mut (&mut *code, alloc), 8, reg, RBP, disp);
                }
            }
            return;
        }
        let float = matches!(ty, Ty::F32 | Ty::F64);
        let reg = if float {
            fp += 1;
            fp - 1
        } else {
            gp += 1;
            if gp == 1 { RAX } else { RDX }
        };
        if !returning {
            receive(code, ty, reg, slot);
        } else if float {
            x64::load_fp_disp(code, ty == Ty::F64, reg, RBP, slot);
        } else {
            send_gpr(code, p, reg, slot);
        }
    }
}

/// Reuse the outgoing area for phi copies. All reads precede every write,
/// including on self edges that permute their own block parameters.
fn edge(
    code: &mut cap::Vec<u8>, view: View<'_>, at: usize, patches: &mut cap::Vec<(usize, u32)>,
    outgoing: &mut u32, next_block: Option<u32>,
) -> Result<(), Bail> using alloc: Alloc<'_> {
    let target = *view.extra.get(at).ok_or(Bail::Abi)?;
    let n = *view.extra.get(at + 1).ok_or(Bail::Abi)?;
    if n > 64 {
        return Err(Bail::Limit);
    }
    let first = *view.block_starts.get(to_idx(target)).ok_or(Bail::Abi)?;
    let mut words = 0u32;
    for k in 0..n {
        let src = *view.extra.get(at + 2 + to_idx(k)).ok_or(Bail::Abi)?;
        let pair = Ty(*view.tys.get(to_idx(src)).ok_or(Bail::Abi)?) == Ty::I128;
        for high in 0..=u32::from(pair) {
            let disp = |v| if high == 0 { home(v) } else { high_home(&view, home(v)) };
            x64::load_disp(&mut (&mut *code, alloc), 8, R10, RBP, disp(src));
            if n == 1 {
                x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, disp(first));
            } else {
                x64::store_disp(&mut (&mut *code, alloc), 8, R10, RSP, words.cast_signed() * 8);
                words += 1;
            }
        }
    }
    if n > 1 {
        *outgoing = (*outgoing).max(words * 8);
        let mut off = 0;
        for k in 0..n {
            let dst = first + k;
            let pair = Ty(*view.tys.get(to_idx(dst)).ok_or(Bail::Abi)?) == Ty::I128;
            for high in 0..=u32::from(pair) {
                let disp = if high == 0 { home(dst) } else { high_home(&view, home(dst)) };
                x64::load_disp(&mut (&mut *code, alloc), 8, R10, RSP, off);
                x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, disp);
                off += 8;
            }
        }
    }
    if Some(target) != next_block {
        let disp = x64::jmp_rel32(&mut (&mut *code, alloc));
        patches.push((disp, target));
    }
    Ok(())
}

/// Only visit terminators to schedule blocks. Mark on entry (not enqueue)
/// so sibling cross-edges participate in the DFS finish order.
fn postorder<'a>(view: View<'_>, alloc: Alloc<'a>) -> Result<ScratchVecGuard<'a, u32>, Bail> {
    let mut seen = [false; MAX_BLOCKS];
    let seen = seen.get_mut(..view.blocks()).ok_or(Bail::Limit)?;
    let mut order = with alloc = alloc { guard_scratch(cap::Vec::with_capacity(view.blocks()), alloc) };
    let mut work = with alloc = alloc { guard_scratch(cap::Vec::with_capacity(view.blocks()), alloc) };
    with alloc = alloc { work.0.push((0u32, false)); }
    while let Some((b, exit)) = work.0.pop() {
        if exit {
            with alloc = alloc { order.0.push(b); }
        } else if !core::mem::replace(seen.get_mut(to_idx(b)).ok_or(Bail::Abi)?, true) {
            with alloc = alloc { work.0.push((b, true)); }
            blaze_lir::cfg::for_each_succ(&view, b, |succ| {
                with alloc = alloc { work.0.push((succ, false)); }
            });
        }
    }
    Ok(order)
}

pub(crate) fn emit<'a>(
    func: Verified<'_>, names: &dyn Names, machine: Machine, call_mode: CallMode, alloc: Alloc<'a>,
) -> Result<Emitted<'a>, Bail> {
    let view = func.view();
    if view.head.ptr_bits != 64 || view.head.attrs & FnAttrs::NAKED != 0 || view.blocks() == 0 {
        return Err(Bail::Abi);
    }
    if view.len() > to_idx(MAX_FRAME / 8) || view.slots.len() > 128
        || view.blocks() > MAX_BLOCKS || view.extra.len() > 16_384
    {
        return Err(Bail::Limit);
    }
    with alloc = alloc { emit_body(view, names, machine, call_mode) }
}

fn emit_body<'a>(
    view: View<'_>, names: &dyn Names, machine: Machine, call_mode: CallMode,
) -> Result<Emitted<'a>, Bail> using alloc: Alloc<'a> {
    let sig = view.sig(SigId(view.head.sig));
    let (abi, entry_carry) = signature(sig)?;
    let high_words = view.tys.iter().rposition(|&t| Ty(t) == Ty::I128).map_or(0, |i| i + 1);
    let mut locals = u32_of(view.len() + high_words) * 8;
    let mut slots = guard_scratch(cap::Vec::<i32>::with_capacity(view.slots.len()), alloc);
    for slot in view.slots {
        if slot.align > 4 || slot.size > MAX_FRAME {
            return Err(Bail::Limit);
        }
        // The low address of a downward-growing allocation must be aligned.
        locals = align_u32(locals + slot.size, 1 << slot.align).ok_or(Bail::Limit)?;
        slots.0.push(-locals.cast_signed());
    }
    if locals > MAX_FRAME {
        return Err(Bail::Limit);
    }
    let mut code = guard_scratch(cap::Vec::<u8>::with_capacity(32 + view.len() * 16), alloc);
    let mut out = Emitted::new_in(alloc);
    out.is_x86_64 = true;
    x64::push_r64(&mut (&mut code.0, alloc), RBP);
    x64::mov_rr(&mut (&mut code.0, alloc), true, RBP, RSP);
    // Force imm32. The largest outgoing area becomes known as calls and
    // edges stream past, so there is no call-site discovery pass.
    x64::alu_ri(&mut (&mut code.0, alloc), true, 5, RSP, i32::MAX);
    let frame_at = code.len().checked_sub(4).ok_or(Bail::Limit)?;
    arguments(&mut code.0, &view, sig, abi, None)?;
    let mut outgoing = 0;
    let mut second = guard_scratch(cap::Vec::<i32>::new(), alloc);
    let mut patches = guard_scratch(cap::Vec::<(usize, u32)>::new(), alloc);
    let mut rows = guard_scratch(cap::Vec::new(), alloc);
    let mut entry = [(0usize, 0u32)];
    let mut table = guard_scratch(cap::Vec::<(usize, u32)>::new(), alloc);
    let offsets: &mut [(usize, u32)] = if view.blocks() == 1 {
        &mut entry
    } else {
        table.0.reserve_exact(view.blocks());
        // #3710: source ordinals count original Unreachable terminators, including
        // dead blocks. The DFS and the machine layout can both differ from this order.
        let mut ordinal = 0u32;
        for b in 0..view.blocks() {
            table.0.push((0usize, ordinal));
            ordinal += u32::from(view.op(view.terminator(Block(u32_of(b)))) == Op::Unreachable);
        }
        table.as_mut_slice()
    };
    let order = if view.blocks() == 1 { guard_scratch(cap::Vec::new(), alloc) } else { postorder(view, alloc)? };
    let blocks: &[u32] = if order.is_empty() { &[0u32] } else { order.as_slice() };
    for (index, &b) in blocks.iter().enumerate().rev() {
        let next_block = index.checked_sub(1).and_then(|k| blocks.get(k)).copied();
        if view.block_kind(Block(b)).is_landing() {
            return Err(Bail::Abi);
        }
        offsets.get_mut(to_idx(b)).ok_or(Bail::Abi)?.0 = code.len();
        for i in view.block(Block(b)) {
            let op = view.op(i);
            let ty = Ty(*view.tys.get(i).ok_or(Bail::Abi)?);
            let data = *view.data.get(i).ok_or(Bail::Abi)?;
            let at = to_idx(data);
            let dst = home(u32_of(i));
            if matches!(op, Op::Call | Op::CallIndirect) {
                let callee = view.sig(SigId(*view.extra.get(at + 1).ok_or(Bail::Abi)?));
                let (callee_abi, callee_carry) = signature(callee)?;
                // A SysV callee may clobber Win64 nonvolatile GPRs and XMMs.
                if abi == X64Abi::Win64 && callee_abi == X64Abi::SysV64 {
                    return Err(Bail::Abi);
                }
                let args = view.extra.get(at + 3..at + 3 + callee.params.len()).ok_or(Bail::Abi)?;
                outgoing = outgoing.max(arguments(&mut code.0, &view, callee, callee_abi, Some(args))?);
                if op == Op::Call {
                    let rec = view.reference(RefId(*view.extra.get(at).ok_or(Bail::Abi)?));
                    let target = resolve_x64_func(names, rec.place, &mut out, i).map_err(Bail::Error)?;
                    relocated_call(&mut code.0, &mut out, call_mode, target);
                } else {
                    x64::load_disp(&mut (&mut code.0, alloc), 8, R11, RBP, home(*view.extra.get(at).ok_or(Bail::Abi)?));
                    x64::call_r64(&mut (&mut code.0, alloc), R11);
                }
                if callee.rets.len() == 2 {
                    if second.is_empty() {
                        second.0.resize(view.len(), 0);
                    }
                    locals = align_u32(locals, 8).ok_or(Bail::Limit)? + 8;
                    *second.as_mut_slice().get_mut(i).ok_or(Bail::Abi)? = -locals.cast_signed();
                }
                results(&mut code.0, &view, callee, callee_carry, &[dst, -locals.cast_signed()], false);
                continue;
            }
            if ty == Ty::I128 {
                if matches!(op, Op::Iconst | Op::IconstWide) {
                    let (lo, hi) = crate::opt::misel::extract_const_i128(&view, i).ok_or(Bail::Unsupported(op))?;
                    for (word, disp) in [(lo, dst), (hi, high_home(&view, dst))] {
                        x64::mov_imm64(&mut code.0, R10, word);
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R10, RBP, disp);
                    }
                    continue;
                }
                if op != Op::Param && !matches!(op.legal_op(), LegalOp::Conversion(_)) {
                    return Err(Bail::Unsupported(op));
                }
            } else if ty != Ty::NONE && !scalar_ty(ty) {
                return Err(Bail::Unsupported(op));
            }
            if matches!(op, Op::Param | Op::SlotLive | Op::SlotDead | Op::Assume) {
                continue;
            }
            if op == Op::SlotAddr {
                x64::lea_base_disp(&mut (&mut code.0, alloc), true, R10, RBP, *slots.as_slice().get(at).ok_or(Bail::Abi)?);
                x64::store_disp(&mut (&mut code.0, alloc), 8, R10, RBP, dst);
            } else if matches!(op, Op::DataAddr | Op::FuncAddr) {
                crate::opt::x86_64::emit_symbol_addr(&mut code.0, &mut out, &view, names, i, R10, &mut rows.0)
                    .map_err(Bail::Error)?;
                x64::store_disp(&mut (&mut code.0, alloc), 8, R10, RBP, dst);
            } else if op == Op::Project {
                let src = *view.extra.get(at).ok_or(Bail::Abi)?;
                if !matches!(view.op(to_idx(src)), Op::Call | Op::CallIndirect) {
                    return Err(Bail::Unsupported(op));
                }
                let from = if *view.extra.get(at + 1).ok_or(Bail::Abi)? == 0 {
                    home(src)
                } else {
                    *second.as_slice().get(to_idx(src)).ok_or(Bail::Abi)?
                };
                x64::load_disp(&mut (&mut code.0, alloc), 8, R10, RBP, from);
                x64::store_disp(&mut (&mut code.0, alloc), 8, R10, RBP, dst);
            } else if op == Op::Jump {
                edge(&mut code.0, view, at, &mut patches.0, &mut outgoing, next_block)?;
            } else if op == Op::Br {
                x64::load_disp(&mut (&mut code.0, alloc), 8, R10, RBP, home(*view.extra.get(at).ok_or(Bail::Abi)?));
                x64::test_rr(&mut (&mut code.0, alloc), false, R10, R10);
                let otherwise = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                edge(&mut code.0, view, at + 1, &mut patches.0, &mut outgoing, None)?;
                let here = code.len();
                patch_rel32(code.as_mut_slice(), otherwise, here).map_err(Bail::Error)?;
                let else_at = at + 3 + to_idx(*view.extra.get(at + 2).ok_or(Bail::Abi)?);
                edge(&mut code.0, view, else_at, &mut patches.0, &mut outgoing, next_block)?;
            } else if op == Op::Switch {
                let v = *view.extra.get(at).ok_or(Bail::Abi)?;
                let words = to_idx(Ty(*view.tys.get(to_idx(v)).ok_or(Bail::Abi)?).const_words());
                let cases = at + 3 + to_idx(*view.extra.get(at + 2).ok_or(Bail::Abi)?);
                let count = *view.extra.get(cases).ok_or(Bail::Abi)?;
                if count > 8 || !(1..=2).contains(&words) {
                    return Err(Bail::Unsupported(op));
                }
                x64::load_disp(&mut (&mut code.0, alloc), 8, RAX, RBP, home(v));
                let mut pos = cases + 1;
                for _ in 0..count {
                    let mut key = u64::from(*view.extra.get(pos).ok_or(Bail::Abi)?);
                    if words == 2 {
                        key |= u64::from(*view.extra.get(pos + 1).ok_or(Bail::Abi)?) << 32;
                    }
                    pos += words;
                    x64::mov_imm64(&mut code.0, R11, key);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x39, RAX, R11);
                    let miss = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                    edge(&mut code.0, view, pos, &mut patches.0, &mut outgoing, None)?;
                    let next = code.len();
                    patch_rel32(code.as_mut_slice(), miss, next).map_err(Bail::Error)?;
                    pos += 2 + to_idx(*view.extra.get(pos + 1).ok_or(Bail::Abi)?);
                }
                edge(&mut code.0, view, at + 1, &mut patches.0, &mut outgoing, next_block)?;
            } else if op == Op::Return {
                let mut homes = [0; 2];
                for (k, slot) in homes.iter_mut().take(sig.rets.len()).enumerate() {
                    *slot = home(*view.extra.get(at + 1 + k).ok_or(Bail::Abi)?);
                }
                results(&mut code.0, &view, sig, entry_carry, &homes, true);
                if sig.params.first().is_some_and(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret)) {
                    x64::load_disp(&mut (&mut code.0, alloc), 8, RAX, RBP, home(0));
                }
                if abi == X64Abi::Win64 {
                    // Win64 epilogue scanning recognizes LEA from the frame register.
                    x64::lea_base_disp(&mut (&mut code.0, alloc), true, RSP, RBP, 0);
                } else {
                    x64::mov_rr(&mut (&mut code.0, alloc), true, RSP, RBP);
                }
                x64::pop_r64(&mut (&mut code.0, alloc), RBP);
                if entry_carry {
                    x64::shift_ri(&mut code.0, false, 5, R10, 1);
                }
                x64::ret(&mut (&mut code.0, alloc));
            } else if op == Op::Unreachable {
                emit_x64_intrinsic_trap(&mut code.0, &mut out, Some(offsets.get(to_idx(b)).ok_or(Bail::Abi)?.1)).map_err(Bail::Error)?;
            } else if op == Op::Trap {
                x64::ud2(&mut (&mut code.0, alloc));
            } else {
                scalar(&mut code.0, view, i, machine.features, abi, call_mode, &mut out)?;
            }
        }
    }
    let frame = align_u32(locals + outgoing, 16).ok_or(Bail::Limit)?;
    if frame > MAX_FRAME {
        return Err(Bail::Limit);
    }
    code.as_mut_slice().get_mut(frame_at..frame_at + 4).ok_or(Bail::Limit)?.copy_from_slice(&frame.to_le_bytes());
    for &(at, target) in patches.as_slice() {
        patch_rel32(code.as_mut_slice(), at, offsets.get(to_idx(target)).ok_or(Bail::Abi)?.0).map_err(Bail::Error)?;
    }
    out.frame = frame;
    out.unwind_frame = Some(Frame::PLAIN);
    blaze_own::swap_linear(&mut out.code, &mut code.0);
    Ok(out)
}

fn relocated_call<'a>(
    code: &mut cap::Vec<u8>, out: &mut Emitted<'a>, call_mode: CallMode, target: u32,
) using alloc: Alloc<'a> {
    let (disp, kind) = match call_mode {
        CallMode::GotSlot => (x64::call_rip_got(&mut (&mut *code, alloc)), RelocKind::GotPc32),
        CallMode::DirectBl => (x64::call_rel32(&mut (&mut *code, alloc)), RelocKind::Pc32),
    };
    out.relocs.push(Reloc { at: u32_of(disp), in_relro: false, kind, target, addend: -4 });
}

/// Inputs are zero-extended bit patterns, including sub-word ints and f32.
/// The result is always deposited from R10, so bitcasts and selects do not
/// cross register classes. Win64 uses volatile xmm0..2. Only SysV may
/// call the compiler-rt i128 helpers and use their extra scratch registers.
fn scalar<'a>(
    code: &mut cap::Vec<u8>, view: View<'_>, i: usize, features: u64, abi: X64Abi,
    call_mode: CallMode, out: &mut Emitted<'a>,
) -> Result<(), Bail> using alloc: Alloc<'a> {
    let op = view.op(i);
    let ty = Ty(*view.tys.get(i).ok_or(Bail::Abi)?);
    let bits = ty.bits(64);
    let Some(width @ 0..=64) = crate::scalar::u8_of(if ty == Ty::I128 { 64 } else { bits }) else {
        return Err(Bail::Unsupported(op));
    };
    let wide = width == 64;
    let data = *view.data.get(i).ok_or(Bail::Abi)?;
    let arg = |k: usize| view.extra.get(to_idx(data) + k).copied().ok_or(Bail::Unsupported(op));
    let ty_of = |v: u32| view.tys.get(to_idx(v)).copied().map(Ty).ok_or(Bail::Unsupported(op));
    let memory_width = |ty: Ty| mem_bytes_of(ty).map(|(bytes, _)| bytes).ok_or(Bail::Unsupported(op));
    let get = |code: &mut cap::Vec<u8>, reg: XReg, v: u32| x64::load_disp(&mut (&mut *code, alloc), 8, reg, RBP, home(v));
    let binary = |code: &mut cap::Vec<u8>| -> Result<(), Bail> {
        get(code, R10, arg(0)?);
        get(code, R11, arg(1)?);
        Ok(())
    };
    let sign_extend = |code: &mut cap::Vec<u8>, reg: XReg, n: u32| {
        if n < 64 {
            X64EmitCtx::extend_x64(code, reg, reg, n, true);
        }
    };
    let alu = |code: &mut cap::Vec<u8>, opcode: u8| -> Result<(), Bail> {
        binary(code)?;
        x64::alu_rr(&mut (&mut *code, alloc), wide, opcode, R10, R11);
        Ok(())
    };
    let shift = |code: &mut cap::Vec<u8>, ext: u8| -> Result<(), Bail> {
        get(code, R10, arg(0)?);
        get(code, RCX, arg(1)?);
        if bits < 32 {
            // x86 masks CL modulo 32 or 64. Replicate a narrow rotate
            // operand across the word before applying the register shift.
            x64::alu_ri(&mut (&mut *code, alloc), false, 4, RCX, i32::from(width) - 1);
            if matches!(op, Op::Rotl | Op::Rotr) {
                x64::mov_imm64(code, R11, u64::MAX / ((1u64 << bits) - 1));
                x64::imul_rr(code, false, R10, R11);
            } else if op == Op::Ashr {
                sign_extend(code, R10, bits);
            }
        }
        x64::shift_cl(code, wide, ext, R10);
        Ok(())
    };
    let fp_binary = |code: &mut cap::Vec<u8>, opcode: u8| -> Result<(), Bail> {
        x64::load_fp_disp(code, wide, 0, RBP, home(arg(0)?));
        x64::load_fp_disp(code, wide, 1, RBP, home(arg(1)?));
        x64::fp_bin(code, wide, opcode, 0, 1);
        x64::mov_xmm_to_gpr(code, wide, R10, 0);
        Ok(())
    };
    match op.legal_op() {
        LegalOp::Null | LegalOp::Uninit => x64::mov_imm64(code, R10, 0),
        LegalOp::Iconst | LegalOp::IconstWide => {
            x64::mov_imm64(code, R10, extract_const_u64(&view, i).ok_or(Bail::Unsupported(op))?);
        }
        LegalOp::Fconst => x64::mov_imm64(code, R10, u64::from(data)),
        LegalOp::FconstWide => x64::mov_imm64(code, R10, u64::from(arg(0)?) | (u64::from(arg(1)?) << 32)),
        LegalOp::Freeze | LegalOp::PtrAddr | LegalOp::Expose | LegalOp::FromExposed => get(code, R10, data),
        LegalOp::PtrWithAddr => get(code, R10, arg(1)?),
        LegalOp::Load => {
            let bytes = memory_width(ty)?;
            get(code, R11, arg(0)?);
            x64::load_disp(&mut (&mut *code, alloc), bytes, R10, R11, arg(1)?.cast_signed());
            if ty == Ty::I1 {
                X64EmitCtx::narrow_x64(code, R10, 1);
            }
        }
        LegalOp::Store => {
            let bytes = memory_width(ty_of(arg(0)?)?)?;
            binary(code)?;
            x64::store_disp(&mut (&mut *code, alloc), bytes, R10, R11, arg(2)?.cast_signed());
            return Ok(());
        }
        LegalOp::Memcpy | LegalOp::Memset => {
            let Some(len @ 0..=32) = extract_const_u64(&view, to_idx(arg(2)?)) else {
                return Err(Bail::Unsupported(op));
            };
            if view.flags(i).contains(blaze_lir::Flags::VOLATILE) {
                return Err(Bail::Unsupported(op));
            }
            binary(code)?;
            if op == Op::Memset {
                x64::movzx_b(code, RAX, R11);
                x64::mov_imm64(code, R11, 0x0101_0101_0101_0101);
                x64::imul_rr(code, true, RAX, R11);
            }
            let len = len.truncate_to::<i32>();
            let mut off = 0i32;
            for width in [8u8, 4, 2, 1] {
                while off + i32::from(width) <= len {
                    if op == Op::Memcpy {
                        x64::load_disp(&mut (&mut *code, alloc), width, RAX, R11, off);
                    }
                    x64::store_disp(&mut (&mut *code, alloc), width, RAX, R10, off);
                    off += i32::from(width);
                }
            }
            return Ok(());
        }
        LegalOp::Add => alu(code, 0x01)?,
        LegalOp::PtrAdd => {
            // LIR byte offsets are signed even when narrower than a pointer.
            binary(code)?;
            sign_extend(code, R11, ty_of(arg(1)?)?.bits(64));
            x64::alu_rr(&mut (&mut *code, alloc), true, 0x01, R10, R11);
        }
        LegalOp::Sub => alu(code, 0x29)?,
        LegalOp::And => alu(code, 0x21)?,
        LegalOp::Or => alu(code, 0x09)?,
        LegalOp::Xor => alu(code, 0x31)?,
        LegalOp::Neg => {
            get(code, R10, data);
            x64::neg_r(code, wide, R10);
        }
        LegalOp::Not => {
            get(code, R10, data);
            x64::not_r(code, wide, R10);
        }
        LegalOp::Mul => {
            binary(code)?;
            x64::imul_rr(code, wide, R10, R11);
        }
        LegalOp::Umulhi | LegalOp::Smulhi => {
            let signed = op == Op::Smulhi;
            get(code, RAX, arg(0)?);
            get(code, R11, arg(1)?);
            if wide {
                if signed {
                    x64::imul_1op_r64(code, R11);
                } else {
                    x64::mul_r64(code, R11);
                }
                x64::mov_rr(&mut (&mut *code, alloc), true, R10, RDX);
            } else {
                if signed {
                    sign_extend(code, RAX, bits);
                    sign_extend(code, R11, bits);
                }
                x64::imul_rr(code, true, RAX, R11);
                x64::shift_ri(code, true, 5, RAX, width);
                x64::mov_rr(&mut (&mut *code, alloc), false, R10, RAX);
            }
        }
        LegalOp::Umin | LegalOp::Umax | LegalOp::Smin | LegalOp::Smax => {
            binary(code)?;
            let signed = matches!(op, Op::Smin | Op::Smax);
            if signed && bits < 32 {
                sign_extend(code, R10, bits);
                sign_extend(code, R11, bits);
            }
            let replace = match (signed, matches!(op, Op::Umin | Op::Smin)) {
                (true, true) => Cc::G,
                (true, false) => Cc::L,
                (false, true) => Cc::A,
                (false, false) => Cc::B,
            };
            x64::alu_rr(&mut (&mut *code, alloc), wide, 0x39, R10, R11);
            x64::cmovcc(code, wide, replace, R10, R11);
        }
        LegalOp::UaddSat | LegalOp::UsubSat | LegalOp::SaddSat | LegalOp::SsubSat => {
            binary(code)?;
            let signed = matches!(op, Op::SaddSat | Op::SsubSat);
            let add = matches!(op, Op::UaddSat | Op::SaddSat);
            // Align the high bit so OF/CF describe overflow at the LIR width.
            let shift = 64 - width;
            if !wide {
                x64::shift_ri(code, true, 4, R10, shift);
                x64::shift_ri(code, true, 4, R11, shift);
            }
            if signed {
                // Overflow saturates toward the sign of the first operand.
                x64::mov_rr(&mut (&mut *code, alloc), true, RAX, R10);
                x64::shift_ri(code, true, 7, RAX, 63);
                x64::mov_imm64(code, RDX, i64::MAX.cast_unsigned());
                x64::alu_rr(&mut (&mut *code, alloc), true, 0x31, RAX, RDX);
            } else {
                x64::mov_imm64(code, RAX, if add { u64::MAX } else { 0 });
            }
            x64::alu_rr(&mut (&mut *code, alloc), true, if add { 0x01 } else { 0x29 }, R10, R11);
            x64::cmovcc(code, true, if signed { Cc::O } else { Cc::B }, R10, RAX);
            if !wide {
                x64::shift_ri(code, true, 5, R10, shift);
            }
        }
        LegalOp::Udiv | LegalOp::Sdiv | LegalOp::Urem | LegalOp::Srem => {
            get(code, RAX, arg(0)?);
            get(code, R11, arg(1)?);
            emit_scalar_div(code, out, op, bits).map_err(Bail::Error)?;
        }
        LegalOp::Shl => shift(code, 4)?,
        LegalOp::Lshr => shift(code, 5)?,
        LegalOp::Ashr => shift(code, 7)?,
        LegalOp::Rotl => shift(code, 0)?,
        LegalOp::Rotr => shift(code, 1)?,
        LegalOp::Icmp => {
            let cond = IntCond::from_word(arg(0)?).ok_or(Bail::Unsupported(op))?;
            let n = ty_of(arg(1)?)?.bits(64);
            if n > 64 {
                return Err(Bail::Unsupported(op));
            }
            get(code, R10, arg(1)?);
            get(code, R11, arg(2)?);
            if crate::pass::is_signed(cond) {
                sign_extend(code, R10, n);
                sign_extend(code, R11, n);
            }
            x64::alu_rr(&mut (&mut *code, alloc), true, 0x39, R10, R11);
            x64::setcc_zext(code, cc_of(cond), R10);
        }
        LegalOp::Fcmp => {
            let cond = FloatCond::from_word(arg(0)?).ok_or(Bail::Unsupported(op))?;
            let double = ty_of(arg(1)?)? == Ty::F64;
            x64::load_fp_disp(code, double, 0, RBP, home(arg(1)?));
            x64::load_fp_disp(code, double, 1, RBP, home(arg(2)?));
            emit_scalar_fcmp(code, double, cond, R10, 0, 1);
        }
        LegalOp::Select => {
            get(code, RAX, arg(0)?);
            get(code, R11, arg(1)?);
            get(code, R10, arg(2)?);
            x64::test_rr(&mut (&mut *code, alloc), false, RAX, RAX);
            x64::cmovcc(code, wide, Cc::Ne, R10, R11);
        }
        LegalOp::Clz | LegalOp::Ctz | LegalOp::Popcnt => {
            let v3 = features & Machine::X64_LEVEL == Machine::X64_LEVEL;
            // Baseline 64-bit POPCNT needs both scratch registers for masks
            // and partial counts. Keep RSP fixed by placing its result in RAX.
            let reg = if op == Op::Popcnt && wide && !v3 { RAX } else { R10 };
            get(code, reg, data);
            emit_scalar_count(code, op, bits, reg, reg, v3);
            if reg != R10 {
                x64::mov_rr(&mut (&mut *code, alloc), false, R10, reg);
            }
        }
        LegalOp::Bswap | LegalOp::Bitrev => {
            get(code, R10, data);
            if op == Op::Bitrev {
                // Swap adjacent bits, pairs, then nibbles within each byte.
                for (mask, n) in [
                    (0x5555_5555_5555_5555u64, 1u8),
                    (0x3333_3333_3333_3333, 2),
                    (0x0f0f_0f0f_0f0f_0f0f, 4),
                ] {
                    x64::mov_imm64(code, RAX, mask);
                    x64::mov_rr(&mut (&mut *code, alloc), true, R11, R10);
                    x64::shift_ri(code, true, 5, R11, n);
                    x64::alu_rr(&mut (&mut *code, alloc), true, 0x21, R11, RAX);
                    x64::alu_rr(&mut (&mut *code, alloc), true, 0x21, R10, RAX);
                    x64::shift_ri(code, true, 4, R10, n);
                    x64::alu_rr(&mut (&mut *code, alloc), true, 0x09, R10, R11);
                }
            }
            if bits > 8 || op == Op::Bitrev {
                x64::bswap(code, true, R10);
                if bits < 64 {
                    x64::shift_ri(code, true, 5, R10, 64 - width);
                }
            }
        }
        LegalOp::Fadd => fp_binary(code, 0x58)?,
        LegalOp::Fsub => fp_binary(code, 0x5c)?,
        LegalOp::Fmul => fp_binary(code, 0x59)?,
        LegalOp::Fdiv => fp_binary(code, 0x5e)?,
        LegalOp::FminNum | LegalOp::FmaxNum | LegalOp::Fminimum | LegalOp::Fmaximum => {
            x64::load_fp_disp(code, wide, 0, RBP, home(arg(0)?));
            x64::load_fp_disp(code, wide, 1, RBP, home(arg(1)?));
            emit_scalar_minmax(code, op, wide, 0, 0, 1).map_err(Bail::Error)?;
            x64::mov_xmm_to_gpr(code, wide, R10, 0);
        }
        LegalOp::Fma | LegalOp::Fmuladd => {
            x64::load_fp_disp(code, wide, 0, RBP, home(arg(0)?));
            x64::load_fp_disp(code, wide, 1, RBP, home(arg(1)?));
            x64::load_fp_disp(code, wide, 2, RBP, home(arg(2)?));
            if features & Machine::FMA != 0 {
                x64::fma3_vfmadd213(code, wide, false, 0, 1, 2);
            } else if op == Op::Fmuladd {
                x64::fp_bin(code, wide, 0x59, 0, 1);
                x64::fp_bin(code, wide, 0x58, 0, 2);
            } else {
                return Err(Bail::Unsupported(op));
            }
            x64::mov_xmm_to_gpr(code, wide, R10, 0);
        }
        LegalOp::Fneg | LegalOp::Fabs => {
            get(code, R10, data);
            let sign = 1u64 << (bits - 1);
            if op == Op::Fneg {
                x64::mov_imm64(code, R11, sign);
                x64::alu_rr(&mut (&mut *code, alloc), wide, 0x31, R10, R11);
            } else {
                x64::mov_imm64(code, R11, sign - 1);
                x64::alu_rr(&mut (&mut *code, alloc), wide, 0x21, R10, R11);
            }
        }
        LegalOp::Fcopysign => {
            binary(code)?;
            x64::alu_rr(&mut (&mut *code, alloc), wide, 0x31, R11, R10);
            x64::mov_imm64(code, RAX, 1u64 << (bits - 1));
            x64::alu_rr(&mut (&mut *code, alloc), wide, 0x21, R11, RAX);
            x64::alu_rr(&mut (&mut *code, alloc), wide, 0x31, R10, R11);
        }
        LegalOp::Sqrt | LegalOp::Floor | LegalOp::Ceil | LegalOp::Ftrunc | LegalOp::Nearest | LegalOp::Fround => {
            x64::load_fp_disp(code, wide, 0, RBP, home(data));
            if op == Op::Sqrt {
                x64::sqrts(code, wide, 0, 0);
            } else {
                let has_sse41 = features & (Machine::AVX2 | Machine::AVX512) != 0;
                emit_scalar_round(code, op, wide, has_sse41, 0, 0, [1, 2]).map_err(Bail::Error)?;
            }
            x64::mov_xmm_to_gpr(code, wide, R10, 0);
        }
        LegalOp::Conversion(conversion) => {
            let src = ty_of(data)?;
            let plan = ConversionPlan::plan(conversion, src, ty)
                .map_err(|reason| Bail::Conversion { op, reason })?;
            if plan.shape != ConversionShape::Scalar {
                return Err(Bail::Unsupported(op));
            }
            let hi = high_home(&view, home(u32_of(i)));
            let src_hi = high_home(&view, home(data));
            match conversion {
                ConversionOp::Trunc | ConversionOp::Bitcast => {
                    get(code, R10, data);
                    if ty == Ty::I128 {
                        x64::load_disp(&mut (&mut *code, alloc), 8, R11, RBP, src_hi);
                        x64::store_disp(&mut (&mut *code, alloc), 8, R11, RBP, hi);
                    }
                }
                ConversionOp::Sext | ConversionOp::Zext => {
                    get(code, R10, data);
                    let signed = conversion == ConversionOp::Sext;
                    if signed {
                        sign_extend(code, R10, src.bits(64));
                    } else {
                        X64EmitCtx::narrow_x64(code, R10, src.bits(64));
                    }
                    if ty == Ty::I128 {
                        if signed {
                            x64::mov_rr(&mut (&mut *code, alloc), true, R11, R10);
                            x64::shift_ri(code, true, 7, R11, 63);
                        } else {
                            x64::mov_imm64(code, R11, 0);
                        }
                        x64::store_disp(&mut (&mut *code, alloc), 8, R11, RBP, hi);
                    }
                }
                ConversionOp::Fpext | ConversionOp::Fptrunc => {
                    x64::load_fp_disp(code, !wide, 0, RBP, home(data));
                    if wide {
                        x64::cvtss2sd(code, 0, 0);
                    } else {
                        x64::cvtsd2ss(code, 0, 0);
                    }
                    x64::mov_xmm_to_gpr(code, wide, R10, 0);
                }
                ConversionOp::SitoFp | ConversionOp::UitoFp => {
                    let signed = conversion == ConversionOp::SitoFp;
                    if src == Ty::I128 {
                        if abi != X64Abi::SysV64 {
                            return Err(Bail::Abi);
                        }
                        get(code, RDI, data);
                        x64::load_disp(&mut (&mut *code, alloc), 8, RSI, RBP, src_hi);
                        let target = out.outside(i128_to_fp_name(signed, wide));
                        relocated_call(code, out, call_mode, target);
                    } else {
                        get(code, R10, data);
                        // The shared emitter explicitly clears unsigned high bits
                        // after loading the home, including MOV r10d,r10d for u32.
                        emit_int_to_fp(code, wide, signed, src.bits(64), 0, R10).map_err(Bail::Error)?;
                    }
                    x64::mov_xmm_to_gpr(code, wide, R10, 0);
                }
                ConversionOp::FptoSi | ConversionOp::FptoUi => {
                    let double = src == Ty::F64;
                    let signed = conversion == ConversionOp::FptoSi;
                    x64::load_fp_disp(code, double, 0, RBP, home(data));
                    if ty == Ty::I128 {
                        if abi != X64Abi::SysV64 {
                            return Err(Bail::Abi);
                        }
                        emit_x64_fp_to_i128(code, signed, double, |buf, name| {
                            let target = out.outside(name);
                            relocated_call(buf, out, call_mode, target);
                        }).map_err(Bail::Error)?;
                        x64::store_disp(&mut (&mut *code, alloc), 8, RDX, RBP, hi);
                        x64::mov_rr(&mut (&mut *code, alloc), true, R10, RAX);
                    } else {
                        let in_range = view.flags(i).contains(blaze_lir::Flags::IN_RANGE);
                        emit_fp_to_integer(code, double, signed, bits, R10, 0, in_range, [0, 1])
                            .map_err(Bail::Error)?;
                    }
                }
            }
        }
        LegalOp::Param | LegalOp::Vconst | LegalOp::UaddOverflow | LegalOp::SaddOverflow
        | LegalOp::UsubOverflow | LegalOp::SsubOverflow | LegalOp::UmulOverflow | LegalOp::SmulOverflow | LegalOp::Frem
        | LegalOp::Assume | LegalOp::FuncAddr
        | LegalOp::DataAddr | LegalOp::TlsAddr | LegalOp::SlotAddr | LegalOp::SlotLive | LegalOp::SlotDead
        | LegalOp::Memmove | LegalOp::Memcmp | LegalOp::AtomicLoad | LegalOp::AtomicStore | LegalOp::AtomicRmw
        | LegalOp::Cmpxchg | LegalOp::Fence | LegalOp::Splat | LegalOp::Extract | LegalOp::Insert | LegalOp::Shuffle | LegalOp::Swizzle
        | LegalOp::ReduceAdd | LegalOp::ReduceMul | LegalOp::ReduceAnd | LegalOp::ReduceOr | LegalOp::ReduceXor | LegalOp::ReduceUmin
        | LegalOp::ReduceUmax | LegalOp::ReduceSmin | LegalOp::ReduceSmax | LegalOp::ReduceFadd | LegalOp::ReduceFmul
        | LegalOp::ReduceFmin | LegalOp::ReduceFmax | LegalOp::Bitmask | LegalOp::Call | LegalOp::CallIndirect | LegalOp::TargetIntrinsic | LegalOp::Asm | LegalOp::Project
        | LegalOp::FrameAddress | LegalOp::ReturnAddress | LegalOp::StackPointer | LegalOp::Jump | LegalOp::Br | LegalOp::Switch
        | LegalOp::Return | LegalOp::Unreachable | LegalOp::Trap | LegalOp::Resume | LegalOp::Invoke | LegalOp::InvokeIndirect
        | LegalOp::TailCall | LegalOp::TailCallIndirect | LegalOp::AsmBr | LegalOp::NonCpu(_) | LegalOp::DynAlloca | LegalOp::StackSave | LegalOp::StackRestore => return Err(Bail::Unsupported(op)),
    }
    if ty.is_int() && bits < 64 && !matches!(op, Op::Icmp | Op::Fcmp | Op::Load | Op::Select | Op::FptoUi | Op::FptoSi) {
        X64EmitCtx::narrow_x64(code, R10, bits);
    }
    x64::store_disp(&mut (&mut *code, alloc), 8, R10, RBP, home(u32_of(i)));
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok, must_some};
    use blaze_code::record::{Symbol, TrapKind, TrapSource};
    use blaze_lir::{
        Flags, Op, Ty,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, ParamKind, RefKind, SlotKind},
    };
    use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RelocKind, RoutinePlaces};

    use super::{CallMode, TpdeX64Bail, emit};
    use crate::opt::{EmitProfile, OptTier, emit_opt_record_with_profile, emit_with_opt_tier};

    const BASELINE: Machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: 0 };

    struct Callee;

    impl Names for Callee {
        fn name(&self, of: Outside) -> Option<Named<'_>> {
            (of == Outside::Func(0)).then_some(Named::C("callee"))
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    #[test]
    fn scalar_numeric_conversions_emit_on_both_abis() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut emitted = [false; Op::COUNT];
        let mut check = |op: Op, from: Ty, to: Ty, flags: Flags| {
            let pair = from == Ty::I128 || to == Ty::I128;
            let abis: &[Conv] = if pair { &[Conv::SysV64] } else { &[Conv::SysV64, Conv::Win64] };
            for &conv in abis {
                let mut b = Builder::<_, Full>::new_in(64, alloc);
                let sig = b.sig(conv, Variadic::No, &[Param::of(from)], &[Param::of(to)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let input = b.param(from);
                let value = b.convert(op, flags, to, input);
                b.ret(&[value]);
                let func = must_ok(b.finish_verified());
                let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::DirectBl, alloc));
                *must_some(emitted.get_mut(usize::from(op.to_byte()))) = true;
                assert!(out.is_x86_64 && out.traps.is_empty());
                // Three low homes, plus a high bank ending at the last i128.
                assert_eq!(out.frame, if to == Ty::I128 { 48 } else { 32 });
                let code = out.code.as_slice();
                assert!(code.starts_with(&[0x55, 0x48, 0x89, 0xe5]));
                assert!(code.ends_with(&[0x5d, 0xc3]));
                if pair && (from.is_float() || to.is_float()) {
                    assert_eq!(out.relocs.len(), 1);
                    assert_eq!(must_some(out.relocs.first()).kind, RelocKind::Pc32);
                    continue;
                }
                assert!(out.relocs.is_empty());
                // Check the SSE precision prefix and register form on non-x86 hosts too.
                let prefix = if from == Ty::F64 || (from.is_int() && to == Ty::F64) { 0xf2 } else { 0xf3 };
                if matches!(op, Op::SitoFp | Op::UitoFp | Op::FptoSi | Op::FptoUi) {
                    let cvt = if from.is_int() {
                        let rex = if op == Op::SitoFp && from.bits(64) < 64 { 0x41 } else { 0x49 };
                        [prefix, rex, 0x0f, 0x2a, 0xc2]
                    } else {
                        [prefix, 0x4c, 0x0f, 0x2c, 0xd0]
                    };
                    assert!(code.windows(5).any(|w| w == cvt), "{op:?} {from:?} -> {to:?} {flags:?}");
                    if op == Op::UitoFp && from.bits(64) < 64 {
                        let sequences: &[(Ty, &[u8])] = &[
                            (Ty::I1, &[0x41, 0x83, 0xe2, 1]),
                            (Ty::I8, &[0x45, 0x0f, 0xb6, 0xd2]),
                            (Ty::I16, &[0x45, 0x0f, 0xb7, 0xd2]),
                            (Ty::I32, &[0x45, 0x89, 0xd2]),
                        ];
                        let clean = must_some(sequences.iter().find_map(|&(ty, bytes)| (from == ty).then_some(bytes)));
                        assert!(code.windows(clean.len() + cvt.len()).any(|w| w.starts_with(clean) && w.ends_with(&cvt)));
                    }
                } else if matches!(op, Op::Fpext | Op::Fptrunc) {
                    assert!(code.windows(4).any(|w| w == [prefix, 0x0f, 0x5a, 0xc0]));
                }
                if op == Op::UitoFp && from == Ty::I64 {
                    // The high half needs exact doubling after the signed conversion.
                    assert!(code.windows(4).any(|w| w == [prefix, 0x0f, 0x58, 0xc0]));
                }
                if op == Op::FptoUi && to == Ty::I64 {
                    // IN_RANGE still needs the subtraction of 2^63.
                    assert!(code.windows(4).any(|w| w == [prefix, 0x0f, 0x5c, 0xc1]));
                }
                if matches!(op, Op::FptoSi | Op::FptoUi) && flags == Flags::NONE {
                    // The saturation path must test the original input for NaN and overflow.
                    let lower = if op == Op::FptoSi { 0xc0 } else { 0xc1 };
                    assert!(code.windows(3).any(|w| w == [0x0f, 0x2e, lower]));
                    assert!(code.windows(2).filter(|w| *w == [0x0f, 0x2e]).count() >= 2);
                }
            }
        };
        let ints = [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128];
        for int in ints {
            check(Op::Bitcast, int, int, Flags::NONE);
            for wider in ints {
                if wider.bits(64) > int.bits(64) {
                    check(Op::Sext, int, wider, Flags::NONE);
                    check(Op::Zext, int, wider, Flags::NONE);
                    check(Op::Trunc, wider, int, Flags::NONE);
                }
            }
            for float in [Ty::F32, Ty::F64] {
                check(Op::SitoFp, int, float, Flags::NONE);
                check(Op::UitoFp, int, float, Flags::NONE);
                for flags in [Flags::NONE, Flags::IN_RANGE] {
                    check(Op::FptoSi, float, int, flags);
                    check(Op::FptoUi, float, int, flags);
                }
                if int.bits(64) == float.bits(64) {
                    check(Op::Bitcast, int, float, Flags::NONE);
                    check(Op::Bitcast, float, int, Flags::NONE);
                    check(Op::Bitcast, float, float, Flags::NONE);
                }
            }
        }
        check(Op::Fpext, Ty::F32, Ty::F64, Flags::NONE);
        check(Op::Fptrunc, Ty::F64, Ty::F32, Flags::NONE);
        // LIR requires the dedicated provenance operations for pointers.
        check(Op::PtrAddr, Ty::PTR, Ty::I64, Flags::NONE);
        check(Op::Expose, Ty::PTR, Ty::I64, Flags::NONE);
        check(Op::FromExposed, Ty::I64, Ty::PTR, Flags::NONE);
        for &op in blaze_lir::ALL_OPS {
            let exercised = *must_some(emitted.get(usize::from(op.to_byte())));
            assert_eq!(exercised, matches!(op.legal_op(),
                blaze_lir::LegalOp::Conversion(_) | blaze_lir::LegalOp::PtrAddr
                | blaze_lir::LegalOp::Expose | blaze_lir::LegalOp::FromExposed), "{op:?}");
        }
    }

    fn stack_to_float<'a>(
        op: Op, float: Ty, alloc: blaze_own::Alloc<'a>,
    ) -> blaze_lir::VerifiedFunc<blaze_own::Alloc<'a>> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I128); 4], &[Param::of(float)]);
        b.set_signature(sig);
        let [entry, next] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let [first, _, _, stack] = [(); 4].map(|_| b.param(Ty::I128));
        b.jump((next, &[first, stack]));
        b.begin(next);
        let _first = b.param(Ty::I128);
        let input = b.param(Ty::I128);
        let result = b.convert(op, Flags::NONE, float, input);
        b.ret(&[result]);
        must_ok(b.finish_verified())
    }

    #[test]
    fn sysv_i128_stack_argument_survives_parallel_edge_before_conversion() {
        let alloc = blaze_own::testing::heap().alloc();
        let func = stack_to_float(Op::UitoFp, Ty::F64, alloc);
        let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc));
        // High word from [rbp+24] staged through [rsp+24] before the helper.
        assert!(out.code.windows(4).any(|w| w == [0x4c, 0x8b, 0x55, 24]));
        assert!(out.code.windows(5).any(|w| w == [0x4c, 0x89, 0x54, 0x24, 24]));
        assert!(out.code.windows(5).any(|w| w == [0x4c, 0x8b, 0x54, 0x24, 24]));
        assert_eq!(must_some(out.relocs.first()).kind, RelocKind::GotPc32);
    }

    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    mod sysv_wide {
        use super::{
            BASELINE, BlockKind, Builder, Callee, CallMode, Conv, Flags, Full, Op, Param,
            RelocKind, Symbol, Ty, Variadic, emit, must_ok, must_some, stack_to_float,
        };
        use crate::Routine;
        use crate::tests::{FUEL, addr_u64};
        use blaze_launch_rt::exec::Executable;
        use blaze_lir::{VerifiedFunc, eval::{self, Outcome, Val}};
        use blaze_own::Alloc;

        // SAFETY: compiler runtime signatures for SysV x86-64. Taking the addresses
        // directly also works when the runtime is linked into the test executable.
        unsafe extern "C" {
            fn __floattidf(x: i128) -> f64;
            fn __floatuntidf(x: u128) -> f64;
            fn __floattisf(x: i128) -> f32;
            fn __floatuntisf(x: u128) -> f32;
            fn __fixdfti(x: f64) -> i128;
            fn __fixunsdfti(x: f64) -> u128;
            fn __fixsfti(x: f32) -> i128;
            fn __fixunssfti(x: f32) -> u128;
        }

        fn place(func: &VerifiedFunc<Alloc<'_>>, routine: Routine, entry: *const ()) -> Executable {
            let alloc = blaze_own::testing::heap().alloc();
            let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc));
            assert_eq!(out.relocs.len(), 1);
            let r = must_some(out.relocs.first());
            assert_eq!(r.kind, RelocKind::GotPc32);
            assert!(!r.in_relro);
            assert_eq!(r.addend, -4);
            let target = must_some(out.targets.get(must_ok(usize::try_from(r.target))));
            assert_eq!(target.space, blaze_code::record::Space::Outside);
            assert_eq!(target.symbol, Symbol::of_name(routine.symbol()));
            must_ok(Executable::written(out.code.len(), 8, |code, got| {
                code.copy_from_slice(&out.code);
                got.copy_from_slice(&addr_u64(entry).to_le_bytes());
                let offset = must_some(got.as_ptr().addr().checked_sub(code.as_ptr().addr()));
                must_ok(crate::opt::x86_64::patch_rel32(code, must_ok(usize::try_from(r.at)), offset));
            }))
        }

        #[test]
        fn stack_pair_to_float_matches_eval() {
            let alloc = blaze_own::testing::heap().alloc();
            for (op, float, routine, entry) in [
                (Op::SitoFp, Ty::F32, Routine::Floattisf, __floattisf as *const ()),
                (Op::UitoFp, Ty::F32, Routine::Floatuntisf, __floatuntisf as *const ()),
                (Op::SitoFp, Ty::F64, Routine::Floattidf, __floattidf as *const ()),
                (Op::UitoFp, Ty::F64, Routine::Floatuntidf, __floatuntidf as *const ()),
            ] {
                let func = stack_to_float(op, float, alloc);
                let exec = place(&func, routine, entry);
                // Halfway and one sticky bit beyond it at 2^64 expose a lost low word.
                let half = if float == Ty::F64 { 1u128 << 11 } else { 1u128 << 40 };
                for x in [
                    0, 1, u128::from(u64::MAX), (1 << 64) + half, (1 << 64) + half + 1,
                    0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
                    0xfedc_ba98_7654_3210_0123_4567_89ab_cdef,
                    (1 << 127) - 1, 1 << 127, u128::MAX,
                ] {
                    let args = [0x1111_2222_3333_4444_5555_6666_7777_8888, 2, 3, x];
                    let [a, b, c, d] = args;
                    let Outcome::Returned(vals) = must_ok(eval::run_in(func.view(), &args.map(Val::Int), FUEL, alloc))
                    else { panic!("expected a float result") };
                    let actual = if float == Ty::F64 {
                        // SAFETY: four SysV pairs, last on stack, returning the selected XMM0 width.
                        let run: extern "C" fn(u128, u128, u128, u128) -> f64 = unsafe { exec.as_fn() };
                        u128::from(run(a, b, c, d).to_bits())
                    } else {
                        // SAFETY: same live mapping contract with the f32 result signature.
                        let run: extern "C" fn(u128, u128, u128, u128) -> f32 = unsafe { exec.as_fn() };
                        u128::from(run(a, b, c, d).to_bits())
                    };
                    assert_eq!(vals.as_slice(), &[Val::Int(actual)], "{op:?} {float:?} {x:#x}");
                }
            }
        }

        #[test]
        fn float_to_pair_matches_saturating_eval() {
            let alloc = blaze_own::testing::heap().alloc();
            for (op, float, routine, entry) in [
                (Op::FptoSi, Ty::F32, Routine::Fixsfti, __fixsfti as *const ()),
                (Op::FptoUi, Ty::F32, Routine::Fixunssfti, __fixunssfti as *const ()),
                (Op::FptoSi, Ty::F64, Routine::Fixdfti, __fixdfti as *const ()),
                (Op::FptoUi, Ty::F64, Routine::Fixunsdfti, __fixunsdfti as *const ()),
            ] {
                let mut b = Builder::<_, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(float)], &[Param::of(Ty::I128)]);
                b.set_signature(sig);
                let block = b.create_block(BlockKind::Normal);
                b.begin(block);
                let x = b.param(float);
                let result = b.convert(op, Flags::NONE, Ty::I128, x);
                b.ret(&[result]);
                let func = must_ok(b.finish_verified());
                let exec = place(&func, routine, entry);
                let check = |bits: u64| {
                    let args = [Val::Int(u128::from(bits))];
                    let Outcome::Returned(vals) = must_ok(eval::run_in(func.view(), &args, FUEL, alloc))
                    else { panic!("expected an integer pair") };
                    let actual = if float == Ty::F64 {
                        // SAFETY: the mapping takes f64 in XMM0 and returns the full RDX:RAX pair.
                        let run: extern "C" fn(f64) -> u128 = unsafe { exec.as_fn() };
                        run(f64::from_bits(bits))
                    } else {
                        // SAFETY: the selected input is f32 and the result has the same pair ABI.
                        let run: extern "C" fn(f32) -> u128 = unsafe { exec.as_fn() };
                        run(f32::from_bits(must_ok(u32::try_from(bits))))
                    };
                    assert_eq!(vals.as_slice(), &[Val::Int(actual)], "{op:?} {float:?} {bits:#x}");
                };
                for x in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, -3.75, -1.0, -0.75, -0.0, 0.0, 3.75] {
                    check(if float == Ty::F64 { f64::from(x).to_bits() } else { u64::from(x.to_bits()) });
                }
                // 2^64 + 1 ulp sets both result words. 2^128 encodes +inf for f32.
                for exponent in [64, 127, 128] {
                    let power = if float == Ty::F64 { (1023u64 + exponent) << 52 } else { (127u64 + exponent) << 23 };
                    for bits in [power - 1, power, power + 1] {
                        check(bits);
                        check(bits | (1 << (float.bits(64) - 1)));
                    }
                }
            }
        }
    }

    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    #[test]
    fn scalar_numeric_conversions_match_eval_at_boundaries() {
        use blaze_lir::eval::{self, Outcome, Val};
        let alloc = blaze_own::testing::heap().alloc();
        for int in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            for float in [Ty::F32, Ty::F64] {
                for op in [Op::SitoFp, Op::UitoFp, Op::FptoSi, Op::FptoUi] {
                    let to_float = matches!(op, Op::SitoFp | Op::UitoFp);
                    let (from, to) = if to_float { (int, float) } else { (float, int) };
                    let mut b = Builder::<_, Full>::new_in(64, alloc);
                    let word = [Param::of(Ty::I64)];
                    let sig = b.sig(Conv::SysV64, Variadic::No, &word, &word);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let mut x = b.param(Ty::I64);
                    if from.bits(64) < 64 {
                        x = b.convert(Op::Trunc, Flags::NONE, if to_float { int } else { Ty::I32 }, x);
                    }
                    if !to_float {
                        x = b.convert(Op::Bitcast, Flags::NONE, float, x);
                    }
                    let mut result = b.convert(op, Flags::NONE, to, x);
                    if to_float {
                        let bits = if float == Ty::F64 { Ty::I64 } else { Ty::I32 };
                        result = b.convert(Op::Bitcast, Flags::NONE, bits, result);
                    }
                    if to.bits(64) < 64 {
                        result = b.convert(Op::Zext, Flags::NONE, Ty::I64, result);
                    }
                    b.ret(&[result]);
                    let func = must_ok(b.finish_verified());
                    let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::DirectBl, alloc));
                    assert!(out.relocs.is_empty());
                    let exec = must_ok(blaze_launch_rt::exec::Executable::new(&out.code, 0));
                    // SAFETY: the live mapping holds the complete SysV u64 -> u64 leaf above.
                    let run: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
                    let check = |input: u64| {
                        let args = [Val::Int(u128::from(input))];
                        let Outcome::Returned(vals) = must_ok(
                            eval::run_in(func.view(), &args, crate::tests::FUEL, alloc),
                        )
                        else { panic!("expected a conversion result") };
                        assert_eq!(vals.as_slice(), &[Val::Int(u128::from(run(input)))], "{op:?} {int:?} {float:?} {input:#x}");
                    };
                    if to_float {
                        // Both halfway cases at 2^63, plus one sticky bit.
                        for x in [0, 1, u64::from(u32::MAX), 1 << 63, (1 << 63) + 1025, (1 << 63) + (1 << 39) + 1, u64::MAX] {
                            check(x);
                        }
                    } else {
                        for x in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, -129.5, -1.0, -0.0, 1.0, 127.5, 256.0, 65536.0] {
                            check(if float == Ty::F64 { f64::from(x).to_bits() } else { u64::from(x.to_bits()) });
                        }
                        for exp in [31, 32, 63, 64] {
                            let power = if float == Ty::F64 { (1023u64 + exp) << 52 } else { (127u64 + exp) << 23 };
                            for bits in [power - 1, power, power + 1] {
                                check(bits);
                                check(bits | (1 << (float.bits(64) - 1)));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn scalar_extrema_saturation_and_high_product_use_baseline() {
        let alloc = blaze_own::testing::heap().alloc();
        let check = |ty: Ty, op: Op| {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(ty); 2], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(ty);
            let c = b.param(ty);
            let value = b.binary(op, Flags::NONE, a, c);
            b.ret(&[value]);
            let func = must_ok(b.finish_verified());
            let out = emit(func.verified(), &Callee, BASELINE, CallMode::DirectBl, alloc)
                .unwrap_or_else(|err| panic!("{op:?} {ty:?}: {err:?}"));
            assert!(out.relocs.is_empty() && out.traps.is_empty());
            assert!(out.code.ends_with(&[0x5d, 0xc3]));
        };
        for int in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            for op in [
                Op::Umulhi, Op::Smulhi, Op::UaddSat, Op::SaddSat, Op::UsubSat, Op::SsubSat,
                Op::Umin, Op::Umax, Op::Smin, Op::Smax,
            ] {
                check(int, op);
            }
        }
        for float in [Ty::F32, Ty::F64] {
            for op in [Op::FminNum, Op::FmaxNum, Op::Fminimum, Op::Fmaximum] {
                check(float, op);
            }
        }
    }

    #[test]
    fn mixed_call_preserves_argument_positions_and_aligned_home_space() {
        let alloc = blaze_own::testing::heap().alloc();
        for conv in [Conv::SysV64, Conv::Win64] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let tys = [Ty::I64, Ty::F64, Ty::I64, Ty::F64, Ty::I64];
            let sig = b.sig(conv, Variadic::No, &tys.map(Param::of), &[Param::of(Ty::F64)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let args = tys.map(|ty| b.param(ty));
            let result = b.call(Flags::NONE, callee, sig, &args);
            b.ret(&[result]);
            let func = must_ok(b.finish_verified());
            for (mode, kind) in [(CallMode::DirectBl, RelocKind::Pc32), (CallMode::GotSlot, RelocKind::GotPc32)] {
                let out = must_ok(emit(func.verified(), &Callee, BASELINE, mode, alloc));
                let code = out.code.as_slice();
                assert!(out.is_x86_64);
                assert!(code.starts_with(&[0x55, 0x48, 0x89, 0xe5]));
                assert_eq!(out.frame % 16, 0);
                let frame = must_some(out.unwind_frame);
                assert_eq!(frame, blaze_code::unwind::Frame::PLAIN);
                assert!(frame.word().is_ok());
                assert_eq!(out.relocs.len(), 1);
                let reloc = out.relocs[0];
                assert_eq!((reloc.kind, reloc.addend, reloc.target), (kind, -4, 0));
                assert_eq!(out.targets[0].symbol, Symbol::of_name("callee"));
                let at = must_ok(usize::try_from(reloc.at));
                assert_eq!(&code[at..at + 4], &[0; 4]);
                if mode == CallMode::DirectBl {
                    assert_eq!(code[at - 1], 0xe8);
                } else {
                    assert_eq!(&code[at - 2..at], &[0xff, 0x15]);
                }
                let has = |bytes: &[u8]| code[..at].windows(bytes.len()).any(|w| w == bytes);
                if conv == Conv::Win64 {
                    // rcx, xmm1, r8, xmm3, then the stack above the four home slots.
                    assert!(has(&[0x48, 0x8b, 0x4d, 0xf8]));
                    assert!(has(&[0xf2, 0x0f, 0x10, 0x4d, 0xf0]));
                    assert!(has(&[0x4c, 0x8b, 0x45, 0xe8]));
                    assert!(has(&[0xf2, 0x0f, 0x10, 0x5d, 0xe0]));
                    assert!(code.ends_with(&[0x48, 0x8d, 0x65, 0, 0x5d, 0xc3]));
                    assert!(out.frame >= 5 * 8 + 32 + 8);
                    assert!(code.windows(4).any(|w| w[1] == 0x8b && w[2] & 0xc7 == 0x45 && w[3] == 48));
                    assert!(code.windows(5).any(|w| w[1] == 0x89 && w[2] & 0xc7 == 0x44 && w[3..] == [0x24, 32]));
                } else {
                    // Independent SysV cursors select rdi, xmm0, rsi, xmm1, rdx.
                    assert!(has(&[0x48, 0x8b, 0x7d, 0xf8]));
                    assert!(has(&[0xf2, 0x0f, 0x10, 0x45, 0xf0]));
                    assert!(has(&[0x48, 0x8b, 0x75, 0xe8]));
                    assert!(has(&[0xf2, 0x0f, 0x10, 0x4d, 0xe0]));
                    assert!(has(&[0x48, 0x8b, 0x55, 0xd8]));
                }
            }
        }
    }

    #[test]
    fn blaze_result_captures_carry_before_narrowing_and_sets_it_after_teardown() {
        let alloc = blaze_own::testing::heap().alloc();
        for with_value in [false, true] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let pair = [Param::of(Ty::I8), Param::of(Ty::I1)];
            let flag = [Param::of(Ty::I1)];
            let rets: &[Param] = if with_value { &pair } else { &flag };
            let mut storage = Param::of(Ty::PTR);
            storage.facts.deref = 65536;
            let sig = b.sig(Conv::BlazeResult, Variadic::No, &[storage], rets);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let cold = b.param(Ty::PTR);
            let result = b.call(Flags::NONE, callee, sig, &[cold]);
            if with_value {
                let ok = b.project(result, 0);
                let err = b.project(result, 1);
                b.ret(&[ok, err]);
            } else {
                b.ret(&[result]);
            }
            let func = must_ok(b.finish_verified());
            for mode in [CallMode::DirectBl, CallMode::GotSlot] {
                let out = must_ok(emit(func.verified(), &Callee, BASELINE, mode, alloc));
                // Five SSA homes and at most one extra result home, no payload copy.
                assert!(out.frame <= 48);
                let at = must_ok(usize::try_from(must_some(out.relocs.first()).at));
                let after_call = must_some(out.code.as_slice().get(at + 4..));
                // setb r10b, then eventually pop rbp; shr r10d, 1; ret.
                assert!(after_call.starts_with(&[0x41, 0x0f, 0x92, 0xc2]));
                assert!(after_call.ends_with(&[0x5d, 0x41, 0xd1, 0xea, 0xc3]));
            }
        }
    }

    #[test]
    fn sysv_two_results_use_both_return_registers() {
        let alloc = blaze_own::testing::heap().alloc();
        for ty in [Ty::I64, Ty::F64] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let pair = [Param::of(ty); 2];
            let sig = b.sig(Conv::SysV64, Variadic::No, &pair, &pair);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let first = b.param(ty);
            let second = b.param(ty);
            b.ret(&[second, first]);
            let func = must_ok(b.finish_verified());
            let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc));
            if ty == Ty::I64 {
                assert!(out.code.windows(4).any(|w| w == [0x48, 0x8b, 0x45, 0xf0]));
                assert!(out.code.windows(4).any(|w| w == [0x48, 0x8b, 0x55, 0xf8]));
            } else {
                assert!(out.code.windows(5).any(|w| w == [0xf2, 0x0f, 0x10, 0x45, 0xf0]));
                assert!(out.code.windows(5).any(|w| w == [0xf2, 0x0f, 0x10, 0x4d, 0xf8]));
            }
        }
    }

    #[test]
    fn sret_survives_indirect_call_and_local_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        for conv in [Conv::SysV64, Conv::Win64] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sret = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };
            let sig = b.sig(conv, Variadic::No, &[sret, Param::of(Ty::PTR)], &[]);
            let callee = b.sig(conv, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let target = b.param(Ty::PTR);
            let ptr = b.slot_addr(slot);
            b.call_indirect(Flags::NONE, target, callee, &[ptr]);
            let val = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, val, dst, 0, MemAttrs::aligned(3));
            b.ret(&[]);
            let func = must_ok(b.finish_verified());
            let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc));
            assert!(out.relocs.is_empty());
            let call = must_some(out.code.windows(2).position(|w| w[0] == 0xff && w[1] & 0x38 == 0x10));
            assert!(out.code[call + 2..].windows(4).any(|w| w == [0x48, 0x8b, 0x45, 0xf8]));
        }
    }

    #[test]
    fn narrow_pointer_offset_is_signed() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let ptr = Param::of(Ty::PTR);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[ptr, Param::of(Ty::I8)], &[ptr]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        let offset = b.param(Ty::I8);
        let result = b.ptr_add(Flags::NONE, base, offset);
        b.ret(&[result]);
        let func = must_ok(b.finish_verified());
        let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::DirectBl, alloc));
        // movsx r11, r11b; add r10, r11
        assert!(out.code.windows(7).any(|w| w == [0x4d, 0x0f, 0xbe, 0xdb, 0x4d, 0x01, 0xda]));
    }

    #[test]
    fn swapping_loop_parameters_patches_a_backward_edge() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64); 2], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let a = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        let yes = b.iconst(Ty::I1, 1);
        let no = b.iconst(Ty::I1, 0);
        b.jump((header, &[a, c, yes]));
        b.begin(header);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let again = b.param(Ty::I1);
        b.br(Flags::NONE, again, (header, &[y, x, no]), (exit, &[x]));
        b.begin(exit);
        let result = b.param(Ty::I64);
        b.ret(&[result]);
        let func = must_ok(b.finish_verified());
        let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::DirectBl, alloc));
        assert!(out.code.windows(5).enumerate().any(|(at, w)| {
            if w[0] != 0xe9 {
                return false;
            }
            let delta = i32::from_le_bytes(must_ok(w[1..].try_into()));
            delta < -5 && must_ok(i32::try_from(at + 5)) + delta >= 4
        }));
    }

    #[test]
    fn trap_ordinals_count_dead_sinks_and_exclude_explicit_traps() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[]);
        b.set_signature(sig);
        let [entry, dead, raw, live] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let cond = b.param(Ty::I1);
        b.br(Flags::NONE, cond, (raw, &[]), (live, &[]));
        b.begin(dead);
        b.unreachable();
        b.begin(raw);
        b.trap(1);
        b.begin(live);
        b.unreachable();
        let func = must_ok(b.finish_verified());
        let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc));
        let mut sites = out.traps.iter().filter_map(|row| row.site);
        assert_eq!(sites.next(), Some((0, 1)));
        assert_eq!(sites.next(), None);
        let (standalone, stats) = must_ok(emit_with_opt_tier(
            func.verified(), &Callee, BASELINE, OptTier::FastDev, CallMode::GotSlot, alloc,
        ));
        assert!(stats.tpde_stream);
        assert!(standalone.traps.iter().all(|row| row.site.is_none()));
        let source = TrapSource { ordinal: 1, kind: TrapKind::AfterPanic, site: Some((19, 27)), subject: None };
        let record = |sources: &[TrapSource]| emit_opt_record_with_profile(
            func.verified(), &Callee, &RoutinePlaces::NONE, BASELINE, EmitProfile::Fast, sources, alloc,
        );
        let (recorded, _, _) = must_ok(record(&[source]));
        let row = must_some(recorded.traps.iter().find(|row| row.site == source.site));
        assert_eq!(row.kind, source.kind);
        let at = must_ok(usize::try_from(row.at));
        assert_eq!(&recorded.code[at..at + 2], &[0x0f, 0x0b]);
        assert!(matches!(
            record(&[TrapSource { ordinal: 2, ..source }]),
            Err(crate::RecordEmitError::TrapOrdinal { ordinal: 2, unreachables: 2 })
        ));
    }

    #[test]
    fn division_and_source_traps_have_distinct_identities() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64); 2], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        b.binary(Op::Sdiv, Flags::NONE, x, y);
        b.unreachable();
        let func = must_ok(b.finish_verified());
        let out = must_ok(emit(func.verified(), &Callee, BASELINE, CallMode::DirectBl, alloc));
        assert_eq!(out.traps.len(), 3);
        assert_eq!(out.traps[0].site, None);
        assert_eq!(out.traps[1].site, None);
        assert_eq!(out.traps[2].site, Some((0, 0)));
        for trap in out.traps.iter() {
            let at = must_ok(usize::try_from(trap.at));
            assert_eq!(&out.code[at..at + 2], &[0x0f, 0x0b]);
        }
    }

    #[test]
    fn win64_shadow_space_can_push_frame_past_the_probe_limit() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::Win64, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        // Two SSA homes plus the slot fit. The call's home area takes the frame to 4096.
        b.slot(4048, 4, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.call(Flags::NONE, callee, sig, &[]);
        b.ret(&[]);
        let func = must_ok(b.finish_verified());
        assert!(matches!(
            emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc),
            Err(TpdeX64Bail::Limit)
        ));
    }

    #[test]
    fn variadic_definition_requires_optimizer() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::Yes, &[Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.param(Ty::I64);
        b.ret(&[]);
        let func = must_ok(b.finish_verified());
        assert!(matches!(
            emit(func.verified(), &Callee, BASELINE, CallMode::GotSlot, alloc),
            Err(TpdeX64Bail::Abi)
        ));
    }
}
