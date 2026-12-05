//! AArch64 release-mode optimization helpers for `TierName::Optimizer`:
//! - **Granlund–Montgomery magic-multiply unsigned division** (replaces 12-cycle `udiv` with
//!   3-cycle `umulh` + shift for arbitrary non-power-of-2 64-bit constant divisors)
//! - **Tail-Call Optimization (`TCO`) site detection** (`r = call f(args); return r` -> `b f`)
//! - **Dense switch jump-table planner** (O(1) PC-relative `ldrsw` + `br` dispatch).

use blaze_lir::{
    Block, Op, Ty, View,
    func::{Conv, ParamKind, SigId},
    op::{Field, Layout},
};
use blaze_own::{Alloc, Vec};

/// Sound monotone escape analysis over local stack slots (`Op::SlotAddr`): returns `true` iff any
/// pointer derived from any `Op::SlotAddr` in `view` may escape into memory, a cast/expose, a
/// return value, or ANY call (including a candidate tail call).
///
/// When `false` is returned (including dead/unused slots after SROA or purely local scratch slots
/// whose addresses are only ever loaded/stored through and never leaked), tearing down the caller's
/// stack frame before an implicit tail call is 100% sound.
pub(crate) fn any_slot_escapes(view: &View<'_>, alloc: Alloc<'_>) -> bool {
    if view.slots.is_empty() {
        return false;
    }
    let len = view.len();
    let mut has_slot_addr = false;
    for inst in 0..len {
        if view.op(inst) == Op::SlotAddr {
            has_slot_addr = true;
            break;
        }
    }
    if !has_slot_addr {
        return false;
    }

    let mut taint: Vec<bool, Alloc<'_>> = Vec::from_elem_in(false, len, alloc);
    for inst in 0..len {
        if view.op(inst) == Op::SlotAddr
            && let Some(slot) = taint.get_mut(inst)
        {
            *slot = true;
        }
    }

    let at_u32 = |s: &[u32], i: usize| -> u32 { s.get(i).copied().unwrap_or(0) };
    let is_tainted = |t: &[bool], v: u32| -> bool { t.get(idx(v)).copied().unwrap_or(false) };

    // Helper: visit all value operands and target edges of `inst`.
    let propagate_edge = |view: &View<'_>, blk: u32, args_start: usize, argc: usize, taint: &mut [bool]| -> bool {
        let params = view.params(Block(blk));
        let mut changed = false;
        for k in 0..argc {
            let arg = at_u32(view.extra, args_start + k);
            if is_tainted(taint, arg)
                && let Some(p_slot) = taint.get_mut(params.start + k)
                && !*p_slot
            {
                *p_slot = true;
                changed = true;
            }
        }
        changed
    };

    // Phase 1: monotone fixed-point propagation of slot-address provenance.
    for _ in 0..=len {
        let mut changed = false;
        for inst in 0..len {
            let op = view.op(inst);
            match op {
                Op::PtrAdd | Op::PtrWithAddr => {
                    let base = at_u32(view.extra, idx(at_u32(view.data, inst)));
                    if is_tainted(&taint, base)
                        && let Some(slot) = taint.get_mut(inst)
                        && !*slot
                    {
                        *slot = true;
                        changed = true;
                    }
                }
                Op::Freeze => {
                    let v = at_u32(view.data, inst);
                    if is_tainted(&taint, v)
                        && let Some(slot) = taint.get_mut(inst)
                        && !*slot
                    {
                        *slot = true;
                        changed = true;
                    }
                }
                Op::Select => {
                    let at = idx(at_u32(view.data, inst));
                    let a = at_u32(view.extra, at + 1);
                    let b = at_u32(view.extra, at + 2);
                    if (is_tainted(&taint, a) || is_tainted(&taint, b))
                        && let Some(slot) = taint.get_mut(inst)
                        && !*slot
                    {
                        *slot = true;
                        changed = true;
                    }
                }
                Op::Jump => {
                    let at = idx(at_u32(view.data, inst));
                    let blk = at_u32(view.extra, at);
                    let argc = idx(at_u32(view.extra, at + 1));
                    if propagate_edge(view, blk, at + 2, argc, &mut taint) {
                        changed = true;
                    }
                }
                Op::Br => {
                    let at = idx(at_u32(view.data, inst));
                    let t_blk = at_u32(view.extra, at + 1);
                    let t_argc = idx(at_u32(view.extra, at + 2));
                    let f_at = at + 3 + t_argc;
                    let f_blk = at_u32(view.extra, f_at);
                    let f_argc = idx(at_u32(view.extra, f_at + 1));
                    if propagate_edge(view, t_blk, at + 3, t_argc, &mut taint) {
                        changed = true;
                    }
                    if propagate_edge(view, f_blk, f_at + 2, f_argc, &mut taint) {
                        changed = true;
                    }
                }
                Op::Switch => {
                    let at = idx(at_u32(view.data, inst));
                    let scrut = at_u32(view.extra, at);
                    let def_blk = at_u32(view.extra, at + 1);
                    let def_argc = idx(at_u32(view.extra, at + 2));
                    if propagate_edge(view, def_blk, at + 3, def_argc, &mut taint) {
                        changed = true;
                    }
                    let cases_at = at + 3 + def_argc;
                    let n_cases = idx(at_u32(view.extra, cases_at));
                    let width = idx(Ty(view.tys.get(idx(scrut)).copied().unwrap_or(0)).const_words());
                    let mut p = cases_at + 1;
                    for _ in 0..n_cases {
                        p += width;
                        let c_blk = at_u32(view.extra, p);
                        let c_argc = idx(at_u32(view.extra, p + 1));
                        if propagate_edge(view, c_blk, p + 2, c_argc, &mut taint) {
                            changed = true;
                        }
                        p += 2 + c_argc;
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 2: audit every use of every tainted value. Any non-local use conservatively escapes.
    for inst in 0..len {
        let op = view.op(inst);
        match op {
            Op::Param | Op::SlotAddr | Op::SlotLive | Op::SlotDead => {}
            Op::Load | Op::AtomicLoad | Op::MaskedLoad => {}
            Op::Store | Op::AtomicStore | Op::MaskedStore => {
                // Storing a slot pointer as the *value* escapes it into memory!
                let val = at_u32(view.extra, idx(at_u32(view.data, inst)));
                if is_tainted(&taint, val) {
                    return true;
                }
            }
            Op::PtrAdd => {
                let off = at_u32(view.extra, idx(at_u32(view.data, inst)) + 1);
                if is_tainted(&taint, off) {
                    return true;
                }
            }
            Op::PtrWithAddr => {
                let addr = at_u32(view.extra, idx(at_u32(view.data, inst)) + 1);
                if is_tainted(&taint, addr) {
                    return true;
                }
            }
            Op::Freeze | Op::Icmp | Op::Assume | Op::Jump => {}
            Op::Select => {
                let cond = at_u32(view.extra, idx(at_u32(view.data, inst)));
                if is_tainted(&taint, cond) {
                    return true;
                }
            }
            Op::Br | Op::Switch => {
                let cond = at_u32(view.extra, idx(at_u32(view.data, inst)));
                if is_tainted(&taint, cond) {
                    return true;
                }
            }
            Op::Memcpy | Op::Memmove | Op::Memcmp => {
                let len_v = at_u32(view.extra, idx(at_u32(view.data, inst)) + 2);
                if is_tainted(&taint, len_v) {
                    return true;
                }
            }
            Op::Memset => {
                let at = idx(at_u32(view.data, inst));
                if is_tainted(&taint, at_u32(view.extra, at + 1))
                    || is_tainted(&taint, at_u32(view.extra, at + 2))
                {
                    return true;
                }
            }
            // Calls, invokes, returns, pointer-to-int casts, asm, atomics, etc.: any tainted operand escapes!
            _ => match op.info().layout {
                Layout::None => {}
                Layout::Data(Field::Value) => {
                    if is_tainted(&taint, at_u32(view.data, inst)) {
                        return true;
                    }
                }
                Layout::Data(_) => {}
                Layout::Extra(fields) => {
                    let mut p = idx(at_u32(view.data, inst));
                    let mut scrut: Option<u32> = None;
                    for &field in fields {
                        match field {
                            Field::Value => {
                                let v = at_u32(view.extra, p);
                                scrut = Some(v);
                                if is_tainted(&taint, v) {
                                    return true;
                                }
                                p += 1;
                            }
                            Field::Values => {
                                let n = idx(at_u32(view.extra, p));
                                for k in 0..n {
                                    if is_tainted(&taint, at_u32(view.extra, p + 1 + k)) {
                                        return true;
                                    }
                                }
                                p += 1 + n;
                            }
                            Field::Target => {
                                let n = idx(at_u32(view.extra, p + 1));
                                for k in 0..n {
                                    if is_tainted(&taint, at_u32(view.extra, p + 2 + k)) {
                                        return true;
                                    }
                                }
                                p += 2 + n;
                            }
                            Field::Cases => {
                                let width = scrut.map_or(0, |s| {
                                    idx(Ty(view.tys.get(idx(s)).copied().unwrap_or(0)).const_words())
                                });
                                let n = idx(at_u32(view.extra, p));
                                p += 1;
                                for _ in 0..n {
                                    p += width;
                                    let argc = idx(at_u32(view.extra, p + 1));
                                    for k in 0..argc {
                                        if is_tainted(&taint, at_u32(view.extra, p + 2 + k)) {
                                            return true;
                                        }
                                    }
                                    p += 2 + argc;
                                }
                            }
                            Field::Blocks | Field::Mask => {
                                let n = idx(at_u32(view.extra, p));
                                p += 1 + n;
                            }
                            Field::Const => {
                                let w = idx(Ty(view.tys.get(inst).copied().unwrap_or(0)).const_words());
                                p += w;
                            }
                            _ => p += 1,
                        }
                    }
                }
            },
        }
    }
    false
}

#[inline]
fn idx(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Plan for replacing 64-bit unsigned division `n / d` (`d >= 3`, non-power-of-2) with `umulh`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MagicUdiv64 {
    /// `d > u64::MAX / 2`: `n / d == u64::from(n >= d)` (single `cmp + cset hs`!).
    CompareGe(u64),
    /// Direct multiply-high: `umulh(n, magic) >> shift`.
    MulShift { magic: u64, shift: u32 },
    /// Overflowing-magic form: `q = umulh(n, magic); (((n - q) >> 1) + q) >> post_shift`.
    MulAddShift { magic: u64, post_shift: u32 },
}

/// Computes the exact Granlund–Montgomery magic multiplier for 64-bit unsigned division by `d`.
///
/// Returns `None` for `d == 0`, `d == 1`, or powers of 2 (which strength-reduce to `lsr`).
/// Exact for every `n` in `0..=u64::MAX`.
pub(crate) fn compute_magic_udiv64(d: u64) -> Option<MagicUdiv64> {
    if d <= 2 || d.is_power_of_two() {
        return None;
    }
    if d > (u64::MAX / 2) {
        return Some(MagicUdiv64::CompareGe(d));
    }
    let d128 = u128::from(d);
    let max_n = u128::from(u64::MAX);
    // Largest n <= 2^64 - 1 with n ≡ -1 (mod d): nc = floor(2^64 / d) * d - 1.
    let two64 = 1u128 << 64;
    let nc = two64 - (two64 % d128) - 1;

    // 1. Try direct `umulh(n, m) >> shift` (`m < 2^64`).
    for shift in 0..63u32 {
        let two_p = 1u128 << (64 + shift);
        let rem = two_p % d128;
        let delta = d128 - rem;
        let m = (two_p + delta) / d128;
        if m <= max_n && nc.checked_mul(delta).is_some_and(|p| p < two_p) {
            if let Ok(magic) = u64::try_from(m) {
                return Some(MagicUdiv64::MulShift { magic, shift });
            }
        }
    }

    // 2. Overflowing-magic form (`2^64 <= m < 2^65`, `shift >= 1`).
    for shift in 1..64u32 {
        let two_p = 1u128 << (64 + shift);
        let rem = two_p % d128;
        let delta = d128 - rem;
        let m = (two_p + delta) / d128;
        if m > max_n && m < (two64 << 1) && nc.checked_mul(delta).is_some_and(|p| p < two_p) {
            if let Ok(magic) = u64::try_from(m - two64) {
                return Some(MagicUdiv64::MulAddShift {
                    magic,
                    post_shift: shift - 1,
                });
            }
        }
    }
    None
}

/// Marks direct/indirect call instructions eligible for Tail-Call Optimization (`b` / `br` after
/// epilogue instead of `bl`/`blr` + epilogue + `ret`).
///
/// A call at `inst` is tail-callable when:
/// - The immediately following instruction in the same block is `Op::Return` returning the call's
///   exact result (or void for void calls).
/// - Callee signature has the same C ABI, no `sret`/`byval`, and matching return types/extensions.
/// - No stack slots are used in the function (guarantees no pointer to a local stack slot can
///   escape into the tail-called callee after the frame is torn down!).
/// - For direct `Op::Call`, `allow_direct_tco` is `true` (direct `Branch26` mode for export).
pub(crate) fn detect_tail_calls<'a>(
    view: &View<'_>,
    allow_direct_tco: bool,
    os: crate::Os,
    alloc: Alloc<'a>,
) -> Vec<bool, Alloc<'a>> {
    let len = view.len();
    let mut is_tail: Vec<bool, Alloc<'a>> = Vec::with_capacity_in(len, alloc);
    for inst in 0..len {
        is_tail.push(matches!(view.op(inst), Op::TailCall | Op::TailCallIndirect));
    }
    // Only bail on implicit TCO when a local stack slot's address can actually escape into memory
    // or a call (dead/SROA'd slots and purely local non-escaping scratch slots do NOT block TCO!).
    // Explicit `Op::TailCall`/`Op::TailCallIndirect` (RFC 3407 `become`) already dropped all locals
    // and stays marked true above.
    if any_slot_escapes(view, alloc) {
        return is_tail;
    }
    let func_sig_id = SigId(view.head.sig);
    let func_sig = view.sig(func_sig_id);
    if Conv::from_byte(func_sig.conv) != Some(Conv::C) {
        return is_tail;
    }
    let has_stacked = |sig: blaze_lir::func::Sig<'_>| -> bool {
        let mut regs = crate::pass::Regs::new(os);
        for p in sig.params {
            if ParamKind::from_byte(p.kind) == Some(ParamKind::Sret) {
                continue;
            }
            let pty = Ty(p.ty);
            if !pty.is_scalar() || regs.next(pty).is_none() {
                return true;
            }
        }
        false
    };
    if func_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) != Some(ParamKind::Value)) || has_stacked(func_sig) {
        return is_tail;
    }

    for b in 0..view.blocks() {
        let range = view.block(Block(u32_of(b)));
        if range.len() < 2 {
            continue;
        }
        let term = range.end - 1;
        let prev = term - 1;
        if view.op(term) != Op::Return {
            continue;
        }
        let op = view.op(prev);
        let eligible_op = (op == Op::Call && allow_direct_tco) || op == Op::CallIndirect;
        if !eligible_op {
            continue;
        }
        let Some(&call_at_raw) = view.data.get(prev) else {
            continue;
        };
        let call_at = idx(call_at_raw);
        let Some(&call_sig_raw) = view.extra.get(call_at + 1) else {
            continue;
        };
        let call_sig_id = SigId(call_sig_raw);
        let call_sig = view.sig(call_sig_id);
        if Conv::from_byte(call_sig.conv) != Some(Conv::C) {
            continue;
        }
        // A C-variadic call is never made a tail call: its `...` values may sit in the
        // caller's outgoing area, which the tail call tears down (the explicit form is refused
        // the same way: isel.rs `SigSite::TailCall`, pass.rs `tail_call`).
        if call_sig.bits & blaze_lir::func::SigRec::VARIADIC != 0 {
            continue;
        }
        if call_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) != Some(ParamKind::Value)) || has_stacked(call_sig) {
            continue;
        }
        // Return signatures must match identically (types, count, sign/zero ext).
        if call_sig.rets.len() != func_sig.rets.len() {
            continue;
        }
        let rets_match = call_sig.rets.iter().zip(func_sig.rets.iter()).all(|(a, b)| {
            a.ty == b.ty && a.kind == b.kind && a.ext == b.ext
        });
        if !rets_match {
            continue;
        }
        let Some(&ret_at_raw) = view.data.get(term) else {
            continue;
        };
        let ret_at = idx(ret_at_raw);
        let Some(&retc_raw) = view.extra.get(ret_at) else {
            continue;
        };
        let retc = idx(retc_raw);
        let returns_call = match retc {
            0 => view.tys.get(prev).copied().map(Ty) == Some(Ty::NONE),
            1 => view.extra.get(ret_at + 1).copied().map(idx) == Some(prev),
            _ => false,
        };
        if returns_call {
            if let Some(slot) = is_tail.get_mut(prev) {
                *slot = true;
            }
        }
    }
    is_tail
}

/// Marks direct/indirect call instructions eligible for x86-64 Tail-Call Optimization
/// (`jmp rel32` / `jmp r11` after epilogue), enforcing exact x86-64 ABI register limits:
/// - **SysV64 (`Conv::C` / `Conv::SysV64`)**: at most 6 GPR + 8 XMM arguments (independent).
/// - **Win64 (`Conv::Win64`)**: at most 4 positional argument slots (GPR or XMM per slot).
///
/// Cross-ABI calls (`SysV64 <-> Win64`) are never implicitly tail-called because their
/// callee-saved register sets and 32-byte home-space rules differ.
pub(crate) fn detect_tail_calls_x64<'a>(
    view: &View<'_>,
    allow_direct_tco: bool,
    alloc: Alloc<'a>,
) -> Vec<bool, Alloc<'a>> {
    let len = view.len();
    let mut is_tail: Vec<bool, Alloc<'a>> = Vec::with_capacity_in(len, alloc);
    for inst in 0..len {
        is_tail.push(matches!(view.op(inst), Op::TailCall | Op::TailCallIndirect));
    }
    if any_slot_escapes(view, alloc) {
        return is_tail;
    }
    let abi_of = |conv_byte: u8| -> Option<bool> {
        match Conv::from_byte(conv_byte) {
            Some(Conv::C | Conv::SysV64) => Some(false), // SysV64
            Some(Conv::Win64) => Some(true),             // Win64
            _ => None,
        }
    };
    let func_sig = view.sig(SigId(view.head.sig));
    let Some(func_is_win64) = abi_of(func_sig.conv) else {
        return is_tail;
    };
    let has_stacked = |sig: blaze_lir::func::Sig<'_>, is_win64: bool| -> bool {
        if is_win64 {
            return sig.params.len() > 4;
        }
        let (mut gpr, mut fp) = (0usize, 0usize);
        for p in sig.params {
            let ty = Ty(p.ty);
            if ty.is_scalar() && ty.is_float() {
                fp += 1;
            } else {
                gpr += 1;
            }
        }
        gpr > 6 || fp > 8
    };
    if func_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) != Some(ParamKind::Value))
        || has_stacked(func_sig, func_is_win64)
    {
        return is_tail;
    }

    for b in 0..view.blocks() {
        let range = view.block(Block(u32_of(b)));
        if range.len() < 2 {
            continue;
        }
        let term = range.end - 1;
        let prev = term - 1;
        if view.op(term) != Op::Return {
            continue;
        }
        let op = view.op(prev);
        let eligible_op = (op == Op::Call && allow_direct_tco) || op == Op::CallIndirect;
        if !eligible_op {
            continue;
        }
        let Some(&call_at_raw) = view.data.get(prev) else {
            continue;
        };
        let call_at = idx(call_at_raw);
        let Some(&call_sig_raw) = view.extra.get(call_at + 1) else {
            continue;
        };
        let call_sig = view.sig(SigId(call_sig_raw));
        if abi_of(call_sig.conv) != Some(func_is_win64) {
            continue;
        }
        if call_sig.bits & blaze_lir::func::SigRec::VARIADIC != 0 {
            continue;
        }
        if call_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) != Some(ParamKind::Value))
            || has_stacked(call_sig, func_is_win64)
        {
            continue;
        }
        if call_sig.rets.len() != func_sig.rets.len() {
            continue;
        }
        let rets_match = call_sig.rets.iter().zip(func_sig.rets.iter()).all(|(a, b)| {
            a.ty == b.ty && a.kind == b.kind && a.ext == b.ext
        });
        if !rets_match {
            continue;
        }
        let Some(&ret_at_raw) = view.data.get(term) else {
            continue;
        };
        let ret_at = idx(ret_at_raw);
        let Some(&retc_raw) = view.extra.get(ret_at) else {
            continue;
        };
        let retc = idx(retc_raw);
        let returns_call = match retc {
            0 => view.tys.get(prev).copied().map(Ty) == Some(Ty::NONE),
            1 => view.extra.get(ret_at + 1).copied().map(idx) == Some(prev),
            _ => false,
        };
        if returns_call {
            if let Some(slot) = is_tail.get_mut(prev) {
                *slot = true;
            }
        }
    }
    is_tail
}

/// Checks if a switch terminator qualifies for a dense PC-relative jump table (`O(1)` dispatch).
///
/// Returns `Some((min_val, span))` where `span = (max_val - min_val) as usize + 1` when:
/// - `num_cases >= 4`
/// - `max_val - min_val <= 255` and `span <= num_cases * 2 + 4` (dense enough to be compact).
pub(crate) fn dense_switch_plan(view: &View<'_>, inst: usize) -> Option<(u64, usize)> {
    let at = idx(*view.data.get(inst)?);
    let scrutinee = *view.extra.get(at)?;
    let default_argc = idx(*view.extra.get(at + 2)?);
    let cases_at = at + 3 + default_argc;
    let num_cases = idx(*view.extra.get(cases_at)?);
    if num_cases < 4 {
        return None;
    }
    let width_words = idx(Ty(*view.tys.get(idx(scrutinee))?).const_words());
    if width_words == 0 || width_words > 2 {
        return None;
    }
    let mut pos = cases_at + 1;
    let mut min_v = u64::MAX;
    let mut max_v = 0u64;
    for _ in 0..num_cases {
        let mut case_val = 0u64;
        for w in (0..width_words).rev() {
            case_val = (case_val << 32) | u64::from(*view.extra.get(pos + w)?);
        }
        pos += width_words;
        let case_argc = idx(*view.extra.get(pos + 1)?);
        pos += 2 + case_argc;
        if case_val < min_v {
            min_v = case_val;
        }
        if case_val > max_v {
            max_v = case_val;
        }
    }
    let diff = max_v.checked_sub(min_v)?;
    if diff > 255 {
        return None;
    }
    let span = usize::try_from(diff).ok()? + 1;
    if span <= num_cases * 2 + 4 {
        Some((min_v, span))
    } else {
        None
    }
}

