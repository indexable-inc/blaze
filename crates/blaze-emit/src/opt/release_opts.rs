//! AArch64 release-mode optimization helpers for `TierName::Optimizer`:
//! - **Granlund–Montgomery magic-multiply unsigned division** (replaces 12-cycle `udiv` with
//!   3-cycle `umulh` + shift for arbitrary non-power-of-2 64-bit constant divisors)
//! - **Tail-Call Optimization (`TCO`) site detection** (`r = call f(args); return r` -> `b f`)
//! - **Dense switch jump-table planner** (O(1) PC-relative `ldrsw` + `br` dispatch).

use blaze_lir::{
    Block, Op, Ty, View,
    func::{Conv, ParamKind, Sig, SigId},
};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, cap::{BrandedVec, Vec}};

use crate::{ScratchVecGuard, scalar::vec_filled, scratch_vec};

use super::{
    lir_helpers::{for_each_edge, for_each_succ},
    x86_64::{X64Abi, next_x64_arg},
};

fn frame_address(op: Op) -> bool {
    matches!(op, Op::SlotAddr | Op::FrameAddress | Op::StackPointer | Op::StackSave | Op::DynAlloca)
}

/// Extend a set of blocks to all their successors, including unwind, asm labels and switch cases.
fn flood_blocks<'id>(
    view: &View<'_>,
    marked: &mut [bool],
    work: &mut BrandedVec<'id, usize>,
    cx: &BrandedAlloc<'id, Alloc<'_>>,
) -> Option<()> {
    while let Some(block) = work.pop() {
        let mut complete = Some(());
        for_each_succ(view, block, |next| {
            let Some(mark) = marked.get_mut(next) else {
                complete = None;
                return;
            };
            if !*mark {
                *mark = true;
                work.push(cx, next);
            }
        });
        complete?;
    }
    Some(())
}

/// Mark where a frame pointer may have escaped by the end of a block. Implicit candidates
/// are immediately followed by a return of just the call result (or nothing), so this includes
/// escapes in the call itself and cannot include an unrelated later use in the same block.
fn frame_escape_blocks<'a>(view: &View<'_>, alloc: Alloc<'a>) -> ScratchVecGuard<'a, bool> {
    // Any incomplete traversal disables implicit tail calls for the entire function.
    BrandedAlloc::scope(alloc, |cx| {
        let mut reachable = LinearGuard::new(BrandedVec::from_elem_in(cx, false, view.blocks()), |v| v.free(cx));
        let mut work = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        *reachable.first_mut()? = true;
        work.push(cx, 0);
        flood_blocks(view, &mut reachable, &mut work, cx)?;

        // Index only provenance-preserving uses. Each edge is visited at most once, even for
        // loop-carried block arguments or a definition laid out after its uses.
        let mut taint = LinearGuard::new(BrandedVec::from_elem_in(cx, false, view.len()), |v| v.free(cx));
        let mut head = LinearGuard::new(BrandedVec::from_elem_in(cx, usize::MAX, view.len()), |v| v.free(cx));
        let mut edges = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        let mut link = |from: usize, to: usize| {
            let slot = head.get_mut(from)?;
            let next = edges.len();
            edges.push(cx, (to, *slot));
            *slot = next;
            Some(())
        };
        let mut escaped = with alloc = alloc { vec_filled(view.blocks(), false) };
        for (b, (&reach, escape)) in reachable.iter().zip(escaped.as_mut_slice()).enumerate() {
            if !reach {
                continue;
            }
            for inst in view.block(Block(u32_of(b))) {
                let op = view.op(inst);
                if frame_address(op) {
                    *taint.get_mut(inst)? = true;
                    work.push(cx, inst);
                } else if matches!(op, Op::PtrAdd | Op::PtrWithAddr | Op::Freeze) {
                    link(view.operands(inst).value().index(), inst)?;
                } else if op == Op::Select {
                    let mut args = view.operands(inst);
                    args.value();
                    link(args.value().index(), inst)?;
                    link(args.value().index(), inst)?;
                } else if matches!(op, Op::Jump | Op::Br | Op::Switch) {
                    let mut complete = Some(());
                    for_each_edge(view, inst, |to, at, n| {
                        let first = view.block(Block(to)).start;
                        complete = complete.and_then(|()| {
                            let args = view.extra.get(at..at.checked_add(n)?)?;
                            for (k, &value) in args.iter().enumerate() {
                                link(idx(value), first.checked_add(k)?)?;
                            }
                            Some(())
                        });
                    });
                    complete?;
                } else if matches!(op, Op::Asm | Op::AsmBr) {
                    // Assembly can publish SP or FP without an explicit pointer operand.
                    *escape = true;
                } else if op == Op::TargetIntrinsic {
                    // va_start can publish a pointer into the register save area without
                    // taking a SlotAddr operand.
                    let name = view.intrinsic_name(view.operands(inst).intrinsic());
                    if name == b"blaze.va_start"
                        || name == b"blaze.va_start_aapcs64"
                        || name == b"blaze.va_start_sysv64"
                    {
                        *escape = true;
                    }
                }
            }
        }
        while let Some(value) = work.pop() {
            let mut edge = *head.get(value)?;
            while let Some(&(to, next)) = edges.get(edge) {
                let mark = taint.get_mut(to)?;
                if !*mark {
                    *mark = true;
                    work.push(cx, to);
                }
                edge = next;
            }
        }

        // Seed the flood at the escaping use, not the address definition or phi edge.
        for (b, (&reach, escape)) in reachable.iter().zip(escaped.as_mut_slice()).enumerate() {
            if reach && (*escape || view.block(Block(u32_of(b))).any(|i| escapes_frame(view, i, &taint))) {
                *escape = true;
                work.push(cx, b);
            }
        }
        flood_blocks(view, escaped.as_mut_slice(), &mut work, cx)?;
        Some(escaped)
    }).unwrap_or_else(|| with alloc = alloc { vec_filled(view.blocks(), true) })
}

fn escapes_frame(view: &View<'_>, inst: usize, taint: &[bool]) -> bool {
    let mut args = view.operands(inst);
    match view.op(inst) {
        Op::Param | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::FrameAddress | Op::StackPointer
        | Op::StackSave | Op::Load | Op::AtomicLoad | Op::MaskedLoad | Op::Freeze | Op::Icmp | Op::Assume
        | Op::Jump => false,
        // Storing the pointer itself escapes, even into another local slot. Merely
        // accessing memory through it does not. Branch arguments propagate above.
        Op::Store | Op::AtomicStore | Op::MaskedStore | Op::Select | Op::Br | Op::Switch => {
            taint.get(args.value().index()).copied().unwrap_or(true)
        }
        Op::PtrAdd | Op::PtrWithAddr => {
            args.value();
            taint.get(args.value().index()).copied().unwrap_or(true)
        }
        Op::Memcpy | Op::Memmove | Op::Memcmp => {
            args.value();
            args.value();
            taint.get(args.value().index()).copied().unwrap_or(true)
        }
        Op::Memset => {
            args.value();
            taint.get(args.value().index()).copied().unwrap_or(true) || taint.get(args.value().index()).copied().unwrap_or(true)
        }
        // Conservatively treat all remaining uses as escapes, including exposure,
        // casts, calls (also indirect callees), invokes, atomics, asm and returns.
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
        | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And
        | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi
        | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin
        | Op::Smax | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
        | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev
        | Op::Fcmp | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
        | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem
        | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs
        | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
        | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::FuncAddr | Op::DataAddr | Op::TlsAddr
        | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle
        | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
        | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
        | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::Gather | Op::Scatter | Op::Call
        | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::ReturnAddress | Op::Return
        | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
        | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier
        | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::StackRestore | Op::DynAlloca => {
            let mut escapes = false;
            view.each_value(inst, |v| escapes |= taint.get(idx(v)).copied().unwrap_or(true));
            escapes
        }
    }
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

/// Marks AArch64 tail calls (`b` / `br` after the epilogue). Direct calls require Branch26 mode.
pub(crate) fn detect_tail_calls<'a>(
    view: &View<'_>,
    allow_direct_tco: bool,
    os: crate::Os,
    alloc: Alloc<'a>,
) -> ScratchVecGuard<'a, bool> {
    tail_call_sites(view, allow_direct_tco, TailTarget::Aarch64(os), alloc)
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
) -> ScratchVecGuard<'a, bool> {
    tail_call_sites(view, allow_direct_tco, TailTarget::X64, alloc)
}

#[derive(Clone, Copy)]
enum TailTarget {
    Aarch64(crate::Os),
    X64,
}

impl TailTarget {
    /// Canonical ABI for a signature with only by-value, register-passed arguments.
    fn register_abi(self, view: &View<'_>, sig: Sig<'_>) -> Option<Conv> {
        if sig.params.iter().any(|p| ParamKind::from_byte(p.kind) != Some(ParamKind::Value)) {
            return None;
        }
        let conv = Conv::from_byte(sig.conv)?;
        match self {
            Self::Aarch64(os) => {
                if conv != Conv::C && !sig.is_blaze_result() {
                    return None;
                }
                let mut regs = crate::pass::Regs::new(os);
                for p in sig.params {
                    let ty = Ty(p.ty);
                    if !ty.is_scalar() || regs.next(ty).is_none() {
                        return None;
                    }
                }
                Some(conv)
            }
            Self::X64 => {
                // Use the marshaler's placement rules. A SysV i128 needs two
                // GPRs and spills as a unit when only one register remains.
                let abi = X64Abi::of_signature(sig)?;
                let (mut gpr, mut fp, mut stack) = (0usize, 0usize, 0u32);
                for (i, p) in sig.params.iter().enumerate() {
                    let _ = next_x64_arg(view, abi, i, p, &mut gpr, &mut fp, &mut stack);
                    if stack != 0 {
                        return None;
                    }
                }
                if conv == Conv::BlazeResult {
                    return Some(conv);
                }
                Some(match abi {
                    X64Abi::SysV64 => Conv::SysV64,
                    X64Abi::Win64 => Conv::Win64,
                })
            }
        }
    }
}

/// Implicit tail calls must immediately precede a return of the exact call result or void.
fn tail_call_sites<'a>(
    view: &View<'_>,
    allow_direct_tco: bool,
    target: TailTarget,
    alloc: Alloc<'a>,
) -> ScratchVecGuard<'a, bool> {
    let len = view.len();
    let mut is_tail = with alloc = alloc { scratch_vec(Vec::with_capacity(len)) };
    let mut may_escape = false;
    for inst in 0..len {
        let op = view.op(inst);
        with alloc = alloc { is_tail.0.push(matches!(op, Op::TailCall | Op::TailCallIndirect)); }
        may_escape |= frame_address(op) || matches!(op, Op::TargetIntrinsic | Op::Asm | Op::AsmBr);
    }
    let func_sig = view.sig(SigId(view.head.sig));
    let Some(abi) = target.register_abi(view, func_sig) else {
        return is_tail;
    };

    // Share one analysis across ABI-compatible implicit candidates. Explicit `become`
    // already dropped its locals and stays marked independently above.
    let mut escaped = None;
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
        // Variadic arguments may live in the outgoing area torn down by the epilogue.
        if call_sig.bits & blaze_lir::func::SigRec::VARIADIC != 0
            || target.register_abi(view, call_sig) != Some(abi)
        {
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
        if !returns_call {
            continue;
        }
        if may_escape && escaped.get_or_insert_with(|| frame_escape_blocks(view, alloc))
            .as_slice().get(b).copied().unwrap_or(true)
        {
            continue;
        }
        if let Some(site) = is_tail.as_mut_slice().get_mut(prev) {
            *site = true;
        }
    }
    is_tail
}

/// Checks if a switch terminator qualifies for a dense PC-relative jump table (`O(1)` dispatch).
///
/// Returns `Some((min_val, span))` where `span = max_val - min_val + 1` when:
/// - `num_cases >= 4`
/// - Case edges need no argument copies. The default edge can use a shared stub.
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
        if case_argc != 0 {
            return None;
        }
        pos += 2;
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

