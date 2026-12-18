//! Native System V AMD64 (`x86_64`) Non-LLVM Optimizing Emitter (`TierName::Optimizer`).
//!
//! Shares the exact same `blaze-lir` mid-end (`SROA -> aegraph -> reassociation -> strength
//! reduction -> LICM -> bounded x86-64 e-graph superoptimizer`), then lowers directly to
//! native x86-64 machine code with:
//!
//! - **Loop-Weighted, Coalescing Chordal-SSA Register Allocation** over System V AMD64 GPRs
//!   (`rdi, rsi, rdx, rcx, r8, r9, rax, rbx, r12..r15`; `r10`/`r11` scratch) and `xmm0..xmm13`
//! - **Frameless Leaf Functions**: zero `push rbp; mov rbp, rsp` when no calls/spills/slots/callee-saves
//! - **3-Operand `lea` Fusion**: `add(a, shl(b, 1/2/3))` -> `lea [a + b*scale]`, non-destructive
//!   `add(a, b)` -> `lea [a + b]`, `add(a, imm32)` -> `lea [a + imm32]`, `mul(x, 3/5/9)` -> `lea [x + x*{2,4,8}]`
//! - **SIB Scaled Addressing**: `load`/`store(add/ptr_add(base, shl(idx, log2(size))))` -> `[base + idx*size]`
//! - **3-Operand `imul r, r, imm32`**, native 32-bit zero-extending ALU ops, `xor r32, r32` zeroing
//! - **Fused `test`/`cmp` + `jcc`/`cmovcc`**, **Granlund–Montgomery magic-multiply `udiv`** (`mul r64` -> `rdx`),
//!   **bitops** (`bswap`/`popcnt`/`lzcnt`/`tzcnt`/`rol`/`ror`), **atomics** (`lock xadd`/`xchg`/`mfence`)
//! - **Release AOT Export Mode (`CallMode::DirectBl`)**: direct `call rel32` (`RelocKind::Pc32`) +
//!   **Tail-Call Optimization** (`jmp rel32` / `jmp r11`) + cold-block sinking + 16-byte loop alignment!

use crate::{ScratchVecGuard, guard_scratch, scratch_vec};
use crate::lower_shared::{ConversionPlan, X64VecConvKind, X64VecConvPlan};
use crate::scalar::{
    align_u32, align_u64, at_bool, at_i32, at_opt, at_u8, at_u32, at_usize, has_flag, set_at, set_flag, to_idx,
    trunc_u32, u8_or_max as u8_of, u32_or_max as u32_of,
};
use blaze_bpg2::{Bpg2BodyKey, Bpg2View};
use blaze_code::record::{Held, OWN_RELRO, Space, Symbol, TrapKind, TrapRow};
use blaze_code::unwind::Frame;
use blaze_lir::{
    AtomicRmw, Block, Flags, FloatCond, IntCond, Op, Ordering, Ty, View,
    func::{BlockKind, Conv, Ext, IntrinsicId, ParamKind, ParamRec, RefId, RefKind, SigId},
};
use blaze_own::{Alloc, BTreeMap, BrandedAlloc, LinearGuard, cap::{self, BrandedVec}, soa};
use blaze_tier::{Emitted, Names, Outside, Reloc, RelocKind, TierError, TierName};
use super::lir_helpers::resolve_outside_emitted as resolve_x64_outside;

use super::CallMode;
use super::enc_x64::{
    self as x64, Cc, R8, R9, R10, R11, R12, R13, R14, R15, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP, XReg,
};
use super::layout::{compute_block_layout, compute_block_layout_with_pgo, compute_fast_block_layout};
use super::lir_helpers::{self, is_fp_ty, is_vec128_ty, is_vec256_ty, is_vec512_ty, is_vec_mask_ty};
use super::misel::{extract_const_i128, sign_extend_u64};
use super::stack_protect::{self, LINUX_X86_64_CANARY_OFFSET, StackProtectorMode};
use super::release_opts::{MagicUdiv64, compute_magic_udiv64, dense_switch_plan, detect_tail_calls_x64};

/// `asm!` blocks (x86_64/asm.rs).
mod asm;

const TIER: TierName = TierName::Optimizer;
const FRAME_OVERFLOW: TierError = TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" };

/// Single canonical x86-64 ABI specification (SysV AMD64 vs Win64) used by argument marshaling,
/// register allocation, prologue/epilogue save/restore, and C runtime calls (Rule 30).
struct X64AbiSpec {
    arg_gprs: &'static [XReg],
    arg_fps: &'static [XReg],
    c_routine_arg_gprs: [XReg; 3],
    caller_saved_gprs: &'static [XReg],
    callee_saved_gprs: &'static [XReg],
    caller_saved_xmms: &'static [XReg],
    /// Allocatable callee-saved XMMs (`xmm14`/`xmm15` stay permanently reserved as FP scratch).
    callee_saved_xmms: &'static [XReg],
    /// All ABI callee-saved XMMs (including Win64's `xmm14`/`xmm15` when FP scratch is touched).
    all_callee_saved_xmms: &'static [XReg],
    callee_saved_gpr_mask: u16,
    callee_saved_xmm_mask: u16,
    shadow_bytes: i32,
    /// `[rbp + incoming_stack_base + slot*8]` is the address of stacked incoming argument `slot`.
    incoming_stack_base: i32,
}

const fn reg_slice_mask(regs: &[XReg]) -> u16 {
    let mut mask = 0u16;
    let mut rest = regs;
    while let [reg, tail @ ..] = rest {
        assert!(*reg < 16);
        mask |= 1u16 << *reg;
        rest = tail;
    }
    mask
}

/// Canonical System V AMD64 ABI table (`r10`/`r11` GPR scratch, `xmm14`/`xmm15` FP scratch).
const SYSV64_ABI: X64AbiSpec = X64AbiSpec {
    arg_gprs: &[RDI, RSI, RDX, RCX, R8, R9],
    arg_fps: &[0, 1, 2, 3, 4, 5, 6, 7],
    c_routine_arg_gprs: [RDI, RSI, RDX],
    caller_saved_gprs: &[R8, R9, RDI, RSI, RAX, RDX, RCX],
    callee_saved_gprs: &[RBX, R12, R13, R14, R15],
    caller_saved_xmms: &[8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7],
    callee_saved_xmms: &[],
    all_callee_saved_xmms: &[],
    callee_saved_gpr_mask: reg_slice_mask(&[RBX, R12, R13, R14, R15]),
    callee_saved_xmm_mask: 0,
    shadow_bytes: 0,
    incoming_stack_base: 16, // [rbp+0]=saved rbp, [rbp+8]=ret addr, [rbp+16]=arg 0
};

/// Canonical Windows x64 (Win64) ABI table (`rdi`/`rsi` and `xmm6..=xmm15` callee-saved; 32B shadow).
const WIN64_ABI: X64AbiSpec = X64AbiSpec {
    arg_gprs: &[RCX, RDX, R8, R9],
    arg_fps: &[0, 1, 2, 3],
    c_routine_arg_gprs: [RCX, RDX, R8],
    caller_saved_gprs: &[R8, R9, RAX, RDX, RCX],
    callee_saved_gprs: &[RBX, RDI, RSI, R12, R13, R14, R15],
    caller_saved_xmms: &[0, 1, 2, 3, 4, 5],
    callee_saved_xmms: &[6, 7, 8, 9, 10, 11, 12, 13],
    all_callee_saved_xmms: &[6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    callee_saved_gpr_mask: reg_slice_mask(&[RBX, RDI, RSI, R12, R13, R14, R15]),
    callee_saved_xmm_mask: reg_slice_mask(&[6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
    shadow_bytes: 32,
    incoming_stack_base: 48, // +32B mandatory caller home/shadow space
};

const XMM13: XReg = 13;
const XMM14: XReg = 14;
const XMM15: XReg = 15;

// Compile-time invariants locking both x86-64 ABI tables against scratch/caller/callee drift.
const _: () = {
    const RESERVED_GPRS: u16 = (1 << RSP) | (1 << RBP) | (1 << R10) | (1 << R11);
    const RESERVED_XMMS: u16 = (1 << XMM14) | (1 << XMM15);
    const SPECS: [&X64AbiSpec; 2] = [&SYSV64_ABI, &WIN64_ABI];
    let mut rest: &[&X64AbiSpec] = &SPECS;
    while let [spec, tail @ ..] = rest {
        rest = tail;
        let caller_g = reg_slice_mask(spec.caller_saved_gprs);
        let callee_g = reg_slice_mask(spec.callee_saved_gprs);
        assert!(callee_g == spec.callee_saved_gpr_mask);
        assert!(caller_g & callee_g == 0, "x64 caller/callee GPR pools must be disjoint");
        assert!((caller_g | callee_g) & RESERVED_GPRS == 0, "reserved GPR leaked into allocatable pool");
        assert!(
            (caller_g | callee_g | RESERVED_GPRS) == 0xffff,
            "every x64 GPR must be accounted for in ABI spec"
        );
        let caller_x = reg_slice_mask(spec.caller_saved_xmms);
        let callee_x = reg_slice_mask(spec.callee_saved_xmms);
        let all_callee_x = reg_slice_mask(spec.all_callee_saved_xmms);
        assert!(all_callee_x == spec.callee_saved_xmm_mask);
        assert!(caller_x & callee_x == 0, "x64 caller/callee XMM pools must be disjoint");
        assert!((caller_x | callee_x) & RESERVED_XMMS == 0, "reserved XMM leaked into allocatable pool");
        assert!((callee_x & !all_callee_x) == 0, "allocatable callee-saved XMMs must be subset of all callee-saved XMMs");
        assert!(
            (caller_x | callee_x | RESERVED_XMMS) == 0xffff,
            "every x64 XMM must be accounted for in ABI spec"
        );
        let [x, y, z] = spec.c_routine_arg_gprs;
        assert!(matches!(spec.arg_gprs, [a, b, c, ..] if *a == x && *b == y && *c == z));
    }
};

/// Maximum byte length for x86-64 `Optimizer`'s inline overlap-safe `Op::Memmove`.
const OPT_X64_MEMMOVE_INLINE_MOST: u64 = 32;
/// Maximum byte length for x86-64 `Optimizer`'s inline unrolled `Op::Memcpy` / `Op::Memset`.
const OPT_X64_BULK_INLINE_MOST: u64 = 64;

/// Supported x86-64 calling conventions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum X64Abi {
    SysV64,
    Win64,
}

impl X64Abi {
    #[inline]
    const fn spec(self) -> &'static X64AbiSpec {
        match self {
            Self::SysV64 => &SYSV64_ABI,
            Self::Win64 => &WIN64_ABI,
        }
    }

    #[inline]
    /// Argument placement only. A carry signature remains distinct for tail transfers.
    pub(crate) fn of_signature(sig: blaze_lir::func::Sig<'_>) -> Option<Self> {
        let conv = Conv::from_byte(sig.conv)?;
        if conv == Conv::BlazeResult && !sig.is_blaze_result() {
            return None;
        }
        Self::placement(conv)
    }

    fn placement(conv: Conv) -> Option<Self> {
        match conv {
            Conv::C | Conv::SysV64 | Conv::BlazeResult => Some(Self::SysV64),
            Conv::Win64 => Some(Self::Win64),
            Conv::Aapcs
            | Conv::PreserveMost
            | Conv::GpuVertex
            | Conv::GpuFragment
            | Conv::GpuKernel
            | Conv::GpuDevice => None,
        }
    }

    // check_x64_subset has checked every call before layout and emission.
    fn admitted_call(conv: u8, inst: usize) -> Result<Self, TierError> {
        Conv::from_byte(conv).and_then(Self::placement).ok_or(TierError::Refused {
            tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 calling convention",
        })
    }

    fn accepts_value(self, ty: Ty) -> bool {
        (is_supported_x64_scalar(ty) && ty != Ty::NONE)
            || (self == Self::SysV64 && (is_i128_ty(ty) || ty == Ty::F128))
    }

    #[inline]
    const fn is_callee_saved_gpr(self, r: XReg) -> bool {
        r < 16 && (self.spec().callee_saved_gpr_mask & (1u16 << r)) != 0
    }

    #[inline]
    const fn is_callee_saved_xmm(self, x: XReg) -> bool {
        x < 16 && (self.spec().callee_saved_xmm_mask & (1u16 << x)) != 0
    }

    #[inline]
    const fn caller_saved_gprs(self) -> &'static [XReg] {
        self.spec().caller_saved_gprs
    }

    #[inline]
    const fn callee_saved_gprs(self) -> &'static [XReg] {
        self.spec().callee_saved_gprs
    }

    #[inline]
    const fn caller_saved_xmms(self) -> &'static [XReg] {
        self.spec().caller_saved_xmms
    }

    #[inline]
    const fn callee_saved_xmms(self) -> &'static [XReg] {
        self.spec().callee_saved_xmms
    }

    #[inline]
    const fn all_callee_saved_xmms(self) -> &'static [XReg] {
        self.spec().all_callee_saved_xmms
    }

    #[inline]
    const fn c_routine_arg_gprs(self) -> [XReg; 3] {
        self.spec().c_routine_arg_gprs
    }

    #[inline]
    pub(crate) const fn shadow_bytes(self) -> i32 {
        self.spec().shadow_bytes
    }

    /// `[rbp + incoming_stack_base + slot*8]` is the address of stacked incoming argument `slot`.
    #[inline]
    pub(crate) const fn incoming_stack_base(self) -> i32 {
        self.spec().incoming_stack_base
    }
}

/// Where one x86-64 argument is passed under `X64Abi`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum X64ArgLoc {
    Gpr(XReg),
    /// System V AMD64 `i128` passed in two consecutive GPRs `(lo, hi)`.
    GprPair(XReg, XReg),
    Xmm(XReg),
    /// 8-byte scalar passed at `stack_off` bytes into the stack argument area.
    Stack(u32),
    /// 16-byte `i128` passed at `stack_off` (16-byte aligned) in the stack argument area.
    StackPair(u32),
    /// System V AMD64 `byval(size, align)` aggregate copied directly into the outgoing stack arg area.
    SysVByval { stack_off: u32, size: u32 },
    /// Win64 `byval(size, align)` aggregate copied into the caller's frame, pointer passed in `reg`.
    Win64ByvalGpr { reg: XReg, size: u32, align: u8 },
    /// Win64 `byval(size, align)` aggregate copied into the caller's frame, pointer stored at `stack_off`.
    Win64ByvalStack { stack_off: u32, size: u32, align: u8 },
}

#[inline]
fn is_i128_ty(ty: Ty) -> bool {
    ty == Ty::I128
}

/// Assigns the ABI location for parameter `param_idx` (`param`), advancing the ABI cursors.
/// `stack_bytes` tracks the byte offset inside the stack argument area (above Win64's 32B shadow).
#[inline]
pub(crate) fn next_x64_arg(
    view: &View<'_>,
    abi: X64Abi,
    param_idx: usize,
    param: &ParamRec,
    gpr_idx: &mut usize,
    fp_idx: &mut usize,
    stack_bytes: &mut u32,
) -> X64ArgLoc {
    let ty = Ty(param.ty);
    let kind = ParamKind::from_byte(param.kind);
    let is_fp = is_fp_ty(ty).is_some() || ty == Ty::F128;
    let spec = abi.spec();
    match abi {
        X64Abi::SysV64 => {
            if kind == Some(ParamKind::Byval) {
                let (size, align_log2) = view.facts(param).map_or((0u32, 3u8), |f| (f.size, f.align.min(12)));
                let align = (1u32 << align_log2).max(8);
                *stack_bytes = align_u32(*stack_bytes, align).unwrap_or(u32::MAX);
                let off = *stack_bytes;
                *stack_bytes = stack_bytes.saturating_add(align_u32(size, 8).unwrap_or(u32::MAX));
                X64ArgLoc::SysVByval { stack_off: off, size }
            } else if is_i128_ty(ty) {
                if let Some(&[lo, hi, ..]) = spec.arg_gprs.get(*gpr_idx..) {
                    *gpr_idx += 2;
                    X64ArgLoc::GprPair(lo, hi)
                } else {
                    *stack_bytes = align_u32(*stack_bytes, 16).unwrap_or(u32::MAX);
                    let off = *stack_bytes;
                    *stack_bytes = stack_bytes.saturating_add(16);
                    X64ArgLoc::StackPair(off)
                }
            } else if is_fp {
                if let Some(&reg) = spec.arg_fps.get(*fp_idx) {
                    *fp_idx += 1;
                    X64ArgLoc::Xmm(reg)
                } else {
                    let size = if ty == Ty::F128 { 16 } else { 8 };
                    let off = align_u32(*stack_bytes, size).unwrap_or(u32::MAX);
                    *stack_bytes = off.saturating_add(size);
                    X64ArgLoc::Stack(off)
                }
            } else if let Some(&reg) = spec.arg_gprs.get(*gpr_idx) {
                *gpr_idx += 1;
                X64ArgLoc::Gpr(reg)
            } else {
                let off = *stack_bytes;
                *stack_bytes = stack_bytes.saturating_add(8);
                X64ArgLoc::Stack(off)
            }
        }
        X64Abi::Win64 => {
            if kind == Some(ParamKind::Byval) {
                let (size, align) = view.facts(param).map_or((0u32, 3u8), |f| (f.size, f.align.min(12)));
                if let Some(&reg) = spec.arg_gprs.get(param_idx) {
                    X64ArgLoc::Win64ByvalGpr { reg, size, align }
                } else {
                    let off = *stack_bytes;
                    *stack_bytes = stack_bytes.saturating_add(8);
                    X64ArgLoc::Win64ByvalStack { stack_off: off, size, align }
                }
            } else if let Some((&gpr, &xmm)) = spec.arg_gprs.get(param_idx).zip(spec.arg_fps.get(param_idx)) {
                // Positional slots 0..4: slot `i` uses GPR[i] OR XMM[i], NOT independent counters!
                if is_fp {
                    X64ArgLoc::Xmm(xmm)
                } else {
                    X64ArgLoc::Gpr(gpr)
                }
            } else {
                let off = *stack_bytes;
                *stack_bytes = stack_bytes.saturating_add(8);
                X64ArgLoc::Stack(off)
            }
        }
    }
}

/// Argument bank cursors after all named parameters, including sret and unused parameters.
fn x64_named_args(view: &View<'_>, sig: blaze_lir::func::Sig<'_>, abi: X64Abi) -> (usize, usize, u32) {
    let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
    for (idx, p) in sig.params.iter().enumerate() {
        let _ = next_x64_arg(view, abi, idx, p, &mut gi, &mut fi, &mut sb);
    }
    (gi, fi, sb)
}

/// Total stack argument bytes needed for a call/invoke instruction `inst` (including any
/// variadic arguments past `sig.params`).
fn x64_call_stacked_bytes(
    view: &View<'_>, inst: usize, sig: blaze_lir::func::Sig<'_>, abi: X64Abi,
) -> Result<u32, TierError> {
    let at = to_idx(at_u32(view.data, inst));
    let args_at = if matches!(view.op(inst), Op::Invoke | Op::InvokeIndirect) { at + 5 } else { at + 3 };
    let argc = to_idx(at_u32(view.extra, args_at - 1));
    let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
    for idx in 0..argc {
        let av = at_u32(view.extra, args_at + idx);
        let synth = ParamRec { facts: 0, ty: ty_at(view.tys, to_idx(av)).0, ext: 0, kind: 0 };
        // The LIR verifier only type-checks the named prefix. Do not send a
        // vector or compound through the scalar GPR path for a variadic tail.
        if idx >= sig.params.len() && !abi.accepts_value(Ty(synth.ty)) {
            return Err(TierError::Refused {
                tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 variadic argument type",
            });
        }
        let p = sig.params.get(idx).unwrap_or(&synth);
        let _ = next_x64_arg(view, abi, idx, p, &mut gi, &mut fi, &mut sb);
        // Variadic arguments extend the cursor beyond the checked signature.
        if sb > i32::MAX.cast_unsigned() {
            return Err(TierError::TooLarge { tier: TIER, what: "x86-64 outgoing stack arguments" });
        }
    }
    Ok(sb)
}

/// Total caller-local copy bytes needed for Win64 `ParamKind::Byval` arguments in `sig`.
fn x64_win64_byval_bytes(view: &View<'_>, sig: blaze_lir::func::Sig<'_>, abi: X64Abi) -> Result<u64, TierError> {
    if abi != X64Abi::Win64 {
        return Ok(0);
    }
    let mut cur = 0u64;
    for p in sig.params {
        if ParamKind::from_byte(p.kind) == Some(ParamKind::Byval) {
            if let Some(f) = view.facts(p) {
                let align = (1u64 << f.align.min(12)).max(16);
                cur = align_u64(cur, align)
                    .and_then(|at| at.checked_add(u64::from(f.size)))
                    .ok_or(FRAME_OVERFLOW)?;
            }
        }
    }
    Ok(cur)
}

/// Register-pair classification for 2-element compound types (`{T, i1}`, 2-value calls).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum X64PairKind {
    GprGpr,
    XmmXmm,
    Mixed,
}

#[inline]
fn classify_x64_pair(view: &View<'_>, ty: Ty) -> Option<X64PairKind> {
    if ty.compound_row().is_none() {
        return None;
    }
    let &[a, b] = view.members(ty) else { return None };
    let (t0, t1) = (Ty(a), Ty(b));
    if !is_supported_x64_scalar(t0) || t0 == Ty::NONE || !is_supported_x64_scalar(t1) || t1 == Ty::NONE {
        return None;
    }
    match (is_fp_ty(t0).is_some(), is_fp_ty(t1).is_some()) {
        (false, false) => Some(X64PairKind::GprGpr),
        (true, true) => Some(X64PairKind::XmmXmm),
        (true, false) | (false, true) => Some(X64PairKind::Mixed),
    }
}

/// Whether `ty` is a 128-bit overflow result pair `{ i128, iN }` (`N <= 64`, typically `i1`).
fn is_x64_wide_ovf_pair(view: &View<'_>, ty: Ty) -> bool {
    if ty.compound_row().is_none() {
        return false;
    }
    let &[a, b] = view.members(ty) else { return false };
    let (t0, t1) = (Ty(a), Ty(b));
    is_i128_ty(t0) && t1.is_scalar() && t1.is_int() && t1.bits(64) <= 64
}

/// Whether a bulk memory instruction lowers to an external C runtime call (`memcpy`/`memset`/`memmove`/`memcmp`).
#[inline]
fn x64_bulk_needs_call(view: &View<'_>, inst: usize) -> bool {
    let op = view.op(inst);
    let at = to_idx(at_u32(view.data, inst));
    let len_v = to_idx(at_u32(view.extra, at + 2));
    let clen = extract_const_u64(view, len_v);
    if matches!(op, Op::Memcpy | Op::Memset) {
        !clen.is_some_and(|n| n <= OPT_X64_BULK_INLINE_MOST)
    } else if op == Op::Memmove {
        !clen.is_some_and(|n| n <= OPT_X64_MEMMOVE_INLINE_MOST)
    } else {
        op == Op::Memcmp && !clen.is_some_and(|n| matches!(n, 0 | 1 | 2 | 4 | 8))
    }
}

#[inline]
fn i32_of<T>(n: T) -> i32
where
    i32: TryFrom<T>,
{
    i32::try_from(n).unwrap_or(i32::MAX)
}

#[inline]
fn patch_x64_delta(code: &mut [u8], at: usize, base: usize, target: usize) -> Result<(), TierError> {
    // Subtract before narrowing so the full negative range, including -2^31, is usable.
    let Ok(target) = isize::try_from(target) else {
        return Err(TierError::TooLarge { tier: TIER, what: "x86-64 branch target exceeds isize" });
    };
    let Ok(base) = isize::try_from(base) else {
        return Err(TierError::TooLarge { tier: TIER, what: "x86-64 branch base exceeds isize" });
    };
    let distance = target - base;
    let Ok(delta) = i32::try_from(distance) else {
        return Err(TierError::TooLarge { tier: TIER, what: "x86-64 relative displacement exceeds rel32" });
    };
    let slot = code.get_mut(at..).and_then(|tail| tail.get_mut(..4))
        .ok_or(TierError::Refused { tier: TIER, inst: None, what: "x86-64 displacement outside emitted code" })?;
    slot.copy_from_slice(&delta.to_le_bytes());
    Ok(())
}

#[inline]
fn spill_off(spill_base: i32, s: u32) -> i32 {
    spill_base.wrapping_add(i32_of(s).wrapping_mul(8))
}

#[inline]
fn at_loc(s: &[X64Loc], i: usize) -> X64Loc {
    s.get(i).copied().unwrap_or(X64Loc::None)
}

#[inline]
fn at_fusion(s: &[X64Fusion], i: usize) -> X64Fusion {
    s.get(i).copied().unwrap_or(X64Fusion::None)
}

#[inline]
fn ty_at(s: &[u16], i: usize) -> Ty {
    Ty(s.get(i).copied().unwrap_or(0))
}

#[inline]
fn inc_u32(s: &mut [u32], i: usize) {
    if let Some(slot) = s.get_mut(i) {
        *slot += 1;
    }
}

#[inline]
fn inc_sat_u32(s: &mut [u32], i: usize) {
    if let Some(slot) = s.get_mut(i) {
        *slot = slot.saturating_add(1);
    }
}

const X64_SKIP_EMIT: u8 = 1 << 0;
const X64_HAS_ANY_USE: u8 = 1 << 1;
const X64_RESULT_IN_CF: u8 = 1 << 2;

soa! {
    unmanaged
    /// Per-instruction x86-64 ISel, fusion, and register-allocation state in a single slab.
    #[derive(Clone, Copy)]
    struct X64InstRow, X64InstTable, X64InstRef {
        inst_block: u32 => inst_block / inst_block_mut,
        use_count: u32 => use_count / use_count_mut,
        const_u64: Option<u64> => const_u64 / const_u64_mut,
        fusion: X64Fusion => fusion / fusion_mut,
        flags: u8 => flags / flags_mut,
        slot_folded: u32 => slot_folded / slot_folded_mut,
        imm_uses: u32 => imm_uses / imm_uses_mut,
        last_use: usize => last_use / last_use_mut,
        use_weight: u32 => use_weight / use_weight_mut,
        loc_of: X64Loc => loc_of / loc_of_mut,
        hint: u8 => hint / hint_mut,
        phi_partner: u32 => phi_partner / phi_partner_mut,
    }
}

soa! {
    unmanaged
    /// Per-block x86-64 loop-depth, header-alignment, and emitted byte-offset state in a single slab.
    #[derive(Clone, Copy)]
    struct X64BlockRow, X64BlockTable, X64BlockRef {
        depth: u32 => depth / depth_mut,
        is_loop_header: bool => is_loop_header / is_loop_header_mut,
        byte_off: usize => byte_off / byte_off_mut,
    }
}

#[inline]
pub(crate) fn patch_rel32(code: &mut [u8], disp_at: usize, target_off: usize) -> Result<(), TierError> {
    let base = disp_at.checked_add(4).ok_or(TierError::TooLarge {
        tier: TIER, what: "x86-64 branch displacement offset",
    })?;
    patch_x64_delta(code, disp_at, base, target_off)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VecW {
    W128,
    W256,
    W512,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum X64Loc {
    None,
    Gpr(XReg),
    Xmm(XReg),
    GprSpill(u32),
    XmmSpill(u32),
    VecSpill(u32),
    Vec256Spill(u32),
    Vec512Spill(u32),
    GprPair(XReg, XReg),
    XmmPair(XReg, XReg),
    PairSpill(u32, u32),
    /// An `asm!` block's two or more outputs: contiguous spill slots `s..s + n`.
    AsmSpill(u32),
    /// A `{ i128, iN }` wide overflow result: 3 contiguous spill slots (`lo`, `hi`, `overflow`).
    WideOvfSpill(u32),
}

impl X64Loc {
    fn vec_spill(self) -> Option<(u32, VecW)> {
        match self {
            Self::VecSpill(s) => Some((s, VecW::W128)),
            Self::Vec256Spill(s) => Some((s, VecW::W256)),
            Self::Vec512Spill(s) => Some((s, VecW::W512)),
            Self::None | Self::Gpr(_) | Self::Xmm(_) | Self::GprSpill(_) | Self::XmmSpill(_)
            | Self::GprPair(..) | Self::XmmPair(..) | Self::PairSpill(..)
            | Self::AsmSpill(_) | Self::WideOvfSpill(_) => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum X64Fusion {
    None,
    /// Fused UD2 and source placeholder, indexed before RPO and hot/cold layout.
    Unreachable { ordinal: u32 },
    /// `add(a, shl(b, k))` (`k in 1..=3`) -> `lea rd, [a + b*(1<<k)]`.
    LeaAddScale { a: u32, b: u32, scale_log2: u8, imm_inst: u32 },
    /// `load`/`store` on `slot_addr(s)` -> `[rsp + off]`.
    MemRspOff { off: i32 },
    /// `load`/`store` on `add`/`ptr_add(base, imm32)` -> `[base + off]`.
    MemBaseOff { base: u32, off: i32, imm_inst: u32 },
    /// `load`/`store` on `add`/`ptr_add(base, shl(idx, log2(size)))` -> `[base + idx*size]`.
    MemSib { base: u32, idx: u32, scale_log2: u8, shift_imm: u32 },
    /// `br(icmp(cond, a, b))` -> `cmp`/`test` + `jcc`.
    CmpBr { cond: IntCond, a: u32, b: u32, op_ty: Ty },
    /// The preceding call is the only producer, and the branch is its only use.
    CarryBr,
    /// `br(icmp(eq/ne, and(x, imm32), 0))` -> `test r, imm32` + `jz/jnz`.
    TestImmBr { val: u32, mask_imm: u32, zero_inst: u32, w64: bool, on_nonzero: bool },
    /// `select(icmp(cond, a, b), t, f)` -> `cmp` + `cmovcc`.
    CmpSelect { cond: IntCond, a: u32, b: u32, op_ty: Ty },
    /// Contractible `fadd(acc, fmul(a, b))` -> FMA3 `vfmadd231{sd,ss,pd,ps}` / `vfmadd213`!
    Fma { a: u32, b: u32, acc: u32 },
}

#[derive(Clone, Copy)]
struct ActiveX64 {
    end: usize,
    reg: XReg,
    inst: usize,
    weight: u32,
}

/// One width class. Trees cover 1, 2, 4, ... blocks in allocation order, so
/// growth never rebuilds an old tree. Check O(log S) roots and descend once.
struct SpillSlotPool<'a, const WIDTH: u32> {
    trees: ScratchVecGuard<'a, SpillTree<'a>>,
}

struct SpillTree<'a> {
    bases: ScratchVecGuard<'a, u32>,
    min_until: ScratchVecGuard<'a, usize>,
}

impl<'a, const WIDTH: u32> SpillSlotPool<'a, WIDTH> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { trees: guard_scratch(cap::Vec::new(), alloc) }
    }

    fn claim(&mut self, num_spills: &mut u32, start: usize, end: usize) -> u32 {
        // Belady can spill a victim whose definition precedes the current
        // instruction. Only an end strictly before that definition is free.
        let alloc = self.trees.allocator();
        let mut claim_in = |tree: &mut SpillTree<'a>, span: usize| -> u32 {
            let leaf: usize = with alloc = alloc { tree.claim_leaf(span, start, end) };
            if let Some(&base) = tree.bases.as_slice().get(leaf) {
                return base;
            }
            let base: u32 = *num_spills;
            with alloc = alloc { tree.bases.0.push(base); }
            *num_spills += WIDTH;
            base
        };
        let mut span: usize = 1;
        for tree in self.trees.as_mut_slice() {
            if tree.min_until.as_slice().first().is_some_and(|&min| min < start) || tree.bases.len() < span {
                return claim_in(tree, span);
            }
            span *= 2;
        }
        let mut tree: SpillTree<'a> = SpillTree {
            bases: with alloc = alloc { scratch_vec(cap::Vec::with_capacity(span)) },
            min_until: with alloc = alloc { scratch_vec(cap::Vec::with_capacity(2 * span - 1)) },
        };
        let base: u32 = claim_in(&mut tree, span);
        with alloc = alloc { self.trees.0.push(tree); }
        base
    }
}

impl SpillTree<'_> {
    /// Preorder makes every partially filled tree a contiguous prefix. The
    /// left half occupies span - 1 nodes, including its internal minima.
    fn claim_leaf(&mut self, mut span: usize, start: usize, end: usize) -> usize using alloc: Alloc<'_> {
        // One level per bit of the u32 spill-slot address space.
        let mut path: [(usize, usize, usize); 32] = [(0, 0, 0); 32];
        let mut depth: usize = 0;
        let mut node: usize = 0;
        let mut first: usize = 0;
        loop {
            if node == self.min_until.len() {
                self.min_until.0.push(end);
            }
            if span == 1 {
                set_at(self.min_until.as_mut_slice(), node, end);
                break;
            }
            let left: usize = node + 1;
            let right: usize = node + span;
            set_at(&mut path, depth, (node, left, right));
            depth += 1;
            span /= 2;
            if self.bases.len() < first + span || at_usize(self.min_until.as_slice(), left) < start {
                node = left;
            } else {
                first += span;
                node = right;
            }
        }
        for &(parent, left, right) in path.iter().take(depth).rev() {
            let left_min: usize = at_usize(self.min_until.as_slice(), left);
            let right_min: usize = self.min_until.as_slice().get(right).copied().unwrap_or(usize::MAX);
            set_at(self.min_until.as_mut_slice(), parent, left_min.min(right_min));
        }
        first
    }
}

fn pick_x64_pair(mut used: [bool; 16], pick: impl Fn(&[bool; 16]) -> Option<XReg>) -> Option<(XReg, XReg)> {
    let lo = pick(&used)?;
    set_at(&mut used, to_idx(lo), true);
    Some((lo, pick(&used)?))
}

fn expire_x64(active: &mut BrandedVec<'_, ActiveX64>, used: &mut [bool; 16], inst: usize) {
    let mut i = 0;
    while let Some(&a) = active.get(i) {
        if a.end < inst {
            set_at(used, to_idx(a.reg), false);
            active.remove_swap(i);
        } else {
            i += 1;
        }
    }
}

/// Search in ABI order. Across calls even a caller-save of the current
/// function that survives the callee ABI is eligible only via a hint.
fn pick_x64_reg(
    used: &[bool; 16],
    caller: &[XReg],
    callee: &[XReg],
    crosses_call: bool,
    survives: impl Fn(XReg) -> bool,
) -> Option<XReg> {
    if crosses_call {
        callee.iter().copied().find(|&r| !at_bool(used, to_idx(r)) && survives(r))
    } else {
        caller.iter().chain(callee.iter()).copied().find(|&r| !at_bool(used, to_idx(r)))
    }
}

#[derive(Clone, Copy)]
struct Rel32Patch {
    disp_at: usize,
    target_block: u32,
}

#[derive(Clone, Copy)]
struct JumpTablePatch {
    entry_at: usize,
    table_base: usize,
    target_block: u32,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<JumpTablePatch>() == 24);

#[inline]
pub(crate) fn cc_of(c: IntCond) -> Cc {
    match c {
        IntCond::Eq => Cc::E,
        IntCond::Ne => Cc::Ne,
        IntCond::Ult => Cc::B,
        IntCond::Ule => Cc::Be,
        IntCond::Ugt => Cc::A,
        IntCond::Uge => Cc::Ae,
        IntCond::Slt => Cc::L,
        IntCond::Sle => Cc::Le,
        IntCond::Sgt => Cc::G,
        IntCond::Sge => Cc::Ge,
    }
}

#[inline]
fn is_supported_x64_scalar(ty: Ty) -> bool {
    ty == Ty::NONE || (ty.is_scalar() && (ty.is_ptr() || is_fp_ty(ty).is_some() || (ty.is_int() && ty.bits(64) <= 64)))
}

#[inline]
pub(crate) fn mem_bytes_of(ty: Ty) -> Option<(u8, bool)> {
    if let Some(double) = is_fp_ty(ty) {
        return Some((if double { 8 } else { 4 }, true));
    }
    if ty.is_ptr() {
        return Some((8, false));
    }
    if ty.is_scalar() && ty.is_int() {
        let b = match ty.bits(64) {
            1 | 8 => 1,
            16 => 2,
            32 => 4,
            64 => 8,
            _ => return None,
        };
        return Some((b, false));
    }
    None
}

/// Atomic i1 uses one byte, with padding ignored on reads and cleared on writes.
fn atomic_bytes(ty: Ty) -> Option<u8> {
    let (bytes, fp) = mem_bytes_of(ty)?;
    (!fp).then_some(bytes)
}

/// PtrAdd interprets the low bits at the offset's own signed width, including i1.
#[inline]
fn x64_displacement(view: &View<'_>, constants: &[Option<u64>], offset: usize) -> Option<i32> {
    let value = at_opt(constants, offset)?;
    i32::try_from(sign_extend_u64(value, ty_at(view.tys, offset).bits(64))).ok()
}

#[inline]
pub(crate) fn extract_const_u64(view: &View<'_>, inst: usize) -> Option<u64> {
    let op = view.op(inst);
    let ty = ty_at(view.tys, inst);
    if !(ty.is_scalar() && ty.is_int()) {
        return None;
    }
    let bits = ty.bits(64);
    if bits > 64 {
        return None;
    }
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    if op == Op::Iconst {
        let w = at_u32(view.data, inst);
        let v = if bits <= 32 { u64::from(w) } else { i64::from(w.cast_signed()).cast_unsigned() };
        Some(v & mask)
    } else if op == Op::IconstWide {
        let at = to_idx(at_u32(view.data, inst));
        let lo = u64::from(at_u32(view.extra, at));
        let hi = if ty.const_words() >= 2 { u64::from(at_u32(view.extra, at + 1)) } else { 0 };
        Some((lo | (hi << 32)) & mask)
    } else {
        None
    }
}

fn check_x64_sig(view: &View<'_>, sig_id: SigId, inst: Option<u32>) -> Result<X64Abi, TierError> {
    let Some(rec) = view.sigs.get(sig_id.index()) else {
        return Err(TierError::Refused { tier: TIER, inst, what: "missing signature" });
    };
    let sig = view.sig(sig_id);
    let abi = X64Abi::of_signature(sig).ok_or(TierError::Refused {
        tier: TIER, inst, what: "unsupported x86-64 calling convention",
    })?;
    if abi != X64Abi::SysV64 && rec.bits & blaze_lir::func::SigRec::VARIADIC != 0 {
        return Err(TierError::Refused { tier: TIER, inst, what: "variadic Win64 signature" });
    }
    let (mut gi, mut fi, mut stack) = (0usize, 0usize, 0u32);
    for (idx, p) in sig.params.iter().enumerate() {
        let kind = ParamKind::from_byte(p.kind);
        let ty = Ty(p.ty);
        match kind {
            Some(ParamKind::Value) => {
                if !abi.accepts_value(ty) {
                    return Err(TierError::Refused { tier: TIER, inst, what: "unsupported x86-64 param type" });
                }
            }
            Some(ParamKind::Sret) => {
                if ty != Ty::PTR || idx != 0 || !sig.rets.is_empty() {
                    return Err(TierError::Refused { tier: TIER, inst, what: "invalid x86-64 sret parameter" });
                }
            }
            Some(ParamKind::Byval) => {
                if ty != Ty::PTR {
                    return Err(TierError::Refused { tier: TIER, inst, what: "non-ptr x86-64 byval parameter" });
                }
                let Some(facts) = view.facts(p) else {
                    return Err(TierError::Refused { tier: TIER, inst, what: "x86-64 byval without size/align" });
                };
                if facts.align > 4 {
                    return Err(TierError::Refused { tier: TIER, inst, what: "x86-64 byval needs stack realignment above 16 bytes" });
                }
                if facts.size > (1 << 20) {
                    return Err(TierError::Refused { tier: TIER, inst, what: "oversized x86-64 byval parameter" });
                }
            }
            None => {
                return Err(TierError::Refused { tier: TIER, inst, what: "unknown x86-64 param kind" });
            }
        }
        // Check each step before the next argument rounds the cursor up again.
        let _ = next_x64_arg(view, abi, idx, p, &mut gi, &mut fi, &mut stack);
        if stack > (i32::MAX - abi.incoming_stack_base()).cast_unsigned() {
            return Err(TierError::TooLarge { tier: TIER, what: "x86-64 stack argument displacement" });
        }
    }
    let max_rets = match abi {
        X64Abi::SysV64 => 2,
        X64Abi::Win64 => 1,
    };
    if sig.rets.len() > max_rets {
        return Err(TierError::Refused { tier: TIER, inst, what: "too many x86-64 return values" });
    }
    for r in sig.rets {
        let ty = Ty(r.ty);
        let ok_ret = ParamKind::from_byte(r.kind) == Some(ParamKind::Value)
            && abi.accepts_value(ty)
            && (sig.rets.len() == 1 || is_supported_x64_scalar(ty));
        if !ok_ret {
            return Err(TierError::Refused { tier: TIER, inst, what: "unsupported x86-64 return type" });
        }
    }
    Ok(abi)
}

/// What an invoke's row does when its unwind block is of `kind`.
fn landing_action(kind: BlockKind) -> Result<blaze_code::unwind::Action, TierError> {
    match kind {
        BlockKind::Cleanup => Ok(blaze_code::unwind::Action::Cleanup),
        BlockKind::Catch => Ok(blaze_code::unwind::Action::Catch),
        BlockKind::Terminate => Ok(blaze_code::unwind::Action::Terminate),
        BlockKind::Normal | BlockKind::Cold => Err(TierError::Refused {
            tier: TIER,
            inst: None,
            what: "x86-64 invoke unwinding to a block that is not a landing block",
        }),
    }
}

/// Narrow vectors occupy the low bytes of an XMM. Memory accesses must
/// respect the logical width even when spills use the full register.
fn small_vec_ty(ty: Ty) -> Option<(u32, bool)> {
    if ty.form() != blaze_lir::ty::Form::Vector || !matches!(ty.bits(64), 8 | 16 | 32 | 64) {
        return None;
    }
    let bits = ty.elem().bits(64);
    if !(ty.elem().is_int() && matches!(bits, 8 | 16 | 32 | 64)
        || ty.elem().is_float() && matches!(bits, 32 | 64))
    {
        return None;
    }
    Some(((bits / 8).trailing_zeros(), ty.elem().is_float()))
}

/// Mask value `v`'s lane width in bits and its register's width: a mask comes only from a
/// vector `icmp` (`check_x64_subset`), each lane all ones or zero as wide as the compared
/// vector's lane.
fn x64_mask_lanes(view: &View<'_>, v: usize, has_avx2: bool, has_avx512: bool) -> Option<(u32, VecW)> {
    if view.op(v) != Op::Icmp {
        return None;
    }
    let compared = ty_at(view.tys, to_idx(at_u32(view.extra, to_idx(at_u32(view.data, v)) + 1)));
    let (vsize, _, vw) = is_x64_vec_ty(compared, has_avx2, has_avx512)?;
    Some((8 << vsize, vw))
}

/// The low half of an XMM can travel between blocks, but arithmetic on the
/// register's unused upper half is not generally an operation on the low half.
fn small_vec_unbuilt(view: &View<'_>, inst: usize, ty: Ty) -> bool {
    let op = view.op(inst);
    if small_vec_ty(ty).is_some()
        && !matches!(op, Op::Param | Op::Load | Op::Shuffle | Op::Uninit | Op::Freeze | Op::Insert)
    {
        return true;
    }
    if matches!(
        op,
        Op::Store | Op::Shuffle | Op::Extract | Op::Insert | Op::Freeze | Op::Zext | Op::Sext
            | Op::ReduceAdd | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
            | Op::ReduceUmax | Op::ReduceUmin | Op::ReduceSmax | Op::ReduceSmin
            | Op::Jump | Op::Br | Op::Switch
    ) {
        return false;
    }
    let mut takes = false;
    view.each_value(inst, |v| takes |= small_vec_ty(ty_at(view.tys, to_idx(v))).is_some());
    takes
}

/// Shapes with a complete Uninit/Insert/Extract round trip.
pub(super) fn x64_packable(ty: Ty, has_avx2: bool, has_avx512: bool) -> bool {
    is_x64_vec_ty(ty, has_avx2, has_avx512)
        .is_some_and(|(size, fp, width)| width != VecW::W512 || (has_avx2 && !fp && size >= 2))
}

#[inline]
fn is_x64_vec_ty(ty: Ty, has_avx2: bool, has_avx512: bool) -> Option<(u32, bool, VecW)> {
    if let Some((vsize, vfp)) = is_vec128_ty(ty).or(small_vec_ty(ty)) {
        return Some((vsize, vfp, VecW::W128));
    }
    if has_avx2 {
        if let Some((vsize, vfp)) = is_vec256_ty(ty) {
            return Some((vsize, vfp, VecW::W256));
        }
    }
    if has_avx512 {
        if let Some((vsize, vfp)) = is_vec512_ty(ty) {
            return Some((vsize, vfp, VecW::W512));
        }
    }
    None
}

/// LIR indices count elements, whereas PSHUFD selects four intact dwords.
/// Resolve the operand per element so even a dword split across two references
/// to the same SSA value can match.
pub(super) fn single_source_pshufd(ty: Ty, lhs: u32, rhs: u32, mask: &[u32]) -> Option<(u32, u8)> {
    let (shift, _) = is_vec128_ty(ty)?;
    let n = ty.lanes();
    if mask.len() != to_idx(n) {
        return None;
    }
    let src = if *mask.first()? < n { lhs } else { rhs };
    let mut imm = 0u8;
    let mut next = 0;
    for (i, &k) in (0u32..).zip(mask) {
        if k >= 2 * n || (if k < n { lhs } else { rhs }) != src {
            return None;
        }
        let base = (k & (n - 1)) << shift;
        let out = i << shift;
        if out & 3 == 0 {
            if base & 3 != 0 {
                return None;
            }
            let dword = u8_of(base / 4);
            imm |= dword << (out / 2);
            if shift == 3 {
                // A 64-bit element contributes two consecutive dwords.
                imm |= (dword + 1) << (out / 2 + 2);
            }
        } else if base != next {
            return None;
        }
        next = base + (1 << shift);
    }
    Some((src, imm))
}

/// AVX2 `vpmov[sz]x*` opcode (`0x20..=0x25` signed, `0x30..=0x35` unsigned) for widening an
/// `xmm`-sized integer vector (`64`- or `128`-bit) into a `128`- or `256`-bit integer vector with
/// the same lane count.
#[inline]
fn x64_vec_int_ext_opc(signed: bool, src_ty: Ty, dst_ty: Ty, has_avx2: bool, has_avx512: bool) -> Option<u8> {
    if !has_avx2 {
        return None;
    }
    let (sv, sfp, sw) = is_x64_vec_ty(src_ty, has_avx2, has_avx512)?;
    let (dv, dfp, dw) = is_x64_vec_ty(dst_ty, has_avx2, has_avx512)?;
    if sfp || dfp || sw != VecW::W128 || dw == VecW::W512 || src_ty.lanes() != dst_ty.lanes() {
        return None;
    }
    let base: u8 = match (sv, dv) {
        (0, 1) => 0x20, // bw
        (0, 2) => 0x21, // bd
        (0, 3) => 0x22, // bq
        (1, 2) => 0x23, // wd
        (1, 3) => 0x24, // wq
        (2, 3) => 0x25, // dq
        _ => return None,
    };
    Some(if signed { base } else { base + 0x10 })
}

/// Whether `Op::Trunc` narrows a 256-bit integer vector to a 128-bit integer vector with the same
/// lane count under AVX2 (`v4i64 -> v4i32`, `v8i32 -> v8i16`, `v16i16 -> v16i8`).
#[inline]
fn x64_vec_int_trunc_ok(src_ty: Ty, dst_ty: Ty, has_avx2: bool, has_avx512: bool) -> bool {
    if !has_avx2 || small_vec_ty(dst_ty).is_some() {
        return false;
    }
    let Some((sv, false, VecW::W256)) = is_x64_vec_ty(src_ty, has_avx2, has_avx512) else {
        return false;
    };
    let Some((dv, false, VecW::W128)) = is_x64_vec_ty(dst_ty, has_avx2, has_avx512) else {
        return false;
    };
    dv < sv && src_ty.lanes() == dst_ty.lanes()
}

// Lane order is byte, word, dword, qword. Min/max ends at dword.
// Each min/max entry selects the 0F38 map (true) or 0F (false), then the opcode.
const PACKED_ADD: [u8; 4] = [0xfc, 0xfd, 0xfe, 0xd4];
const PACKED_SUB: [u8; 4] = [0xf8, 0xf9, 0xfa, 0xfb];
const PACKED_UMIN: [(bool, u8); 3] = [(false, 0xda), (true, 0x3a), (true, 0x3b)];
const PACKED_UMAX: [(bool, u8); 3] = [(false, 0xde), (true, 0x3e), (true, 0x3f)];
const PACKED_SMIN: [(bool, u8); 3] = [(true, 0x38), (false, 0xea), (true, 0x39)];
const PACKED_SMAX: [(bool, u8); 3] = [(true, 0x3c), (false, 0xee), (true, 0x3d)];

/// Single source of truth for integer vector reduction opcode selection (`ReduceAdd`, `ReduceAnd`,
/// `ReduceOr`, `ReduceXor`, `ReduceUmax`, `ReduceUmin`, `ReduceSmax`, `ReduceSmin`).
/// Returns `Some((is_0f38, opcode))` when supported for `(op, vsize, vw, has_avx2)`.
#[inline]
fn x64_reduce_int_opc(op: Op, vsize: u32, vw: VecW, has_avx2: bool) -> Option<(bool, u8)> {
    let minmax = |opcodes: [(bool, u8); 3]| {
        let &(extended, opcode) = opcodes.get(to_idx(vsize))?;
        (vw != VecW::W512 && (!extended || has_avx2)).then_some((extended, opcode))
    };
    match op {
        Op::ReduceAdd => {
            if vw == VecW::W512 && vsize < 2 {
                return None;
            }
            Some((false, *PACKED_ADD.get(to_idx(vsize.min(3)))?))
        }
        Op::ReduceXor => (vw != VecW::W512 || vsize >= 2).then_some((false, 0xef)),
        Op::ReduceOr => (vw != VecW::W512 || vsize >= 2).then_some((false, 0xeb)),
        Op::ReduceAnd => (vw != VecW::W512 || vsize >= 2).then_some((false, 0xdb)),
        Op::ReduceUmin => minmax(PACKED_UMIN),
        Op::ReduceUmax => minmax(PACKED_UMAX),
        Op::ReduceSmin => minmax(PACKED_SMIN),
        Op::ReduceSmax => minmax(PACKED_SMAX),
        Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
        | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
        | Op::Cancelled | Op::GpuDiscard | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm
        | Op::TlsAddr | Op::Frem | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset
        | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
        | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::GpuBarrier | Op::Udiv
        | Op::Sdiv | Op::Urem | Op::Srem | Op::DynAlloca | Op::StackRestore | Op::Param | Op::Iconst
        | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit | Op::Add
        | Op::Sub | Op::Mul | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
        | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
        | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
        | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select
        | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
        | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::FminNum
        | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt
        | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
        | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed
        | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead
        | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceMul
        | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::Project
        | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::AddrSpaceCast | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::StackSave => None,
    }
}

/// Shared by selection and legalization, including candidate register-sized views.
pub(super) fn x64_inst_vec_supported(
    view: &View<'_>,
    inst: usize,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
) -> bool {
    let ty = ty_at(view.tys, inst);
    let op = view.op(inst);
    if let blaze_lir::LegalOp::Conversion(conversion) = op.legal_op() {
        use blaze_lir::ConversionOp;
        let src = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
        if !src.is_vector() && !ty.is_vector() {
            return ConversionPlan::plan(conversion, src, ty).is_ok();
        }
        match conversion {
            ConversionOp::Fpext | ConversionOp::Fptrunc | ConversionOp::FptoUi
            | ConversionOp::FptoSi | ConversionOp::UitoFp | ConversionOp::SitoFp => {
                return X64VecConvPlan::plan_op(op, src, ty, view.flags(inst), has_avx2).is_some();
            }
            ConversionOp::Sext | ConversionOp::Zext | ConversionOp::Trunc | ConversionOp::Bitcast => {}
        }
    }
    if small_vec_unbuilt(view, inst, ty) {
        return false;
    }
    if is_vec_mask_ty(ty).is_some() {
        if op != Op::Icmp {
            return false;
        }
        let at = to_idx(at_u32(view.data, inst));
        let a_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
        return is_x64_vec_ty(a_ty, has_avx2, has_avx512)
            .is_some_and(|(vsize, vfp, vw)| !vfp && vw != VecW::W512 && (has_avx2 || vsize < 3));
    }
    let vec = is_x64_vec_ty(ty, has_avx2, has_avx512);
    // Comparisons materialize full-width lanes from their inputs, despite the logical i1 type.
    let mask_matches = |src, width| {
        x64_mask_lanes(view, src, has_avx2, has_avx512) == Some((ty.elem().bits(64), width))
    };
    if ty.is_vector() && vec.is_none() {
        return false;
    }
    if let Some((size, fp, VecW::W512)) = vec {
        if fp || size < 2 {
            return false;
        }
        if op != Op::Insert {
            return matches!(
                op,
                Op::Param
                    | Op::Load
                    | Op::Uninit
                    | Op::Freeze
                    | Op::Add
                    | Op::Sub
                    | Op::And
                    | Op::Or
                    | Op::Xor
                    | Op::Shl
                    | Op::Lshr
                    | Op::Ashr
                    | Op::Splat
            ) && (op != Op::Splat || extract_const_u64(view, to_idx(at_u32(view.data, inst))) == Some(0));
        }
    }
    match op {
        Op::Param | Op::Load | Op::Uninit | Op::Freeze => true,
        Op::Store => {
            let at = to_idx(at_u32(view.data, inst));
            let stored = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
            mem_bytes_of(stored).is_some()
                || is_i128_ty(stored)
                || stored == Ty::F128
                || is_x64_vec_ty(stored, has_avx2, has_avx512).is_some()
        }
        Op::Splat => vec.is_some(),
        Op::Bitcast => {
            let src = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
            match vec {
                None => !src.is_vector(),
                Some((_, _, vw)) => is_x64_vec_ty(src, has_avx2, has_avx512).is_some_and(|(_, _, from)| from == vw),
            }
        }
        Op::Zext | Op::Sext => {
            let src = to_idx(at_u32(view.data, inst));
            vec.map_or(true, |(_, fp, width)| {
                !fp && (mask_matches(src, width)
                    || x64_vec_int_ext_opc(op == Op::Sext, ty_at(view.tys, src), ty, has_avx2, has_avx512).is_some())
            })
        }
        Op::Trunc => {
            let src = to_idx(at_u32(view.data, inst));
            vec.map_or(true, |(_, fp, _)| !fp && x64_vec_int_trunc_ok(ty_at(view.tys, src), ty, has_avx2, has_avx512))
        }
        Op::Shuffle => {
            let a = view.operands(inst).value();
            vec.is_some()
                && is_x64_vec_ty(ty_at(view.tys, to_idx(a.0)), has_avx2, has_avx512).is_some_and(|(_, _, aw)| aw != VecW::W512)
        }
        Op::Insert => {
            let at = to_idx(at_u32(view.data, inst));
            let vec_ty_in = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
            let val_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
            x64_packable(ty, has_avx2, has_avx512)
                && vec_ty_in == ty
                && at_u32(view.extra, at + 2) < ty.lanes()
                && val_ty == ty.lane()
        }
        Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Not | Op::Neg => {
            vec.map_or(true, |(_, fp, _)| !fp)
        }
        Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => vec.map_or(true, |(size, fp, _)| {
            !fp && (size <= 1 || (has_avx2 && size == 2 && matches!(op, Op::UaddSat | Op::UsubSat)))
        }),
        Op::Mul => vec.map_or(true, |(size, fp, _)| !fp && (size == 1 || (has_avx2 && size == 2))),
        Op::Smin | Op::Smax | Op::Umin | Op::Umax => vec.map_or(true, |(size, fp, _)| !fp && has_avx2 && size <= 2),
        Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Sqrt | Op::Fneg | Op::Fabs | Op::Fmuladd => {
            vec.map_or(true, |(_, fp, _)| fp)
        }
        Op::Fma => vec.map_or(true, |(_, fp, _)| fp && has_fma),
        Op::Select => vec.map_or(true, |(_, _, width)| mask_matches(to_idx(view.operands(inst).value().0), width)),
        Op::TargetIntrinsic => {
            if vec.is_none() {
                return true;
            }
            let at = to_idx(at_u32(view.data, inst));
            let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
            let argc = to_idx(at_u32(view.extra, at + 1));
            if (name == b"llvm.x86.ssse3.pshuf.b.128" || (has_avx2 && name == b"blaze.neon.tbl16")) && argc == 2 {
                is_vec128_ty(ty) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
            } else if has_avx2 && name == b"llvm.x86.avx2.pshuf.b" && argc == 2 {
                is_vec256_ty(ty) == Some((0, false))
                    && is_vec256_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((0, false))
                    && is_vec256_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
            } else if has_avx2 && (name == b"blaze.neon.sdot" || name == b"blaze.neon.udot") && argc == 3 {
                is_vec128_ty(ty) == Some((2, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((2, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 4)))) == Some((0, false))
            } else {
                false
            }
        }
        Op::Bitmask => x64_mask_lanes(view, to_idx(at_u32(view.data, inst)), has_avx2, has_avx512)
            .is_some_and(|(bits, vw)| matches!(bits, 8 | 32 | 64) || (bits == 16 && vw == VecW::W128)),
        Op::ReduceAdd
        | Op::ReduceAnd
        | Op::ReduceOr
        | Op::ReduceXor
        | Op::ReduceUmax
        | Op::ReduceUmin
        | Op::ReduceSmax
        | Op::ReduceSmin => {
            let src_v = to_idx(at_u32(view.data, inst));
            let src = ty_at(view.tys, src_v);
            src.bits(64) >= 64 && is_x64_vec_ty(src, has_avx2, has_avx512)
                .is_some_and(|(vsize, vfp, vw)| !vfp && x64_reduce_int_opc(op, vsize, vw, has_avx2).is_some())
        }
        Op::ReduceFadd => {
            let src_v = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1));
            Flags(at_u8(view.flags, inst)).contains(Flags::REASSOC)
                && is_x64_vec_ty(ty_at(view.tys, src_v), has_avx2, has_avx512)
                    .is_some_and(|(_, vfp, vw)| vfp && vw != VecW::W512)
        }
        Op::ReduceMul | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax => false,
        Op::Extract => {
            let at = to_idx(at_u32(view.data, inst));
            let src = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
            let lane = at_u32(view.extra, at + 1);
            x64_packable(src, has_avx2, has_avx512) && lane < src.lanes() && ty == src.lane()
        }
        Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Vconst | Op::Swizzle => false,
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Null | Op::Udiv | Op::Sdiv
        | Op::Urem | Op::Srem | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
        | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Fpext
        | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Frem | Op::FminNum
        | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Floor | Op::Ceil | Op::Ftrunc
        | Op::Nearest | Op::Fround | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
        | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Call
        | Op::CallIndirect | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
        | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap
        | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca
        | Op::StackSave | Op::StackRestore => vec.is_none(),
    }
}

/// Opcode admission before type, ABI and feature checks. I128 and SysV128 also
/// admit i128 results, the latter only under the System V ABI.
#[derive(Clone, Copy, PartialEq, Eq)]
enum X64Support {
    Unsupported,
    Regular,
    I128,
    SysV128,
}

/// Classify support and side effects together so every new opcode must decide
/// both. Side effects require emission even with no allocated destination.
#[inline]
fn x64_op_properties(op: Op) -> (X64Support, bool) {
    use X64Support::{I128, Regular, SysV128, Unsupported};
    use blaze_lir::{ConversionOp as C, LegalOp as L, NonCpuOp as N};
    match op.legal_op() {
        L::Jump | L::Br | L::Switch | L::Return | L::Unreachable | L::Trap | L::Resume
        | L::TargetIntrinsic | L::Asm | L::TlsAddr | L::Frem | L::Store | L::Memcpy | L::Memmove
        | L::Memset | L::Memcmp | L::AtomicLoad | L::AtomicStore | L::AtomicRmw | L::Cmpxchg
        | L::Fence | L::DynAlloca | L::StackRestore => (Regular, true),
        L::Invoke | L::InvokeIndirect | L::TailCall | L::TailCallIndirect | L::Call
        | L::CallIndirect | L::Load => (I128, true),
        L::AsmBr | L::NonCpu(N::Suspend | N::Cancelled | N::GpuDiscard | N::MaskedLoad
            | N::MaskedStore | N::Gather | N::Scatter | N::GpuBarrier) => (Unsupported, true),
        L::Udiv | L::Sdiv | L::Urem | L::Srem => (SysV128, true),
        L::Param | L::Iconst | L::IconstWide | L::Uninit | L::Add | L::Sub | L::Mul | L::Neg
        | L::And | L::Or | L::Xor | L::Not | L::Shl | L::Lshr | L::Ashr | L::Rotl | L::Rotr
        | L::UaddSat | L::SaddSat | L::UsubSat | L::SsubSat | L::Umin | L::Umax | L::Smin
        | L::Smax | L::Clz | L::Ctz | L::Popcnt | L::Bswap | L::Bitrev | L::Select
        | L::Conversion(C::Zext | C::Sext | C::Bitcast)
        | L::Freeze | L::Project => (I128, false),
        L::Fconst | L::FconstWide | L::Null | L::Umulhi | L::Smulhi | L::UaddOverflow
        | L::SaddOverflow | L::UsubOverflow | L::SsubOverflow | L::UmulOverflow | L::SmulOverflow
        | L::Icmp | L::Fcmp | L::Conversion(C::Trunc | C::Fpext | C::Fptrunc | C::UitoFp | C::SitoFp)
        | L::Fadd | L::Fsub | L::Fmul | L::Fdiv | L::FminNum | L::FmaxNum
        | L::Fminimum | L::Fmaximum | L::Fcopysign | L::Fneg | L::Fabs | L::Sqrt | L::Floor | L::Ceil | L::Ftrunc
        | L::Nearest | L::Fround | L::Fma | L::Fmuladd | L::Assume | L::PtrAdd | L::PtrAddr | L::Expose
        | L::FromExposed | L::PtrWithAddr | L::FuncAddr | L::DataAddr | L::SlotAddr | L::SlotLive
        | L::SlotDead | L::Splat | L::Extract | L::Insert | L::Shuffle | L::ReduceAdd
        | L::ReduceAnd | L::ReduceOr | L::ReduceXor | L::ReduceUmin | L::ReduceUmax
        | L::ReduceSmin | L::ReduceSmax | L::ReduceFadd | L::Bitmask | L::StackSave => (Regular, false),
        L::Vconst | L::Swizzle | L::ReduceMul
        | L::ReduceFmul | L::ReduceFmin | L::ReduceFmax | L::FrameAddress | L::ReturnAddress
        | L::StackPointer | L::NonCpu(N::AddrSpaceCast | N::SubgroupOp | N::GpuBuiltin
            | N::GpuDeriv | N::TexSample | N::RayQuery) => (Unsupported, false),
        L::Conversion(C::FptoUi | C::FptoSi) => (SysV128, false),
    }
}

fn x64_fp_bin_opcode(op: Op, inst: usize) -> Result<u8, TierError> {
    if op == Op::Fadd {
        Ok(0x58)
    } else if op == Op::Fmul {
        Ok(0x59)
    } else if op == Op::Fsub {
        Ok(0x5c)
    } else if op == Op::Fdiv {
        Ok(0x5e)
    } else {
        Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 fp binary op" })
    }
}

fn check_x64_subset(view: &View<'_>, has_fma: bool, has_avx2: bool, has_avx512: bool) -> Result<(X64Abi, bool), TierError> {
    if view.head.ptr_bits != 64 || view.blocks() == 0 {
        return Err(TierError::Refused { tier: TIER, inst: None, what: "non-64-bit or empty x86-64 func" });
    }
    for b in 0..view.blocks() {
        let block = Block(u32_of(b));
        if view.block_kind(block).is_landing() && view.params(block).len() != 1 {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 landing block without its one exception parameter" });
        }
    }
    let func_abi = check_x64_sig(view, SigId(view.head.sig), None)?;
    let func_sig = view.sig(SigId(view.head.sig));
    let entry_carry = Conv::from_byte(func_sig.conv) == Some(Conv::BlazeResult);
    for inst in 0..view.len() {
        let ty = ty_at(view.tys, inst);
        let vec_ty = is_x64_vec_ty(ty, has_avx2, has_avx512);
        let mask_ty = is_vec_mask_ty(ty);
        let pair_ty = classify_x64_pair(view, ty);
        let wide_ovf_ty = is_x64_wide_ovf_pair(view, ty);
        let i128_ty = is_i128_ty(ty);
        let op = view.op(inst);
        if op == Op::SlotAddr && view.slots.get(to_idx(at_u32(view.data, inst))).is_none_or(|slot| slot.align > 4) {
            return Err(TierError::Refused {
                tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 slot needs stack realignment above 16 bytes",
            });
        }
        let asm_checked = asm::check(view, inst);
        if let Some(checked) = asm_checked {
            checked?;
        } else if ty == Ty::F128 {
            // SysV SSE/SSEUP occupies one full XMM. Only transport legalized quad values.
            if func_abi != X64Abi::SysV64 || !matches!(
                op,
                Op::Param | Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect
                    | Op::Load | Op::Freeze | Op::Uninit | Op::FconstWide
            ) {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 quad op" });
            }
        } else if !is_supported_x64_scalar(ty)
            && !i128_ty
            && !wide_ovf_ty
            && vec_ty.is_none()
            && mask_ty.is_none()
            && pair_ty.is_none()
        {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-scalar x86-64 type" });
        }
        if !x64_inst_vec_supported(view, inst, has_fma, has_avx2, has_avx512) {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 vector op" });
        }
        let flags = Flags(at_u8(view.flags, inst));
        use blaze_lir::FlagClass as Class;
        let honoured = match op.info().flags {
            Class::Mem => Flags::VOLATILE.0,
            Class::Atomic | Class::Cmpxchg | Class::Fence => 0xff,
            Class::None | Class::Wrap | Class::Neg | Class::Div | Class::Rem | Class::Or | Class::Shl
            | Class::Shr | Class::Count | Class::Cvt | Class::Float | Class::PtrAdd | Class::Bulk
            | Class::Br | Class::Select | Class::Call => 0,
        };
        if op.info().flags.meanings_only(flags).0 & !honoured != 0 {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unhonoured x86-64 flag" });
        }
        let (support, _) = x64_op_properties(op);
        if support == X64Support::Unsupported {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: op.name() });
        }
        if op == Op::Fma && !has_fma {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 FMA requires Machine::FMA" });
        }
        if i128_ty {
            let ok_128 = support == X64Support::I128
                || (support == X64Support::SysV128 && func_abi == X64Abi::SysV64);
            if !ok_128 {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 i128 op" });
            }
            if op == Op::IconstWide && ty.const_words() != 4 {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-4-word x86-64 i128 const" });
            }
            if matches!(op, Op::Zext | Op::Sext) {
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
                if !(src_ty.is_scalar() && src_ty.is_int() && src_ty.bits(64) <= 64) {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported widen to x86-64 i128" });
                }
            }
        }
        if op == Op::TlsAddr {
            let rec = view.reference(RefId(at_u32(view.data, inst)));
            if func_abi != X64Abi::SysV64 || ty != Ty::PTR || RefKind::from_word(rec.kind) != Some(RefKind::Tls) {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 tls_addr" });
            }
        }
        let overflow = matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
            | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow);
        if wide_ovf_ty && !overflow {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 wide overflow op" });
        }
        if pair_ty.is_some() && !overflow
            && !matches!(op, Op::Param | Op::Cmpxchg | Op::Call | Op::CallIndirect
                | Op::Invoke | Op::InvokeIndirect | Op::Asm)
        {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 compound op" });
        }
        match op {
            Op::Fpext | Op::Fptrunc | Op::SitoFp | Op::UitoFp | Op::FptoSi | Op::FptoUi => {
                // x64_inst_vec_supported checked the plan. Only the runtime ABI remains.
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
                if is_i128_ty(src_ty) && func_abi != X64Abi::SysV64 {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 i128 conversion requires SysV" });
                }
            }
            Op::Frem | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
            | Op::Fround | Op::Fcopysign | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum if vec_ty.is_none() => {
                if is_fp_ty(ty).is_none() {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-scalar x86-64 fp op" });
                }
            }
            Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow => {
                let at = to_idx(at_u32(view.data, inst));
                let lhs_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
                let scalar_ok = pair_ty == Some(X64PairKind::GprGpr) && matches!(lhs_ty.bits(64), 8 | 16 | 32 | 64);
                let wide_ok = wide_ovf_ty && is_i128_ty(lhs_ty);
                if !scalar_ok && !wide_ok {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 overflow op" });
                }
            }
            Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat if vec_ty.is_none() => {
                if (!matches!(ty.bits(64), 8 | 16 | 32 | 64) && !is_i128_ty(ty)) || is_fp_ty(ty).is_some() {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 saturating arithmetic width" });
                }
            }
            Op::Bitrev => {
                if !i128_ty && !(ty.is_scalar() && ty.is_int() && matches!(ty.bits(64), 1 | 8 | 16 | 32 | 64)) {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 bitrev width" });
                }
            }
            Op::Project if asm_checked.is_none() => {
                let at = to_idx(at_u32(view.data, inst));
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
                let field_idx = at_u32(view.extra, at + 1);
                let ok_pair = classify_x64_pair(view, src_ty).is_some();
                let ok_wide = is_x64_wide_ovf_pair(view, src_ty);
                if (!ok_pair && !ok_wide) || field_idx >= 2 {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 project" });
                }
            }
            Op::Switch => {
                let at = to_idx(at_u32(view.data, inst));
                let scrut_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
                if !(is_i128_ty(scrut_ty)
                    || (scrut_ty.is_scalar() && scrut_ty.is_int() && scrut_ty.bits(64) <= 64))
                {
                    return Err(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 switch scrutinee",
                    });
                }
            }
            Op::AtomicLoad | Op::AtomicStore => {
                let access_ty = if op == Op::AtomicStore {
                    let at = to_idx(at_u32(view.data, inst));
                    ty_at(view.tys, to_idx(at_u32(view.extra, at)))
                } else {
                    ty
                };
                if atomic_bytes(access_ty).is_none() {
                    return Err(TierError::Refused {
                        tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 atomic load/store type",
                    });
                }
            }
            Op::Cmpxchg => {
                let at = to_idx(at_u32(view.data, inst));
                let exp_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
                if pair_ty != Some(X64PairKind::GprGpr) || atomic_bytes(exp_ty).is_none() {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 cmpxchg" });
                }
            }
            Op::AtomicRmw => {
                let at = to_idx(at_u32(view.data, inst));
                let kind = AtomicRmw::from_word(at_u32(view.extra, at));
                if kind.is_none() || atomic_bytes(ty).is_none() {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 atomic_rmw" });
                }
            }
            Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp => {
                // LIR permits any scalar integer length. A C size_t occupies one GPR.
                let at = to_idx(at_u32(view.data, inst));
                let len = to_idx(at_u32(view.extra, at + 2));
                if ty_at(view.tys, len).bits(64) > 64 {
                    return Err(TierError::Refused {
                        tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 bulk length wider than size_t",
                    });
                }
            }
            Op::Jump | Op::Br | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
            | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
            | Op::Cancelled | Op::GpuDiscard | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
            | Op::Asm | Op::TlsAddr | Op::Frem | Op::Load | Op::Store
            | Op::Fence | Op::MaskedLoad
            | Op::MaskedStore | Op::Gather | Op::Scatter | Op::GpuBarrier | Op::Udiv | Op::Sdiv
            | Op::Urem | Op::Srem | Op::DynAlloca | Op::StackRestore | Op::Param | Op::Iconst
            | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
            | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl
            | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat
            | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
            | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Icmp | Op::Fcmp | Op::Select
            | Op::Zext | Op::Sext | Op::Trunc | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul
            | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign
            | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
            | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr
            | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr
            | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Splat | Op::Extract | Op::Insert
            | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
            | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
            | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
            | Op::Bitmask | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
            | Op::AddrSpaceCast | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample
            | Op::RayQuery | Op::StackSave => {}
        }
        if op == Op::TargetIntrinsic && vec_ty.is_none() {
            let at = to_idx(at_u32(view.data, inst));
            let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
            let argc = to_idx(at_u32(view.extra, at + 1));
            let tok = if name == b"llvm.x86.sse2.pause" {
                argc == 0 && ty == Ty::NONE
            } else if name == b"llvm.x86.xgetbv" && argc == 1 && ty == Ty::I64 {
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::I32
            } else if name == b"llvm.x86.sse42.crc32.32.8" && argc == 2 && ty == Ty::I32 {
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::I32
                    && ty_at(view.tys, to_idx(at_u32(view.extra, at + 3))) == Ty::I8
            } else if name == b"llvm.x86.sse42.crc32.32.16" && argc == 2 && ty == Ty::I32 {
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::I32
                    && ty_at(view.tys, to_idx(at_u32(view.extra, at + 3))) == Ty::I16
            } else if name == b"llvm.x86.sse42.crc32.32.32" && argc == 2 && ty == Ty::I32 {
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::I32
                    && ty_at(view.tys, to_idx(at_u32(view.extra, at + 3))) == Ty::I32
            } else if name == b"llvm.x86.sse42.crc32.64.64" && argc == 2 && ty == Ty::I64 {
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::I64
                    && ty_at(view.tys, to_idx(at_u32(view.extra, at + 3))) == Ty::I64
            } else if name == b"blaze.prefetch.r1" && argc == 1 && ty == Ty::NONE {
                let arg_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)));
                is_supported_x64_scalar(arg_ty) && is_fp_ty(arg_ty).is_none() && arg_ty != Ty::NONE
            } else if name == b"blaze.va_start_sysv64" && argc == 1 && ty == Ty::NONE {
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::PTR
            } else {
                false
            };
            if !tok {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "unsupported x86-64 target_intrinsic",
                });
            }
        }
        if matches!(op, Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect | Op::Invoke | Op::InvokeIndirect) {
            let at = to_idx(at_u32(view.data, inst));
            let sig_id = SigId(at_u32(view.extra, at + 1));
            let call_abi = check_x64_sig(view, sig_id, Some(u32_of(inst)))?;
            if matches!(op, Op::TailCall | Op::TailCallIndirect) {
                let sig = view.sig(sig_id);
                let has_byval = sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval));
                let is_sret = |p: &ParamRec| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret);
                if sig.params.first().is_some_and(is_sret) != func_sig.params.first().is_some_and(is_sret)
                    || (func_sig.params.first().is_some_and(is_sret)
                        && at_u32(view.extra, at + 3) != u32_of(view.params(Block(0)).start))
                {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x64 tail call must forward sret" });
                }
                if call_abi != func_abi || x64_call_stacked_bytes(view, inst, sig, call_abi)? > 0 || has_byval {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x64 tail call ABI/stack mismatch" });
                }
                if (Conv::from_byte(sig.conv) == Some(Conv::BlazeResult)) != entry_carry
                    || sig.rets.len() != func_sig.rets.len()
                    || !sig.rets.iter().zip(func_sig.rets.iter()).all(|(a, b)| a.ty == b.ty && a.kind == b.kind && a.ext == b.ext)
                {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x64 tail call return mismatch" });
                }
            }
        }
    }
    Ok((func_abi, entry_carry))
}

type CRoutineTargets<'a> = BTreeMap<Symbol, u32, Alloc<'a>>;

/// A direct call, symbol address or inline assembly may already have emitted
/// the same strong C symbol. Index only that producer's newly appended rows.
fn index_x64_outsides(targets: &mut CRoutineTargets<'_>, out: &Emitted<'_>, first: usize) {
    for (idx, target) in out.targets.iter().enumerate().skip(first) {
        if target.space == Space::Outside {
            targets.entry(target.symbol).or_insert(u32_of(idx));
        }
    }
}

fn resolve_x64_c_routine(name: &str, out: &mut Emitted<'_>, targets: &mut CRoutineTargets<'_>) -> u32 {
    *targets.entry(Symbol::of_name(name)).or_insert_with(|| out.outside(name))
}

pub(crate) fn resolve_x64_func(
    names: &dyn Names, place: u32, out: &mut Emitted<'_>, inst: usize,
) -> Result<u32, TierError> {
    resolve_x64_outside(names, Outside::Func(place), Space::Func, true, out, inst)
}

pub(crate) fn emit_symbol_addr<'a>(
    code: &mut cap::Vec<u8>, out: &mut Emitted<'a>, view: &View<'_>, names: &dyn Names,
    inst: usize, rd: XReg, rows: &mut cap::Vec<Option<u32>>,
) -> Result<(), TierError> using alloc: Alloc<'a> {
    let rec = view.reference(RefId(at_u32(view.data, inst)));
    let (of, space, allow_c) = match RefKind::from_word(rec.kind) {
        Some(RefKind::Func) => (Outside::Func(rec.place), Space::Func, true),
        Some(RefKind::Static) => (Outside::Static(rec.place), Space::Static, true),
        Some(RefKind::Vtable) => (Outside::Vtable(rec.place), Space::Vtable, false),
        Some(RefKind::Data) => {
            if rows.is_empty() {
                rows.resize(view.datas.len(), None);
            }
            let off = lir_helpers::place_data_row(rec.place, view, names, rows.as_mut_slice(), out, inst, alloc)?;
            let at = u32_of(x64::lea_rip_rel(code, rd));
            out.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::Pc32, target: OWN_RELRO, addend: i64::from(off) - 4 });
            return Ok(());
        }
        Some(RefKind::Tls) | None => {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x64 address" });
        }
    };
    let target = resolve_x64_outside(names, of, space, allow_c, out, inst)?;
    let at = u32_of(x64::mov_rip_got(code, rd));
    out.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
    Ok(())
}

/// Queue halves low first. A spill-to-spill edge uses GPR copies unless an
/// XMM endpoint specifies the register class.
#[must_use]
fn queue_x64_pair(
    moves: &mut cap::Vec<(X64Loc, X64Loc)>,
    dst: X64Loc,
    src: X64Loc,
) -> bool using alloc: Alloc<'_> {
    let xmm = matches!(dst, X64Loc::XmmPair(..)) || matches!(src, X64Loc::XmmPair(..));
    let halves = |loc: X64Loc| {
        if let X64Loc::PairSpill(a, b) = loc {
            if xmm {
                return Some((X64Loc::XmmSpill(a), X64Loc::XmmSpill(b)));
            }
            return Some((X64Loc::GprSpill(a), X64Loc::GprSpill(b)));
        }
        if let X64Loc::XmmPair(a, b) = loc {
            return Some((X64Loc::Xmm(a), X64Loc::Xmm(b)));
        }
        if let (false, X64Loc::GprPair(a, b)) = (xmm, loc) {
            return Some((X64Loc::Gpr(a), X64Loc::Gpr(b)));
        }
        None
    };
    let Some((d0, d1)) = halves(dst) else { return false };
    let Some((s0, s1)) = halves(src) else { return false };
    moves.push((d0, s0));
    moves.push((d1, s1));
    true
}

/// Single transfers after pair expansion. Wide spills carry their transfer width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CopyLoc {
    Gpr(XReg),
    Xmm(XReg),
    GprSpill(u32),
    XmmSpill(u32),
    Vector(u32, VecW),
}

impl CopyLoc {
    fn decode(loc: X64Loc) -> Option<Self> {
        match loc {
            X64Loc::Gpr(r) => Some(Self::Gpr(r)),
            X64Loc::Xmm(r) => Some(Self::Xmm(r)),
            X64Loc::GprSpill(s) => Some(Self::GprSpill(s)),
            X64Loc::XmmSpill(s) => Some(Self::XmmSpill(s)),
            X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_) => {
                let (slot, width) = loc.vec_spill()?;
                Some(Self::Vector(slot, width))
            }
            X64Loc::None | X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..)
            | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) => None,
        }
    }
}

/// Each register bank occupies a separate range of byte-sized register IDs.
/// All spills share the following range, in units of eight bytes.
const COPY_SPILL_BASE: u64 = 512;

fn copy_range(loc: X64Loc) -> Option<core::ops::Range<u64>> {
    let (start, slots): (u64, u64) = match CopyLoc::decode(loc)? {
        CopyLoc::Gpr(r) => (u64::from(r), 1),
        CopyLoc::Xmm(r) => (256 + u64::from(r), 1),
        CopyLoc::GprSpill(s) | CopyLoc::XmmSpill(s) => (COPY_SPILL_BASE + u64::from(s), 1),
        CopyLoc::Vector(s, VecW::W128) => (COPY_SPILL_BASE + u64::from(s), 2),
        CopyLoc::Vector(s, VecW::W256) => (COPY_SPILL_BASE + u64::from(s), 4),
        CopyLoc::Vector(s, VecW::W512) => (COPY_SPILL_BASE + u64::from(s), 8),
    };
    Some(start..start + slots)
}

fn emit_parallel_x64(
    buf: &mut cap::Vec<u8>,
    moves: &mut cap::Vec<(X64Loc, X64Loc)>,
    mut emit_one: impl FnMut(&mut cap::Vec<u8>, X64Loc, X64Loc) -> Result<(), TierError>,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let invalid = || TierError::Refused { tier: TIER, inst: None, what: "invalid x64 copy location" };
    // A scalar spill is eight raw bytes in either bank. Use the destination's
    // transfer class even when a source has the other spelling.
    for (dst, src) in moves.as_mut_slice() {
        let write = copy_range(*dst).ok_or_else(invalid)?;
        let read = copy_range(*src).ok_or_else(invalid)?;
        // Breaking a cycle via XMM14 erases the saved spill's width. Reject
        // incompatible spill pairs before either half can be emitted.
        if write.start >= COPY_SPILL_BASE && read.start >= COPY_SPILL_BASE
            && write.end - write.start != read.end - read.start
        {
            return Err(TierError::Refused {
                tier: TIER, inst: None, what: "mismatched x64 parallel copy spill widths",
            });
        }
        if let (X64Loc::GprSpill(_), X64Loc::XmmSpill(s)) = (*dst, *src) {
            *src = X64Loc::GprSpill(s);
        } else if let (X64Loc::XmmSpill(_), X64Loc::GprSpill(s)) = (*dst, *src) {
            *src = X64Loc::XmmSpill(s);
        }
    }
    // Validate all writes before dropping identities. A request to preserve
    // a location conflicts with a different value written to the same bytes.
    if moves.len() > 1 {
        // GPR and XMM spills can name the same physical copy but encode
        // different instructions. Pick one spelling before deduplication.
        moves.as_mut_slice().sort_unstable_by_key(|&(dst, src)| {
            (copy_range(dst).map(|r| r.start), dst, src)
        });
        let mut previous = None;
        moves.retain_mut(|(dst, src)| {
            let ranges = (copy_range(*dst), copy_range(*src));
            let unique = previous.as_ref() != Some(&ranges);
            previous = Some(ranges);
            unique
        });
        for (left, right) in moves.as_slice().iter().zip(moves.as_slice().iter().skip(1)) {
            if copy_range(left.0).ok_or_else(invalid)?.end > copy_range(right.0).ok_or_else(invalid)?.start {
                return Err(TierError::Refused {
                    tier: TIER, inst: None, what: "overlapping x64 parallel copy destinations",
                });
            }
        }
    }
    moves.retain_mut(|(dst, src)| dst != src);
    if moves.len() <= 1 {
        if let Some((dst, src)) = moves.pop() {
            emit_one(buf, dst, src)?;
        }
        return Ok(());
    }

    // Index writers by destination. Each read delays its writer until the last
    // use, so the ready list visits each move once, even with large fan-out.
    {
        #[derive(Clone, Copy)]
        struct Writer {
            readers: usize,
            next: usize,
        }
        let n = moves.len();
        let empty = Writer { readers: 0, next: n };
        let mut local = [empty; 16];
        let heap_len = if n > local.len() { n } else { 0 };
        let mut large = scratch_vec(cap::Vec::from_elem(empty, heap_len));
        let writers = if n <= local.len() {
            local.get_mut(..n).ok_or_else(invalid)?
        } else {
            large.as_mut_slice()
        };
        // Disjoint destinations make both the starts and ends monotone.
        // A spill transfer loads its entire source before its own store.
        let blocked = |range: core::ops::Range<u64>| {
            let first = moves.as_slice().partition_point(|&(dst, _)| copy_range(dst).is_some_and(|r| r.end <= range.start));
            let last = moves.as_slice().partition_point(|&(dst, _)| copy_range(dst).is_some_and(|r| r.start < range.end));
            first..last
        };
        for (i, &(_, src)) in moves.as_slice().iter().enumerate() {
            for j in blocked(copy_range(src).ok_or_else(invalid)?) {
                if i != j {
                    writers.get_mut(j).ok_or_else(invalid)?.readers += 1;
                }
            }
        }
        let mut ready = n;
        for (i, writer) in writers.iter_mut().enumerate().rev() {
            if writer.readers == 0 {
                writer.next = ready;
                ready = i;
            }
        }
        // A wide read may block several scalar writers. Save it first so
        // they can all drain before the wide destination becomes writable.
        // At most four scans, including for many independent cycles.
        let mut width = 8u64;
        let mut cursor = 0usize;
        let mut saved: Option<(usize, X64Loc)> = None;
        let mut remaining = n;
        while remaining != 0 {
            let i = if ready == n {
                if saved.is_some() {
                    return Err(TierError::Refused {
                        tier: TIER, inst: None, what: "x64 parallel copy stalled with a live cycle scratch",
                    });
                }
                loop {
                    if cursor == n {
                        width /= 2;
                        if width == 0 {
                            return Err(TierError::Refused {
                                tier: TIER, inst: None, what: "missing x64 parallel copy cycle reader",
                            });
                        }
                        cursor = 0;
                    }
                    let i = cursor;
                    cursor += 1;
                    let src = moves.as_slice().get(i).ok_or_else(invalid)?.1;
                    let range = copy_range(src).ok_or_else(invalid)?;
                    if writers.get(i).ok_or_else(invalid)?.readers != usize::MAX && range.end - range.start == width
                        && blocked(range).any(|j| j != i)
                    {
                        break i;
                    }
                }
            } else {
                ready
            };
            let &(dst, src) = moves.as_slice().get(i).ok_or_else(invalid)?;
            if ready == n {
                let scratch = if matches!(src, X64Loc::Gpr(_) | X64Loc::GprSpill(_)) {
                    X64Loc::Gpr(R10)
                } else {
                    X64Loc::Xmm(XMM14)
                };
                emit_one(buf, scratch, src)?;
                saved = Some((i, scratch));
            } else {
                let writer = writers.get_mut(i).ok_or_else(invalid)?;
                ready = writer.next;
                writer.readers = usize::MAX;
                remaining -= 1;
                if let Some((reader, scratch)) = saved {
                    if reader == i {
                        emit_one(buf, dst, scratch)?;
                        saved = None;
                        continue; // Released this read at the save.
                    }
                }
                emit_one(buf, dst, src)?;
            }
            for j in blocked(copy_range(src).ok_or_else(invalid)?) {
                if i != j {
                    let writer = writers.get_mut(j).ok_or_else(invalid)?;
                    writer.readers = writer.readers.checked_sub(1).ok_or_else(invalid)?;
                    if writer.readers == 0 {
                        writer.next = ready;
                        ready = j;
                    }
                }
            }
        }
    }
    moves.clear();
    Ok(())
}

/// R10/XMM14 hold cycle saves. R11/XMM15 remain free for spill transfers.
fn emit_x64_copies(
    buf: &mut cap::Vec<u8>,
    moves: &mut cap::Vec<(X64Loc, X64Loc)>,
    frame_reg: XReg,
    spill_base: i32,
    move_width: VecW,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let emit_rr = |buf: &mut cap::Vec<u8>, d: XReg, s: XReg| {
        match move_width {
            VecW::W128 => x64::movdqa_rr(buf, d, s),
            VecW::W256 => x64::vmovdqa_rr(buf, true, d, s),
            VecW::W512 => x64::avx512_int_bin(buf, false, 0xeb, d, s, s),
        }
    };
    let emit_one = |buf: &mut cap::Vec<u8>, dst: X64Loc, src: X64Loc| {
        use CopyLoc::{Gpr, GprSpill, Vector, Xmm, XmmSpill};
        let invalid = || TierError::Refused { tier: TIER, inst: None, what: "invalid x64 parallel copy" };
        let dst = CopyLoc::decode(dst).ok_or_else(invalid)?;
        let src = CopyLoc::decode(src).ok_or_else(invalid)?;
        match (dst, src) {
            (Gpr(d), Gpr(s)) => {
                copy_gpr(buf, true, d, s);
            }
            (Gpr(d), GprSpill(s)) => {
                x64::load_disp(&mut (&mut *buf, alloc), 8, d, frame_reg, spill_off(spill_base, s));
            }
            (GprSpill(d), Gpr(s)) => {
                x64::store_disp(&mut (&mut *buf, alloc), 8, s, frame_reg, spill_off(spill_base, d));
            }
            (GprSpill(d), GprSpill(s)) => {
                x64::load_disp(&mut (&mut *buf, alloc), 8, R11, frame_reg, spill_off(spill_base, s));
                x64::store_disp(&mut (&mut *buf, alloc), 8, R11, frame_reg, spill_off(spill_base, d));
            }
            (Xmm(d), Xmm(s)) => {
                if d != s {
                    emit_rr(buf, d, s);
                }
            }
            (Xmm(d), XmmSpill(s)) => {
                x64::load_fp_disp(buf, true, d, frame_reg, spill_off(spill_base, s));
            }
            (XmmSpill(d), Xmm(s)) => {
                x64::store_fp_disp(buf, true, s, frame_reg, spill_off(spill_base, d));
            }
            (XmmSpill(d), XmmSpill(s)) => {
                x64::load_fp_disp(buf, true, XMM15, frame_reg, spill_off(spill_base, s));
                x64::store_fp_disp(buf, true, XMM15, frame_reg, spill_off(spill_base, d));
            }
            (Xmm(reg), Vector(slot, width)) => {
                width.load(buf, false, reg, frame_reg, spill_off(spill_base, slot));
            }
            (Vector(slot, width), Xmm(reg)) => {
                width.store(buf, false, reg, frame_reg, spill_off(spill_base, slot));
            }
            (Vector(to, dw), Vector(from, sw)) => {
                if dw != sw {
                    return Err(invalid());
                }
                sw.load(buf, false, XMM15, frame_reg, spill_off(spill_base, from));
                dw.store(buf, false, XMM15, frame_reg, spill_off(spill_base, to));
            }
            (Gpr(_) | GprSpill(_), Xmm(_) | XmmSpill(_) | Vector(..))
            | (Xmm(_) | XmmSpill(_) | Vector(..), Gpr(_) | GprSpill(_))
            | (Vector(..), XmmSpill(_)) | (XmmSpill(_), Vector(..)) => return Err(invalid()),
        }
        Ok(())
    };
    emit_parallel_x64(buf, moves, emit_one)
}

/// SysV psABI §3.5.7. The register area has six 8-byte GP slots and eight 16-byte SSE slots.
const VA_FP_BASE: usize = SYSV64_ABI.arg_gprs.len() * 8;
const VA_SAVE_BYTES: u64 = 176;

struct X64VaStart {
    gp_offset: u32,
    fp_offset: u32,
    overflow_rbp: i32,
    save_rbp: i32,
}

/// Per-function emission context for Phase 4 of [`emit_opt_x64`].
pub(crate) struct X64EmitCtx<'b, 'a> {
    asm_effects: asm::AsmEffects,
    c_routines: CRoutineTargets<'a>,
    view: View<'b>,
    va_start: Option<X64VaStart>,
    names: &'b dyn Names,
    call_mode: CallMode,
    func_abi: X64Abi,
    entry_carry: bool,
    has_bmi2: bool,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
    has_sse41: bool,
    move_width: VecW,
    needs_frame: bool,
    /// Ordinary calls outside cleanup code need a Continue row when pads exist.
    record_continue: bool,
    has_dyn_alloca: bool,
    frame_reg: XReg,
    frame_delta: i32,
    cs_bytes: i32,
    frame_bytes: i32,
    stack_guard_disp: Option<i32>,
    win64_byval_base: i32,
    outgoing_bytes: i32,
    spill_base: i32,
    xmm_save_base: i32,
    sret_param: Option<usize>,
    saved_cs: &'b [XReg],
    saved_cs_xmm: &'b [XReg],
    slot_at: &'b [i32],
    tail_calls: &'b [bool],
    const_u64: &'b [Option<u64>],
    fusion: &'b [X64Fusion],
    loc_of: &'b [X64Loc],
}

impl<'b, 'a> X64EmitCtx<'b, 'a> {
    fn emit_prologue(&self, buf: &mut cap::Vec<u8>) -> Result<(), TierError> using alloc: Alloc<'_> {
        x64::push_r64(&mut (&mut *buf, alloc), RBP);
        x64::mov_rr(&mut (&mut *buf, alloc), true, RBP, RSP);
        for &r in self.saved_cs {
            x64::push_r64(&mut (&mut *buf, alloc), r);
        }
        if self.frame_bytes >= 4096 {
            // Touch every guard page, including the last partial page. R10/R11 are
            // volatile on both ABIs and neither carries an argument (including AL).
            let pages = self.frame_bytes / 4096;
            x64::mov_imm64(buf, R10, u64::from(pages.cast_unsigned()));
            let probe = buf.len();
            x64::alu_ri(&mut (&mut *buf, alloc), true, 5, RSP, 4096);
            x64::load_disp(&mut (&mut *buf, alloc), 8, R11, RSP, 0);
            x64::alu_ri(&mut (&mut *buf, alloc), false, 5, R10, 1);
            let back = x64::jcc_rel32(&mut (&mut *buf, alloc), Cc::Ne);
            patch_rel32(buf, back, probe)?;
            let remainder = self.frame_bytes % 4096;
            if remainder != 0 {
                x64::alu_ri(&mut (&mut *buf, alloc), true, 5, RSP, remainder);
                x64::load_disp(&mut (&mut *buf, alloc), 8, R11, RSP, 0);
            }
        } else if self.frame_bytes > 0 {
            x64::alu_ri(&mut (&mut *buf, alloc), true, 5, RSP, self.frame_bytes);
            // DynAlloca can immediately step another full page below this frame.
            if self.has_dyn_alloca {
                x64::load_disp(&mut (&mut *buf, alloc), 8, R11, RSP, 0);
            }
        }
        if let Some(disp) = self.stack_guard_disp {
            stack_protect::emit_x86_64_prologue_canary(&mut (&mut *buf, alloc), disp, LINUX_X86_64_CANARY_OFFSET);
        }
        for (k, &x) in self.saved_cs_xmm.iter().enumerate() {
            let off = self.xmm_save_base.wrapping_add(i32_of(k).wrapping_mul(16));
            x64::movdqu_store(&mut (&mut *buf, alloc), x, RSP, off);
        }
        Ok(())
    }

    fn emit_epilogue(&self, buf: &mut cap::Vec<u8>) using alloc: Alloc<'_> {
        if self.move_width != VecW::W128 {
            x64::vzeroupper(buf);
        }
        if self.needs_frame {
            for (k, &x) in self.saved_cs_xmm.iter().enumerate() {
                let off = self
                    .xmm_save_base
                    .wrapping_add(i32_of(k).wrapping_mul(16))
                    .wrapping_add(self.frame_delta);
                x64::movdqu_load(&mut (&mut *buf, alloc), x, self.frame_reg, off);
            }
            if self.has_dyn_alloca {
                x64::lea_base_disp(&mut (&mut *buf, alloc), true, RSP, RBP, -self.cs_bytes);
            } else if self.frame_bytes > 0 {
                x64::alu_ri(&mut (&mut *buf, alloc), true, 0, RSP, self.frame_bytes); // add rsp, frame_bytes
            }
            for &r in self.saved_cs.iter().rev() {
                x64::pop_r64(&mut (&mut *buf, alloc), r);
            }
            x64::pop_r64(&mut (&mut *buf, alloc), RBP);
        }
    }

    /// Emits a 3-argument C runtime routine call (`memcpy`/`memset`/`memmove`/`memcmp`)
    /// using the active function's ABI (`rdi/rsi/rdx` on SysV64; `rcx/rdx/r8` + 32B shadow on Win64).
    fn emit_c_routine_call(
        &mut self,
        buf: &mut cap::Vec<u8>,
        out: &mut Emitted<'a>,
        gpr_m: &mut cap::Vec<(X64Loc, X64Loc)>,
        name: &str,
        args: [u32; 3],
    ) -> Result<(), TierError> using alloc: Alloc<'_> {
        let arg_regs = self.func_abi.c_routine_arg_gprs();
        gpr_m.clear();
        for (dst_reg, arg_v) in arg_regs.into_iter().zip(args) {
            let src = at_loc(self.loc_of, to_idx(arg_v));
            if src != X64Loc::None {
                gpr_m.push((X64Loc::Gpr(dst_reg), src));
            }
        }
        emit_x64_copies(buf, gpr_m, self.frame_reg, self.spill_base, self.move_width)?;
        // Revisit the three operands after all register sources have drained.
        // A value without a home may be a slot address, a null or a constant.
        for (dst_reg, arg_v) in arg_regs.into_iter().zip(args) {
            if at_loc(self.loc_of, to_idx(arg_v)) == X64Loc::None {
                self.remat_gpr(buf, arg_v, dst_reg)?;
            }
        }
        self.emit_runtime_call(buf, out, name, self.record_continue);
        Ok(())
    }

    fn emit_relocated_call(
        &self, buf: &mut cap::Vec<u8>, out: &mut Emitted<'a>, target: u32, record_unwind: bool,
    ) using alloc: Alloc<'_> {
        let start = u32_of(buf.len());
        let (disp, kind) = match self.call_mode {
            CallMode::DirectBl => (x64::call_rel32(&mut (&mut *buf, alloc)), RelocKind::Pc32),
            CallMode::GotSlot => (x64::call_rip_got(&mut (&mut *buf, alloc)), RelocKind::GotPc32),
        };
        with alloc = out.allocator() { out.relocs.push(Reloc { at: u32_of(disp), in_relro: false, kind, target, addend: -4 }); }
        if record_unwind {
            with alloc = out.allocator() {
                out.unwind.push(blaze_code::unwind::Row {
                    start,
                    len: u32_of(buf.len()) - start,
                    landing: 0,
                    action: blaze_code::unwind::Action::Continue,
                });
            }
        }
    }

    fn emit_runtime_call(
        &mut self,
        buf: &mut cap::Vec<u8>,
        out: &mut Emitted<'a>,
        name: &str,
        record_unwind: bool,
    ) using alloc: Alloc<'_> {
        let target = resolve_x64_c_routine(name, out, &mut self.c_routines);
        self.emit_relocated_call(buf, out, target, record_unwind);
    }

    fn emit_i128_args(
        &self,
        buf: &mut cap::Vec<u8>,
        moves: &mut cap::Vec<(X64Loc, X64Loc)>,
        args: &[(u32, XReg, XReg)],
    ) -> Result<(), TierError> using alloc: Alloc<'_> {
        moves.clear();
        for &(v, r_lo, r_hi) in args {
            let src = at_loc(self.loc_of, to_idx(v));
            if !queue_x64_pair(moves, X64Loc::GprPair(r_lo, r_hi), src) {
                return Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 i128 pair" });
            }
        }
        emit_x64_copies(buf, moves, self.frame_reg, self.spill_base, self.move_width)
    }

    fn store_i128_result(
        &self,
        buf: &mut cap::Vec<u8>,
        moves: &mut cap::Vec<(X64Loc, X64Loc)>,
        dst: X64Loc,
    ) -> Result<(), TierError> using alloc: Alloc<'_> {
        if let X64Loc::GprPair(lo, hi) = dst {
            moves.clear();
            moves.push((X64Loc::Gpr(lo), X64Loc::Gpr(RAX)));
            moves.push((X64Loc::Gpr(hi), X64Loc::Gpr(RDX)));
            emit_x64_copies(buf, moves, self.frame_reg, self.spill_base, self.move_width)?;
        } else if let X64Loc::PairSpill(s0, s1) = dst {
            x64::store_disp(&mut (&mut *buf, alloc), 8, RAX, self.frame_reg, spill_off(self.spill_base, s0));
            x64::store_disp(&mut (&mut *buf, alloc), 8, RDX, self.frame_reg, spill_off(self.spill_base, s1));
        }
        Ok(())
    }

    /// Leave the low/high result in R10/R11 and CF/OF/SF from the high half live.
    fn emit_i128_add_sub(
        &self,
        buf: &mut cap::Vec<u8>,
        lhs: u32,
        rhs: u32,
        is_sub: bool,
    ) -> Result<(), TierError> using alloc: Alloc<'_> {
        let ra_lo = self.load_pair_half(buf, lhs, false, R10, 0)?;
        copy_gpr(buf, true, R10, ra_lo);
        let rb_lo = self.load_pair_half(buf, rhs, false, R11, 0)?;
        x64::alu_rr(&mut (&mut *buf, alloc), true, if is_sub { 0x29 } else { 0x01 }, R10, rb_lo);
        // Only loads and moves may intervene before ADC/SBB consumes CF.
        let ra_hi = self.load_pair_half(buf, lhs, true, R11, 0)?;
        copy_gpr(buf, true, R11, ra_hi);
        let src = at_loc(self.loc_of, to_idx(rhs));
        if let X64Loc::GprPair(_, rb_hi) = src {
            if is_sub {
                x64::sbb_rr(buf, R11, rb_hi);
            } else {
                x64::adc_rr(buf, R11, rb_hi);
            }
        } else if let X64Loc::PairSpill(_, slot) = src {
            let off = spill_off(self.spill_base, slot);
            if is_sub {
                x64::sbb_rm(buf, R11, self.frame_reg, off);
            } else {
                x64::adc_rm(buf, R11, self.frame_reg, off);
            }
        } else {
            return Err(TierError::Refused { tier: TIER, inst: Some(rhs), what: "expected x64 i128 pair" });
        }
        Ok(())
    }

    fn adjusted_spill(&self, slot: u32, sp_adj: i32) -> Result<i32, TierError> {
        // Frame layout bounds the unadjusted slot. Temporary pushes can still
        // take the last RSP-relative slot out of signed disp32 range.
        let off = spill_off(self.spill_base, slot);
        off.checked_add(if self.frame_reg == RBP { 0 } else { sp_adj })
            .ok_or(TierError::TooLarge { tier: TIER, what: "x86-64 adjusted spill displacement" })
    }

    fn load_pair_half(
        &self,
        buf: &mut cap::Vec<u8>,
        v: u32,
        hi: bool,
        scratch: XReg,
        sp_adj: i32,
    ) -> Result<XReg, TierError> using alloc: Alloc<'_> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::GprPair(r_lo, r_hi) => Ok(if hi { r_hi } else { r_lo }),
            X64Loc::PairSpill(s0, s1) => {
                let slot = if hi { s1 } else { s0 };
                x64::load_disp(&mut (&mut *buf, alloc), 8, scratch, self.frame_reg, self.adjusted_spill(slot, sp_adj)?);
                Ok(scratch)
            }
            X64Loc::None | X64Loc::Gpr(_) | X64Loc::Xmm(_) | X64Loc::GprSpill(_) | X64Loc::XmmSpill(_)
            | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_) | X64Loc::XmmPair(..)
            | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) =>
                Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR pair" }),
        }
    }

    fn pair_mem_disp(buf: &mut cap::Vec<u8>, base: XReg, low: i32) -> (XReg, i32, i32) using alloc: Alloc<'_> {
        if let Some(high) = low.checked_add(8) {
            (base, low, high)
        } else {
            x64::lea_base_disp(&mut (&mut *buf, alloc), true, R11, base, low);
            (R11, 0, 8)
        }
    }

    fn store_pair_from_scratch(&self, buf: &mut cap::Vec<u8>, dst_loc: X64Loc, lo_r: XReg, hi_r: XReg) using alloc: Alloc<'_> {
        if let X64Loc::GprPair(d_lo, d_hi) = dst_loc {
            copy_gpr(buf, true, d_lo, lo_r);
            copy_gpr(buf, true, d_hi, hi_r);
        } else if let X64Loc::PairSpill(s0, s1) = dst_loc {
            x64::store_disp(&mut (&mut *buf, alloc), 8, lo_r, self.frame_reg, spill_off(self.spill_base, s0));
            x64::store_disp(&mut (&mut *buf, alloc), 8, hi_r, self.frame_reg, spill_off(self.spill_base, s1));
        }
    }

    /// Copies `size` bytes from `[src_reg]` into `[rsp + dst_rsp_off]` for `ParamKind::Byval`.
    /// Clobbers only `R10`/`R11` (and preserves `RAX`/`RCX` when emitting a loop for `size > 64`).
    fn emit_byval_copy(buf: &mut cap::Vec<u8>, dst_rsp_off: i32, src_reg: XReg, size: u32) -> Result<(), TierError> using alloc: Alloc<'_> {
        if size == 0 {
            return Ok(());
        }
        if size <= 64 {
            let mut off = 0u32;
            while off + 8 <= size {
                let d = i32_of(off);
                x64::load_disp(&mut (&mut *buf, alloc), 8, R10, src_reg, d);
                x64::store_disp(&mut (&mut *buf, alloc), 8, R10, RSP, dst_rsp_off.wrapping_add(d));
                off += 8;
            }
            if off + 4 <= size {
                let d = i32_of(off);
                x64::load_disp(&mut (&mut *buf, alloc), 4, R10, src_reg, d);
                x64::store_disp(&mut (&mut *buf, alloc), 4, R10, RSP, dst_rsp_off.wrapping_add(d));
                off += 4;
            }
            if off + 2 <= size {
                let d = i32_of(off);
                x64::load_disp(&mut (&mut *buf, alloc), 2, R10, src_reg, d);
                x64::store_disp(&mut (&mut *buf, alloc), 2, R10, RSP, dst_rsp_off.wrapping_add(d));
                off += 2;
            }
            if off < size {
                let d = i32_of(off);
                x64::load_disp(&mut (&mut *buf, alloc), 1, R10, src_reg, d);
                x64::store_disp(&mut (&mut *buf, alloc), 1, R10, RSP, dst_rsp_off.wrapping_add(d));
            }
            return Ok(());
        }
        copy_gpr(buf, true, R11, src_reg);
        x64::push_r64(&mut (&mut *buf, alloc), RAX);
        x64::push_r64(&mut (&mut *buf, alloc), RCX);
        x64::lea_base_disp(&mut (&mut *buf, alloc), true, RCX, RSP, dst_rsp_off.wrapping_add(16));
        let bulk = size & !7;
        x64::mov_imm64(buf, RAX, u64::from(bulk));
        let loop_head = buf.len();
        x64::load_disp(&mut (&mut *buf, alloc), 8, R10, R11, 0);
        x64::store_disp(&mut (&mut *buf, alloc), 8, R10, RCX, 0);
        x64::alu_ri(&mut (&mut *buf, alloc), true, 0, R11, 8);
        x64::alu_ri(&mut (&mut *buf, alloc), true, 0, RCX, 8);
        x64::alu_ri(&mut (&mut *buf, alloc), true, 5, RAX, 8);
        let back = x64::jcc_rel32(&mut (&mut *buf, alloc), Cc::Ne);
        patch_rel32(buf, back, loop_head)?;
        let mut rem_off = 0i32;
        let rem = size & 7;
        if rem & 4 != 0 {
            x64::load_disp(&mut (&mut *buf, alloc), 4, R10, R11, rem_off);
            x64::store_disp(&mut (&mut *buf, alloc), 4, R10, RCX, rem_off);
            rem_off += 4;
        }
        if rem & 2 != 0 {
            x64::load_disp(&mut (&mut *buf, alloc), 2, R10, R11, rem_off);
            x64::store_disp(&mut (&mut *buf, alloc), 2, R10, RCX, rem_off);
            rem_off += 2;
        }
        if rem & 1 != 0 {
            x64::load_disp(&mut (&mut *buf, alloc), 1, R10, R11, rem_off);
            x64::store_disp(&mut (&mut *buf, alloc), 1, R10, RCX, rem_off);
        }
        x64::pop_r64(&mut (&mut *buf, alloc), RCX);
        x64::pop_r64(&mut (&mut *buf, alloc), RAX);
        Ok(())
    }

    fn load_gpr(&self, buf: &mut cap::Vec<u8>, v: u32, scratch: XReg) -> Result<XReg, TierError> using alloc: Alloc<'_> {
        self.load_gpr_adjusted(buf, v, scratch, 0)
    }

    /// Temporary pushes shift RSP-relative spills and slot addresses together.
    fn load_gpr_adjusted(
        &self,
        buf: &mut cap::Vec<u8>,
        v: u32,
        scratch: XReg,
        sp_adj: i32,
    ) -> Result<XReg, TierError> using alloc: Alloc<'_> {
        let adj = if self.frame_reg == RBP { 0 } else { sp_adj };
        let loc = at_loc(self.loc_of, to_idx(v));
        if let X64Loc::Gpr(r) = loc {
            return Ok(r);
        }
        if let X64Loc::GprSpill(s) = loc {
            let off = self.adjusted_spill(s, sp_adj)?;
            x64::load_disp(&mut (&mut *buf, alloc), 8, scratch, self.frame_reg, off);
        } else if loc == X64Loc::None {
            self.remat_gpr_adjusted(buf, v, scratch, adj)?;
        } else {
            return Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" });
        }
        Ok(scratch)
    }

    /// Writes `v`, which has no location, into `dst`: a constant, or a stack slot's address (a
    /// `slot_addr` folded into its memory uses).
    fn remat_gpr(&self, buf: &mut cap::Vec<u8>, v: u32, dst: XReg) -> Result<(), TierError> using alloc: Alloc<'_> {
        self.remat_gpr_adjusted(buf, v, dst, 0)
    }

    fn remat_gpr_adjusted(
        &self,
        buf: &mut cap::Vec<u8>,
        v: u32,
        dst: XReg,
        frame_adj: i32,
    ) -> Result<(), TierError> using alloc: Alloc<'_> {
        let vi = to_idx(v);
        if let Some(c) = at_opt(self.const_u64, vi) {
            x64::mov_imm64(buf, dst, c);
            return Ok(());
        }
        if self.view.op(vi) == Op::Null {
            x64::mov_imm64(buf, dst, 0);
            return Ok(());
        }
        if self.view.op(vi) == Op::SlotAddr {
            x64::lea_base_disp(
                &mut (&mut *buf, alloc),
                true,
                dst,
                self.frame_reg,
                at_i32(self.slot_at, to_idx(at_u32(self.view.data, vi)))
                    .wrapping_add(self.frame_delta)
                    .checked_add(frame_adj)
                    .ok_or(TierError::TooLarge { tier: TIER, what: "x86-64 adjusted slot displacement" })?,
            );
            return Ok(());
        }
        Err(TierError::Refused {
            tier: TIER,
            inst: Some(v),
            what: "x86-64 argument with no location that is neither a constant nor a slot address",
        })
    }

    fn load_xmm(&self, buf: &mut cap::Vec<u8>, v: u32, double: bool, scratch: XReg) -> Result<XReg, TierError> using alloc: Alloc<'_> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::Xmm(r) => Ok(r),
            X64Loc::XmmSpill(s) => {
                x64::load_fp_disp(buf, double, scratch, self.frame_reg, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::None | X64Loc::Gpr(_) | X64Loc::GprSpill(_) | X64Loc::VecSpill(_)
            | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_) | X64Loc::GprPair(..) | X64Loc::XmmPair(..)
            | X64Loc::PairSpill(..) | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) =>
                Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 XMM" }),
        }
    }

    fn dst_gpr(&self, inst: usize) -> Result<(XReg, Option<u32>), TierError> {
        match at_loc(self.loc_of, inst) {
            X64Loc::Gpr(r) => Ok((r, None)),
            X64Loc::GprSpill(s) => Ok((R10, Some(s))),
            X64Loc::None => Ok((R10, None)),
            X64Loc::Xmm(_) | X64Loc::XmmSpill(_) | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_)
            | X64Loc::Vec512Spill(_) | X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..)
            | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) =>
                Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "expected x64 GPR dst" }),
        }
    }

    fn dst_xmm(&self, inst: usize) -> Result<(XReg, Option<u32>), TierError> {
        match at_loc(self.loc_of, inst) {
            X64Loc::Xmm(r) => Ok((r, None)),
            X64Loc::XmmSpill(s) => Ok((XMM14, Some(s))),
            X64Loc::None => Ok((XMM14, None)),
            X64Loc::Gpr(_) | X64Loc::GprSpill(_) | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_)
            | X64Loc::Vec512Spill(_) | X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..)
            | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) =>
                Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "expected x64 XMM dst" }),
        }
    }

    fn fma_operands(&self, op: Op, inst: usize, at: usize) -> Option<(u32, u32, u32)> {
        if self.has_fma && matches!(op, Op::Fma | Op::Fmuladd) {
            let extra = self.view.extra;
            return Some((at_u32(extra, at), at_u32(extra, at + 1), at_u32(extra, at + 2)));
        }
        if let (Op::Fadd, X64Fusion::Fma { a, b, acc }) = (op, at_fusion(self.fusion, inst)) {
            return Some((a, b, acc));
        }
        None
    }

    fn binary_args(&self, inst: usize) -> (u32, u32) {
        let at = to_idx(at_u32(self.view.data, inst));
        (at_u32(self.view.extra, at), at_u32(self.view.extra, at + 1))
    }

    // Vector and pair accesses never consume a fused SIB. Scalar accesses
    // handle it before this common displacement path.
    fn mem_base_disp(
        &self, buf: &mut cap::Vec<u8>, inst: usize, op: Op,
    ) -> Result<(XReg, i32), TierError> using alloc: Alloc<'_> {
        match at_fusion(self.fusion, inst) {
            X64Fusion::MemRspOff { off } => Ok((RSP, off)),
            X64Fusion::MemBaseOff { base, off, .. } => Ok((self.load_gpr(buf, base, R11)?, off)),
            X64Fusion::None | X64Fusion::Unreachable { .. } | X64Fusion::LeaAddScale { .. } | X64Fusion::MemSib { .. }
            | X64Fusion::CmpBr { .. } | X64Fusion::CarryBr | X64Fusion::TestImmBr { .. } | X64Fusion::CmpSelect { .. }
            | X64Fusion::Fma { .. } => {
                // A store carries its value before the address and displacement.
                let at = to_idx(at_u32(self.view.data, inst)) + usize::from(op == Op::Store);
                let base = self.load_gpr(buf, at_u32(self.view.extra, at), R11)?;
                Ok((base, at_u32(self.view.extra, at + 1).cast_signed()))
            }
        }
    }

    fn load_vec(&self, buf: &mut cap::Vec<u8>, v: u32, scratch: XReg) -> Result<XReg, TierError> using alloc: Alloc<'_> {
        let loc = at_loc(self.loc_of, to_idx(v));
        if let X64Loc::Xmm(r) = loc {
            return Ok(r);
        }
        let (slot, width) = loc.vec_spill().ok_or(TierError::Refused {
            tier: TIER, inst: Some(v), what: "expected x64 Vec",
        })?;
        width.load(buf, false, scratch, self.frame_reg, spill_off(self.spill_base, slot));
        Ok(scratch)
    }

    fn dst_vec(&self, inst: usize) -> Result<(XReg, Option<(u32, VecW)>), TierError> {
        let loc = at_loc(self.loc_of, inst);
        if let X64Loc::Xmm(r) = loc {
            return Ok((r, None));
        }
        let spill = loc.vec_spill();
        if spill.is_some() || loc == X64Loc::None {
            return Ok((XMM14, spill));
        }
        Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "expected x64 Vec dst" })
    }

    fn store_vec_spill(&self, buf: &mut cap::Vec<u8>, r: XReg, sp: Option<(u32, VecW)>) using alloc: Alloc<'_> {
        if let Some((s, vw)) = sp {
            vw.store(buf, false, r, self.frame_reg, spill_off(self.spill_base, s));
        }
    }

    fn store_gpr_spill(&self, buf: &mut cap::Vec<u8>, reg: XReg, spill: Option<u32>) using alloc: Alloc<'_> {
        if let Some(slot) = spill {
            x64::store_disp(&mut (&mut *buf, alloc), 8, reg, self.frame_reg, spill_off(self.spill_base, slot));
        }
    }

    fn store_fp_spill(&self, buf: &mut cap::Vec<u8>, double: bool, reg: XReg, spill: Option<u32>) using alloc: Alloc<'_> {
        if let Some(slot) = spill {
            x64::store_fp_disp(buf, double, reg, self.frame_reg, spill_off(self.spill_base, slot));
        }
    }

    pub(crate) fn narrow_x64(buf: &mut cap::Vec<u8>, r: XReg, bits: u32) using alloc: Alloc<'_> {
        match bits {
            1 => x64::alu_ri(&mut (&mut *buf, alloc), false, 4, r, 1), // and r32, 1
            8 => x64::movzx_b(buf, r, r),
            16 => x64::movzx_w(buf, r, r),
            32 => x64::mov_rr(&mut (&mut *buf, alloc), false, r, r),
            _ => {}
        }
    }

    pub(crate) fn extend_x64(buf: &mut cap::Vec<u8>, rd: XReg, rs: XReg, bits: u32, signed: bool) using alloc: Alloc<'_> {
        match (bits, signed) {
            (8, true) => x64::movsx_b(buf, rd, rs),
            (8, false) => x64::movzx_b(buf, rd, rs),
            (16, true) => x64::movsx_w(buf, rd, rs),
            (16, false) => x64::movzx_w(buf, rd, rs),
            _ => {
                copy_gpr(buf, true, rd, rs);
                let sh = u8_of(u64::from(64 - bits));
                x64::shift_ri(buf, true, 4, rd, sh);
                x64::shift_ri(buf, true, if signed { 7 } else { 5 }, rd, sh);
            }
        }
    }

    fn emit_cmp_x64(&self, buf: &mut cap::Vec<u8>, cond: IntCond, a: u32, bv: u32, op_ty: Ty) -> Result<(), TierError> using alloc: Alloc<'_> {
        let bits = op_ty.bits(64);
        let ra = self.load_gpr(buf, a, R10)?;
        let signed = crate::pass::is_signed(cond);
        if (bits == 64 || bits == 32) && at_opt(self.const_u64, to_idx(bv)) == Some(0) && matches!(cond, IntCond::Eq | IntCond::Ne) {
            x64::test_rr(&mut (&mut *buf, alloc), bits == 64, ra, ra);
        } else if let Some(imm) = at_opt(self.const_u64, to_idx(bv))
            .filter(|_| matches!(bits, 32 | 64))
            .and_then(|v| i32::try_from(v.cast_signed()).ok())
        {
            x64::alu_ri(&mut (&mut *buf, alloc), bits == 64, 7, ra, imm); // cmp ra, imm32
        } else if bits < 32 {
            let rb = self.load_gpr(buf, bv, R11)?;
            Self::extend_x64(buf, R10, ra, bits, signed);
            Self::extend_x64(buf, R11, rb, bits, signed);
            x64::alu_rr(&mut (&mut *buf, alloc), true, 0x39, R10, R11);
        } else {
            let rb = self.load_gpr(buf, bv, R11)?;
            x64::alu_rr(&mut (&mut *buf, alloc), bits != 32, 0x39, ra, rb);
        }
        Ok(())
    }

    fn emit_edge_x64(
        &self,
        buf: &mut cap::Vec<u8>,
        moves: &mut cap::Vec<(X64Loc, X64Loc)>,
        cw: &mut cap::Vec<(X64Loc, u64)>,
        tb: u32,
        astart: usize,
        alen: usize,
    ) -> Result<(), TierError> using alloc: Alloc<'_> {
        let tp = self.view.params(Block(tb));
        moves.clear();
        cw.clear();
        for k in 0..alen {
            let dst = at_loc(self.loc_of, tp.start + k);
            if dst == X64Loc::None {
                continue;
            }
            let sv = at_u32(self.view.extra, astart + k);
            let src = at_loc(self.loc_of, to_idx(sv));
            match dst {
                X64Loc::Gpr(_) | X64Loc::GprSpill(_) => {
                    if src == X64Loc::None {
                        let cval = at_opt(self.const_u64, to_idx(sv)).ok_or(TierError::Refused {
                            tier: TIER,
                            inst: Some(sv),
                            what: "missing const edge arg",
                        })?;
                        cw.push((dst, cval));
                    } else {
                        moves.push((dst, src));
                    }
                }
                X64Loc::Xmm(_) | X64Loc::XmmSpill(_) | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_) => moves.push((dst, src)),
                X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..) => {
                    if !queue_x64_pair(moves, dst, src) {
                        return Err(TierError::Refused { tier: TIER, inst: Some(sv), what: "invalid x64 pair edge argument" });
                    }
                }
                X64Loc::AsmSpill(_) => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(sv), what: "x86-64 block parameter of a multi-output asm" });
                }
                X64Loc::WideOvfSpill(_) => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(sv), what: "x86-64 block parameter of a wide overflow pair" });
                }
                X64Loc::None => {}
            }
        }
        emit_x64_copies(buf, moves, self.frame_reg, self.spill_base, self.move_width)?;
        // Constant destinations can overlap old sources now that all reads have drained.
        for &(dst, val) in cw.as_slice() {
            match dst {
                X64Loc::Gpr(r) => x64::mov_imm64(buf, r, val),
                X64Loc::GprSpill(s) => {
                    x64::mov_imm64(buf, R10, val);
                    x64::store_disp(&mut (&mut *buf, alloc), 8, R10, self.frame_reg, spill_off(self.spill_base, s));
                }
                X64Loc::None | X64Loc::Xmm(_) | X64Loc::XmmSpill(_) | X64Loc::VecSpill(_)
                | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_) | X64Loc::GprPair(..)
                | X64Loc::XmmPair(..) | X64Loc::PairSpill(..) | X64Loc::AsmSpill(_)
                | X64Loc::WideOvfSpill(_) => return Err(TierError::Refused {
                    tier: TIER, inst: None, what: "invalid x64 constant destination",
                }),
            }
        }
        Ok(())
    }
}

/// Telemetry returned by [`emit_opt_x64_with_stats`] (Rule 23 causal proof counters).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub(crate) struct X64EmitStats {
    /// `1` when `compute_fast_block_layout` (`O(V + E)` RPO) was used (`fast_mode == true`).
    pub fast_layout_hits: u32,
    /// `1` when Ext-TSP `compute_block_layout` was used (`fast_mode == false`).
    pub exttsp_layout_hits: u32,
    /// `1` when multi-instruction ISLE pattern fusion and 16B loop alignment were skipped (`fast_mode == true`).
    pub pattern_fusion_skipped: u32,
}

/// The x86 indexed descriptor uses a signed offset from Linux FS:[0].
/// SysV64 alone does not distinguish Linux from Darwin.
pub(super) fn require_x64_tls_target(view: View<'_>, os: blaze_tier::Os) -> Result<(), TierError> {
    if os == blaze_tier::Os::Linux {
        return Ok(());
    }
    if let Some(inst) = (0..view.len()).find(|&i| view.op(i) == Op::TlsAddr) {
        return Err(TierError::Refused {
            tier: TIER,
            inst: Some(u32_of(inst)),
            what: "x86-64 indexed TLS requires Linux FS:[0]",
        });
    }
    Ok(())
}

/// Emits native x86-64 (SysV64 / Win64) machine code for verified, optimized `view`.
/// When `fast_mode == true` (`EmitProfile::Fast` / mega-functions), uses `O(V + E)` RPO block
/// layout (`compute_fast_block_layout`), skips `O(B^2)` loop-depth accumulation and 16B loop-header
/// alignment, and skips multi-instruction ISLE pattern fusion while preserving 100% SysV64/Win64
/// ABI and runtime semantics.
pub(crate) fn emit_opt_x64<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    features: u64,
    fast_mode: bool,
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    emit_opt_x64_with_stats(view, names, call_mode, features, fast_mode, alloc).map(|(em, _)| em)
}

/// [`emit_opt_x64`] with causal layout/fusion telemetry ([`X64EmitStats`]).
pub(crate) fn emit_opt_x64_with_stats<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    features: u64,
    fast_mode: bool,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, X64EmitStats), TierError> {
    emit_opt_x64_inner(view, names, call_mode, features, fast_mode, None, None, StackProtectorMode::None, &[], alloc)
}

pub(super) fn emit_opt_x64_with_stack_protector<'a>(
    view: &View<'_>, names: &dyn Names, features: u64, fast_mode: bool,
    mode: StackProtectorMode, ordinals: &[u32], alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    // Only record emission resolves source placeholders. Raw emitters must never expose them.
    emit_opt_x64_inner(*view, names, CallMode::GotSlot, features, fast_mode, None, None, mode, ordinals, alloc)
        .map(|(emitted, _)| emitted)
}

/// Emits native x86-64 machine code using optional PGO branch weights
/// `branch_weights(src_block, then_target) -> Option<(taken, not_taken)>` to drive `Ext-TSP`
/// basic-block layout (`compute_block_layout_with_pgo`).
#[cfg_attr(not(test), expect(dead_code, reason = "ready for Wave 2 BPG2 wiring in opt/mod.rs"))]
pub(crate) fn emit_opt_x64_with_pgo<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    features: u64,
    branch_weights: Option<&dyn Fn(usize, usize) -> Option<(u64, u64)>>,
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    emit_opt_x64_inner(view, names, call_mode, features, false, branch_weights, None, StackProtectorMode::None, &[], alloc).map(|(em, _)| em)
}

/// Emits native x86-64 machine code using an optional persisted `BPG2` profile (`Bpg2View`,
/// `Bpg2BodyKey`) to drive `Ext-TSP` basic-block layout, remapping `br_inst` indices through
/// `reorder_blocks_rpo` when the input CFG was not already dominator-ordered.
#[cfg_attr(not(test), expect(dead_code, reason = "ready for Wave 2 BPG2 wiring in opt/mod.rs"))]
pub(crate) fn emit_opt_x64_with_bpg2<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    features: u64,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    emit_opt_x64_inner(view, names, call_mode, features, false, None, bpg2, StackProtectorMode::None, &[], alloc).map(|(em, _)| em)
}

#[expect(clippy::too_many_arguments, reason = "internal x86-64 emitter taking explicit fast_mode, PGO, BPG2, and allocator")]
fn emit_opt_x64_inner<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    features: u64,
    fast_mode: bool,
    branch_weights: Option<&dyn Fn(usize, usize) -> Option<(u64, u64)>>,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    stack_protector: StackProtectorMode,
    ordinals: &[u32],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, X64EmitStats), TierError> {
    if (view.head.attrs & blaze_lir::func::FnAttrs::NAKED) != 0 {
        if view.head.ptr_bits != 64 || view.blocks() == 0 {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "non-64-bit or empty x86-64 naked func" });
        }
        let mut out = Emitted::new_in(alloc);
        out.is_x86_64 = true;
        let mut effects = asm::AsmEffects::default();
        let mut code = guard_scratch(cap::Vec::new(), alloc);
        let range = view.block(Block(0));
        for inst in view.params(Block(0)).end..range.end {
            if view.op(inst) == Op::Asm {
                effects.merge(with alloc = alloc { asm::emit_naked(&view, names, call_mode, &mut out, &mut code.0, inst)? });
            } else if view.op(inst) == Op::Unreachable {
                break;
            } else {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "an instruction other than `naked_asm!` in a `#[unsafe(naked)]` x86-64 function",
                });
            }
        }
        effects.record(&mut out);
        blaze_own::swap_linear(&mut out.code, &mut code.0);
        return Ok((
            out,
            X64EmitStats {
                fast_layout_hits: 0,
                exttsp_layout_hits: 0,
                pattern_fusion_skipped: 0,
            },
        ));
    }

    let has_bmi2 = features & blaze_tier::Machine::BMI2 != 0;
    let has_fma = features & blaze_tier::Machine::FMA != 0;
    let has_avx2 = features & blaze_tier::Machine::AVX2 != 0;
    let has_avx512 = features & blaze_tier::Machine::AVX512 != 0;
    // Machine has no standalone SSE4.1 bit. Use the vector levels that include it.
    let has_sse41 = has_avx2 || has_avx512;
    let (func_abi, entry_carry) = check_x64_subset(&view, has_fma, has_avx2, has_avx512)?;

    // Canonicalize into dominator-respecting RPO order before linear-interval register allocation.
    let rpo_owned = blaze_lir::coldsplit::reorder_blocks_rpo(view, alloc)
        .map_err(|error| super::MidendError::Pass { pass: super::MidendPass::ReorderBlocksRpo, error }.into_tier())?;
    let view = rpo_owned.as_ref().map_or(view, |r| r.func().view());
    let old_inst_of_new = rpo_owned.as_ref().map(|r| r.old_inst_of_new());

    // Keep every refusal in RPO coordinates until it crosses this scope.
    BrandedAlloc::scope(alloc, |balloc| -> Result<(Emitted<'a>, X64EmitStats), TierError> {
    let func_sig = view.sig(SigId(view.head.sig));

    let len = view.len();
    let uses_sdot_ymm = has_avx2
        && (0..len).any(|i| {
            if view.op(i) != Op::TargetIntrinsic {
                return false;
            }
            let at = to_idx(at_u32(view.data, i));
            let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
            name == b"blaze.neon.sdot" || name == b"blaze.neon.udot"
        });
    // A parallel-copy cycle may save a full block argument in the scratch register.
    // A YMM copy would discard the upper half of a native ZMM argument.
    let move_width = if has_avx512 && (0..len).any(|i| is_vec512_ty(ty_at(view.tys, i)).is_some()) {
        VecW::W512
    } else if uses_sdot_ymm || (has_avx2 && (0..len).any(|i| is_vec256_ty(ty_at(view.tys, i)).is_some())) {
        VecW::W256
    } else {
        VecW::W128
    };
    let blocks = view.blocks();
    // Leave the vector empty for functions without a personality. A cleanup
    // call must stay in this frame so that a second exception terminates.
    let mut cleanup = guard_scratch(cap::Vec::new(), alloc);
    if (0..blocks).any(|b| view.block_kind(Block(u32_of(b))).is_landing()) {
        with alloc = alloc { cleanup.0.resize(blocks, false); }
        super::misel::mark_cleanup_blocks(&view, cleanup.as_mut_slice(), |_| true, alloc)?;
    }
    let mut tail_calls = detect_tail_calls_x64(&view, call_mode == CallMode::DirectBl, alloc);
    let func_has_stack_or_byval = x64_named_args(&view, func_sig, func_abi).2 > 0
        || func_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval));
    for inst in 0..len {
        let op = view.op(inst);
        if matches!(op, Op::Call | Op::CallIndirect) && at_bool(tail_calls.as_slice(), inst) {
            let at = to_idx(at_u32(view.data, inst));
            let call_sig = view.sig(SigId(at_u32(view.extra, at + 1)));
            let call_abi = X64Abi::admitted_call(call_sig.conv, inst)?;
            let call_has_stack_or_byval = x64_call_stacked_bytes(&view, inst, call_sig, call_abi)? > 0
                || call_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval));
            if !cleanup.is_empty() || func_has_stack_or_byval || call_has_stack_or_byval {
                set_at(tail_calls.as_mut_slice(), inst, false);
            }
        }
    }
    let stats = X64EmitStats {
        fast_layout_hits: u32::from(fast_mode),
        exttsp_layout_hits: u32::from(!fast_mode),
        pattern_fusion_skipped: u32::from(fast_mode),
    };
    let mut block_order = if fast_mode {
        compute_fast_block_layout(&view, alloc)
    } else if let Some(cb) = branch_weights {
        compute_block_layout_with_pgo(&view, Some(cb), alloc)
    } else if let Some((profile, body)) = bpg2 {
        let cb = |src_block: usize, _then_target: usize| -> Option<(u64, u64)> {
            if src_block >= view.blocks() {
                return None;
            }
            let term = view.terminator(Block(u32_of(src_block)));
            if view.op(term) != Op::Br {
                return None;
            }
            let orig_inst = match old_inst_of_new {
                Some(map) => *map.get(term)?,
                None => term,
            };
            profile.branch_counts(body, u32_of(orig_inst))
        };
        compute_block_layout_with_pgo(&view, Some(&cb), alloc)
    } else {
        compute_block_layout(&view, alloc)
    };

    // Precompute outgoing call area size (Win64 32B home space + max stacked outgoing args)
    // and Win64 caller-local `ParamKind::Byval` copy area.
    let mut max_outgoing_bytes = 0u64;
    let mut max_win64_byval_bytes = 0u64;
    for inst in 0..len {
        let op = view.op(inst);
        if (matches!(op, Op::Call | Op::CallIndirect) && !at_bool(tail_calls.as_slice(), inst))
            || matches!(op, Op::Invoke | Op::InvokeIndirect)
        {
            let at = to_idx(at_u32(view.data, inst));
            let call_sig = view.sig(SigId(at_u32(view.extra, at + 1)));
            let call_abi = X64Abi::admitted_call(call_sig.conv, inst)?;
            let stacked = u64::from(x64_call_stacked_bytes(&view, inst, call_sig, call_abi)?);
            let shadow = u64::try_from(call_abi.shadow_bytes()).unwrap_or(0);
            max_outgoing_bytes = max_outgoing_bytes.max(shadow + stacked);
            max_win64_byval_bytes = max_win64_byval_bytes.max(x64_win64_byval_bytes(&view, call_sig, call_abi)?);
        } else if (matches!(op, Op::Memcpy | Op::Memset | Op::Memmove | Op::Memcmp) && x64_bulk_needs_call(&view, inst))
            // Inline assembly can issue a call. Its Win64 home slots must not
            // overlap locals, spills or the nonvolatile XMM save area.
            || matches!(op, Op::Frem | Op::Resume | Op::Asm)
        {
            let shadow = u64::try_from(func_abi.shadow_bytes()).unwrap_or(0);
            max_outgoing_bytes = max_outgoing_bytes.max(shadow);
        }
    }
    let has_dyn_alloca = (0..len)
        .any(|i| matches!(view.op(i), Op::DynAlloca | Op::StackSave | Op::StackRestore));
    let win64_byval_base_u64 = align_u64(max_outgoing_bytes, 16).ok_or(FRAME_OVERFLOW)?;
    let Ok(win64_byval_base) = i32::try_from(win64_byval_base_u64) else {
        return Err(FRAME_OVERFLOW);
    };
    let slot_base = win64_byval_base_u64.checked_add(max_win64_byval_bytes)
        .and_then(|end| align_u64(end, 16)).ok_or(FRAME_OVERFLOW)?;
    // Each dynamic allocation must leave both the argument slots and the Win64
    // caller-owned aggregate copies below the returned pointer.
    let Ok(outgoing_bytes) = i32::try_from(slot_base) else {
        return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 outgoing frame exceeds i32" });
    };

    // 0. Layout local stack slots at `[rsp + slot_base..spill_base]`.
    //    Pack disjoint slot lifetimes when raw slots exceed 1 KiB so `EmitProfile::Fast`
    //    (which skips mid-end SROA) stays compact on large dispatchers.
    let raw_slot_bytes: u64 = view.slots.iter().map(|s| u64::from(s.size)).sum();
    let (slot_at, slot_cursor) = if view.slots.len() > 1
        && raw_slot_bytes > 1024
        && view.slots.iter().all(|s| s.align <= 12)
    {
        const X64_FRAME_LIMIT: u64 = 0x7fff_ffff;
        let packed = crate::pass::frame::pack_slots(view, slot_base, X64_FRAME_LIMIT, alloc)
            .map_err(|err| super::slot_error(TIER, err))?;
        let mut packed_slots = with alloc = alloc { scratch_vec(cap::Vec::<i32>::with_capacity(packed.slot_at.len())) };
        for &off in packed.slot_at.as_slice() {
            let Ok(off_i32) = i32::try_from(off) else {
                return Err(FRAME_OVERFLOW);
            };
            with alloc = alloc { packed_slots.0.push(off_i32); }
        }
        (packed_slots, packed.end)
    } else {
        let mut linear_cursor = slot_base;
        let mut linear_slots = with alloc = alloc { scratch_vec(cap::Vec::<i32>::with_capacity(view.slots.len())) };
        for slot in view.slots {
            let align = 1u64 << slot.align.min(12);
            linear_cursor = align_u64(linear_cursor, align).ok_or(FRAME_OVERFLOW)?;
            let Ok(off) = i32::try_from(linear_cursor) else {
                return Err(FRAME_OVERFLOW);
            };
            with alloc = alloc { linear_slots.0.push(off); }
            linear_cursor += u64::from(slot.size);
        }
        (linear_slots, linear_cursor)
    };
    let Ok(spill_base) = i32::try_from(align_u64(slot_cursor, 8).ok_or(FRAME_OVERFLOW)?) else {
        return Err(FRAME_OVERFLOW);
    };

    // 1. Precompute block ownership, use counts, constants, and loop depths (single-slab SoAs).
    let mut inst_soa = LinearGuard::new(
        X64InstTable::from_elem_in(
            balloc,
            X64InstRow {
                inst_block: 0,
                use_count: 0,
                const_u64: None,
                fusion: X64Fusion::None,
                flags: 0,
                slot_folded: 0,
                imm_uses: 0,
                last_use: 0,
                use_weight: 0,
                loc_of: X64Loc::None,
                hint: u8::MAX,
                phi_partner: u32::MAX,
            },
            len,
        ),
        |v| v.free(balloc),
    );
    let mut blk_soa = LinearGuard::new(
        X64BlockTable::from_elem_in(
            balloc,
            X64BlockRow { depth: 0, is_loop_header: false, byte_off: 0 },
            blocks,
        ),
        |v| v.free(balloc),
    );
    let entry_params = view.params(Block(0));
    let sret_param: Option<usize> = func_sig
        .params
        .iter()
        .enumerate()
        .find_map(|(k, p)| (ParamKind::from_byte(p.kind) == Some(ParamKind::Sret)).then_some(entry_params.start + k))
        .filter(|&p| p < entry_params.end);
    let mut call_sites = LinearGuard::new(
        BrandedVec::<(usize, X64Abi)>::with_capacity_in(balloc, (len / 16).min(blocks.saturating_mul(2))),
        |v| v.free(balloc),
    );
    let mut used_callee = [false; 16];
    let mut used_callee_xmm = [false; 16];
    let mut num_spills = 0u32;

    {
        let (
            inst_block,
            use_count,
            const_u64,
            fusion,
            inst_flags,
            slot_folded,
            imm_uses,
            last_use,
            use_weight,
            loc_of,
            hint,
            phi_partner,
        ) = inst_soa.columns_mut();
        let (block_depth, is_loop_header, _block_byte_off) = blk_soa.columns_mut();

        for i in 0..len {
            set_at(const_u64, i, extract_const_u64(&view, i));
            set_at(last_use, i, i);
            if !ordinals.is_empty() && view.op(i) == Op::Unreachable {
                let old = match old_inst_of_new {
                    Some(map) => *map.get(i).ok_or(TierError::Refused {
                        tier: TIER, inst: None, what: "missing x86-64 instruction mapping",
                    })?,
                    None => i,
                };
                let ordinal = *ordinals.get(old).ok_or(TierError::Refused {
                    tier: TIER, inst: Some(u32_of(i)), what: "missing x86-64 trap ordinal",
                })?;
                if ordinal != u32::MAX {
                    set_at(fusion, i, X64Fusion::Unreachable { ordinal });
                }
            }
        }
        let depth_len = if fast_mode { 0 } else { blocks.saturating_add(1) };
        let mut depth_delta = LinearGuard::new(
            BrandedVec::from_elem_in(balloc, 0i64, depth_len),
            |v| v.free(balloc),
        );
        for b in 0..blocks {
            let b_u32 = u32_of(b);
            for inst in view.block(Block(b_u32)) {
                set_at(inst_block, inst, b_u32);
                lir_helpers::for_each_use(&view, inst, |v| {
                    let vi = to_idx(v);
                    if vi < len {
                        inc_sat_u32(use_count, vi);
                    }
                });
            }
            if !fast_mode {
                let term = view.terminator(Block(b_u32));
                lir_helpers::for_each_edge(&view, term, |tb, _, _| {
                    let tbi = to_idx(tb);
                    if tbi <= b {
                        set_at(is_loop_header, tbi, true);
                        if let Some(s) = depth_delta.get_mut(tbi) {
                            *s += 1;
                        }
                        if let Some(e) = depth_delta.get_mut(b + 1) {
                            *e -= 1;
                        }
                    }
                });
            }
        }
        if !fast_mode {
            let mut running = 0i64;
            for b in 0..blocks {
                running += depth_delta.get(b).copied().unwrap_or(0);
                set_at(block_depth, b, u32::try_from(running).unwrap_or(u32::MAX));
            }
        }

        // 2. ISLE-style x86-64 pattern fusion (`lea [a + b*scale]`, SIB `[base + idx*scale]`,
        //    `cmp+jcc`, `cmp+cmovcc`, `fma`). In `fast_mode`, keep only `O(N)` `SlotAddr` ->
        //    `[rsp + off]` direct folding and skip multi-instruction pattern matching.
        if fast_mode {
            for inst in 0..len {
                let op = view.op(inst);
                if matches!(op, Op::Load | Op::Store) {
                    let at = to_idx(at_u32(view.data, inst));
                    let (ptr, off) = if op == Op::Load {
                        (at_u32(view.extra, at), at_u32(view.extra, at + 1).cast_signed())
                    } else {
                        (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2).cast_signed())
                    };
                    let pi = to_idx(ptr);
                    if !has_dyn_alloca && view.op(pi) == Op::SlotAddr {
                        if let Some(total) = at_i32(slot_at.as_slice(), to_idx(at_u32(view.data, pi))).checked_add(off) {
                            set_at(fusion, inst, X64Fusion::MemRspOff { off: total });
                            inc_u32(slot_folded, pi);
                        }
                    }
                }
            }
        } else {
        for inst in 0..len {
            let op = view.op(inst);
            let ty = ty_at(view.tys, inst);
            let bits = if ty == Ty::NONE
                || is_fp_ty(ty).is_some()
                || is_x64_vec_ty(ty, has_avx2, has_avx512).is_some()
                || is_vec_mask_ty(ty).is_some()
            {
                0
            } else {
                ty.bits(64)
            };
            let b = at_u32(inst_block, inst);
            match op {
                Op::Add if bits == 64 || bits == 32 => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let try_sh = |flags: &[u8], sh: u32, other: u32| -> Option<(u32, u32, u8, u32)> {
                        let si = to_idx(sh);
                        if at_u32(use_count, si) == 1
                            && at_u32(inst_block, si) == b
                            && view.op(si) == Op::Shl
                            && !has_flag(flags, si, X64_SKIP_EMIT)
                        {
                            let sat = to_idx(at_u32(view.data, si));
                            let sb = at_u32(view.extra, sat);
                            let sk = at_u32(view.extra, sat + 1);
                            if let Some(k) = at_opt(const_u64, to_idx(sk)).filter(|&k| (1..=3).contains(&k)) {
                                return Some((other, sb, u8_of(k), sk));
                            }
                        }
                        None
                    };
                    if let Some((a, sb, sc, sk)) = try_sh(inst_flags, rhs, lhs) {
                        set_at(fusion, inst, X64Fusion::LeaAddScale { a, b: sb, scale_log2: sc, imm_inst: sk });
                        set_flag(inst_flags, to_idx(rhs), X64_SKIP_EMIT, true);
                    } else if let Some((a, sb, sc, sk)) = try_sh(inst_flags, lhs, rhs) {
                        set_at(fusion, inst, X64Fusion::LeaAddScale { a, b: sb, scale_log2: sc, imm_inst: sk });
                        set_flag(inst_flags, to_idx(lhs), X64_SKIP_EMIT, true);
                    }
                }
                Op::Load | Op::Store => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (ptr, off, access_ty) = if op == Op::Load {
                        (at_u32(view.extra, at), at_u32(view.extra, at + 1).cast_signed(), ty)
                    } else {
                        let v = at_u32(view.extra, at);
                        (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2).cast_signed(), ty_at(view.tys, to_idx(v)))
                    };
                    let is_i128_mem = is_i128_ty(access_ty);
                    let (bytes, allow_sib) = if small_vec_ty(access_ty).is_some() {
                        (u8_of(access_ty.bits(64) / 8), false)
                    } else if let Some((_, _, vw)) = is_x64_vec_ty(access_ty, has_avx2, has_avx512) {
                        let b = match vw {
                            VecW::W128 => 16u8,
                            VecW::W256 => 32u8,
                            VecW::W512 => 64u8,
                        };
                        (b, false)
                    } else if is_i128_mem || access_ty == Ty::F128 {
                        (16u8, false)
                    } else {
                        let b = mem_bytes_of(access_ty)
                            .ok_or(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 mem type" })?
                            .0;
                        (b, true)
                    };
                    let pi = to_idx(ptr);
                    let pop = view.op(pi);
                    if !has_dyn_alloca && pop == Op::SlotAddr {
                        if let Some(total) = at_i32(slot_at.as_slice(), to_idx(at_u32(view.data, pi)))
                            .checked_add(off)
                            .filter(|&total| !is_i128_mem || total.checked_add(8).is_some())
                        {
                            set_at(fusion, inst, X64Fusion::MemRspOff { off: total });
                            inc_u32(slot_folded, pi);
                            continue;
                        }
                    }
                    if at_u32(use_count, pi) == 1 && at_u32(inst_block, pi) == b && !has_flag(inst_flags, pi, X64_SKIP_EMIT) {
                        if pop == Op::PtrAdd || (pop == Op::Add && ty_at(view.tys, pi).bits(64) == 64) {
                            if let X64Fusion::LeaAddScale { a: base, b: idx, scale_log2, imm_inst } = at_fusion(fusion, pi) {
                                if allow_sib && off == 0 && (1u8 << scale_log2) == bytes {
                                    set_at(fusion, inst, X64Fusion::MemSib { base, idx, scale_log2, shift_imm: imm_inst });
                                    set_flag(inst_flags, pi, X64_SKIP_EMIT, true);
                                    continue;
                                }
                            } else if at_fusion(fusion, pi) == X64Fusion::None {
                                let pat = to_idx(at_u32(view.data, pi));
                                let (l, r) = (at_u32(view.extra, pat), at_u32(view.extra, pat + 1));
                                if let Some(cv) = x64_displacement(&view, const_u64, to_idx(r)) {
                                    if let Some(total) = cv
                                        .checked_add(off)
                                        .filter(|&total| !is_i128_mem || total.checked_add(8).is_some())
                                    {
                                        set_at(fusion, inst, X64Fusion::MemBaseOff { base: l, off: total, imm_inst: r });
                                        set_flag(inst_flags, pi, X64_SKIP_EMIT, true);
                                        continue;
                                    }
                                } else if allow_sib && off == 0 && pop == Op::PtrAdd {
                                    let ri = to_idx(r);
                                    let want_sc = u8_of(bytes.trailing_zeros());
                                    // A narrow shift wraps before sign extension, unlike a 64-bit SIB.
                                    if ty_at(view.tys, ri).bits(64) == 64
                                        && (1..=3).contains(&want_sc)
                                        && at_u32(use_count, ri) == 1
                                        && at_u32(inst_block, ri) == b
                                        && view.op(ri) == Op::Shl
                                        && !has_flag(inst_flags, ri, X64_SKIP_EMIT)
                                    {
                                        let sat = to_idx(at_u32(view.data, ri));
                                        let idx = at_u32(view.extra, sat);
                                        let sk = at_u32(view.extra, sat + 1);
                                        if at_opt(const_u64, to_idx(sk)) == Some(u64::from(want_sc)) {
                                            set_at(fusion, inst, X64Fusion::MemSib { base: l, idx, scale_log2: want_sc, shift_imm: sk });
                                            set_flag(inst_flags, pi, X64_SKIP_EMIT, true);
                                            set_flag(inst_flags, ri, X64_SKIP_EMIT, true);
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Op::Br => {
                    let at = to_idx(at_u32(view.data, inst));
                    let cv = to_idx(at_u32(view.extra, at));
                    let call = if view.op(cv) == Op::Project {
                        view.operands(cv).value().index()
                    } else {
                        cv
                    };
                    if at_u32(use_count, cv) == 1 && matches!(view.op(call), Op::Call | Op::CallIndirect) {
                        let row = to_idx(at_u32(view.data, call));
                        let sig = view.sig(SigId(at_u32(view.extra, row + 1)));
                        let value_used = call != cv && at_u32(use_count, call) == 2;
                        // MOVZX and MOV preserve CF. Narrowing a live i1 uses AND.
                        let masks_value = value_used && sig.rets.first().is_some_and(|r| Ty(r.ty) == Ty::I1);
                        if Conv::from_byte(sig.conv) == Some(Conv::BlazeResult) && !masks_value
                            && super::lir_helpers::result_branch(&view, use_count, call, sig.rets.len()) == Some(u32_of(cv))
                        {
                            set_at(fusion, inst, X64Fusion::CarryBr);
                            set_at(fusion, call, X64Fusion::CarryBr);
                            set_flag(inst_flags, call, X64_RESULT_IN_CF, !value_used);
                            if cv != call {
                                set_flag(inst_flags, cv, X64_SKIP_EMIT, true);
                            }
                        }
                    }
                    if at_u32(use_count, cv) == 1 && at_u32(inst_block, cv) == b && view.op(cv) == Op::Icmp && !has_flag(inst_flags, cv, X64_SKIP_EMIT) {
                        let cat = to_idx(at_u32(view.data, cv));
                        if let Some(cond) = IntCond::from_word(at_u32(view.extra, cat)) {
                            let (a, bv) = (at_u32(view.extra, cat + 1), at_u32(view.extra, cat + 2));
                            let op_ty = ty_at(view.tys, to_idx(a));
                            if is_i128_ty(op_ty) {
                                continue;
                            }
                            let bits = op_ty.bits(64);
                            // Fuse `br(icmp(eq/ne, and(x, imm32), 0))` into `test x, imm32; jz/jnz`!
                            let ai = to_idx(a);
                            if (bits == 64 || bits == 32)
                                && matches!(cond, IntCond::Eq | IntCond::Ne)
                                && at_opt(const_u64, to_idx(bv)) == Some(0)
                                && at_u32(use_count, ai) == 1
                                && at_u32(inst_block, ai) == b
                                && view.op(ai) == Op::And
                                && !has_flag(inst_flags, ai, X64_SKIP_EMIT)
                            {
                                let aat = to_idx(at_u32(view.data, ai));
                                let (al, ar) = (at_u32(view.extra, aat), at_u32(view.extra, aat + 1));
                                let mask_pair = if at_opt(const_u64, to_idx(ar)).is_some_and(|v| i32::try_from(v.cast_signed()).is_ok()) {
                                    Some((al, ar))
                                } else if at_opt(const_u64, to_idx(al)).is_some_and(|v| i32::try_from(v.cast_signed()).is_ok()) {
                                    Some((ar, al))
                                } else {
                                    None
                                };
                                if let Some((val, mask_imm)) = mask_pair {
                                    set_at(
                                        fusion,
                                        inst,
                                        X64Fusion::TestImmBr {
                                            val,
                                            mask_imm,
                                            zero_inst: bv,
                                            w64: bits == 64,
                                            on_nonzero: cond == IntCond::Ne,
                                        },
                                    );
                                    set_flag(inst_flags, cv, X64_SKIP_EMIT, true);
                                    set_flag(inst_flags, ai, X64_SKIP_EMIT, true);
                                    continue;
                                }
                            }
                            set_at(fusion, inst, X64Fusion::CmpBr { cond, a, b: bv, op_ty });
                            set_flag(inst_flags, cv, X64_SKIP_EMIT, true);
                        }
                    }
                }
                Op::Fadd if has_fma => {
                    let fl = Flags(at_u8(view.flags, inst));
                    let is_fp_or_vfp = is_fp_ty(ty).is_some() || is_x64_vec_ty(ty, has_avx2, has_avx512).is_some_and(|(_, vfp, _)| vfp);
                    if is_fp_or_vfp && fl.contains(Flags::CONTRACT) {
                        let at = to_idx(at_u32(view.data, inst));
                        let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                        let try_mul = |flags: &[u8], m: u32, acc: u32| -> Option<(u32, u32, u32)> {
                            let mi = to_idx(m);
                            if at_u32(use_count, mi) == 1
                                && at_u32(inst_block, mi) == b
                                && view.op(mi) == Op::Fmul
                                && Flags(at_u8(view.flags, mi)).contains(Flags::CONTRACT)
                                && !has_flag(flags, mi, X64_SKIP_EMIT)
                            {
                                let mat = to_idx(at_u32(view.data, mi));
                                return Some((at_u32(view.extra, mat), at_u32(view.extra, mat + 1), acc));
                            }
                            None
                        };
                        if let Some((a, mb, acc)) = try_mul(inst_flags, rhs, lhs) {
                            set_at(fusion, inst, X64Fusion::Fma { a, b: mb, acc });
                            set_flag(inst_flags, to_idx(rhs), X64_SKIP_EMIT, true);
                        } else if let Some((a, mb, acc)) = try_mul(inst_flags, lhs, rhs) {
                            set_at(fusion, inst, X64Fusion::Fma { a, b: mb, acc });
                            set_flag(inst_flags, to_idx(lhs), X64_SKIP_EMIT, true);
                        }
                    }
                }
                Op::Select if is_x64_vec_ty(ty, has_avx2, has_avx512).is_none() && !is_i128_ty(ty) => {
                    let at = to_idx(at_u32(view.data, inst));
                    let cv = to_idx(at_u32(view.extra, at));
                    if is_fp_ty(ty).is_none()
                        && at_u32(use_count, cv) == 1
                        && at_u32(inst_block, cv) == b
                        && view.op(cv) == Op::Icmp
                        && !has_flag(inst_flags, cv, X64_SKIP_EMIT)
                    {
                        let cat = to_idx(at_u32(view.data, cv));
                        if let Some(cond) = IntCond::from_word(at_u32(view.extra, cat)) {
                            let (a, bv) = (at_u32(view.extra, cat + 1), at_u32(view.extra, cat + 2));
                            let op_ty = ty_at(view.tys, to_idx(a));
                            if !is_i128_ty(op_ty) {
                                set_at(fusion, inst, X64Fusion::CmpSelect { cond, a, b: bv, op_ty });
                                set_flag(inst_flags, cv, X64_SKIP_EMIT, true);
                            }
                        }
                    }
                }
                Op::Jump | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
                | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
                | Op::Cancelled | Op::GpuDiscard | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
                | Op::Asm | Op::TlsAddr | Op::Frem | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
                | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
                | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::GpuBarrier | Op::Udiv
                | Op::Sdiv | Op::Urem | Op::Srem | Op::DynAlloca | Op::StackRestore | Op::Param | Op::Iconst
                | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
                | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl
                | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat
                | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
                | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
                | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap
                | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
                | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast
                | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum
                | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
                | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume
                | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
                | Op::DataAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Splat | Op::Extract
                | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
                | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
                | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
                | Op::Bitmask | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
                | Op::AddrSpaceCast | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample
                | Op::RayQuery | Op::StackSave => {}
            }
        }
        }
        for inst in 0..len {
            if view.op(inst) == Op::SlotAddr && at_u32(use_count, inst) > 0 && at_u32(slot_folded, inst) == at_u32(use_count, inst) {
                set_flag(inst_flags, inst, X64_SKIP_EMIT, true);
            }
        }

        // Fold constants consumed exclusively in immediate positions.
        let fits_i32 = |v: u64| i32::try_from(v.cast_signed()).is_ok();
        for inst in 0..len {
            if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                continue;
            }
            match at_fusion(fusion, inst) {
                X64Fusion::LeaAddScale { imm_inst, .. } | X64Fusion::MemBaseOff { imm_inst, .. } => {
                    inc_u32(imm_uses, to_idx(imm_inst));
                }
                X64Fusion::MemSib { shift_imm, .. } => {
                    inc_u32(imm_uses, to_idx(shift_imm));
                }
                X64Fusion::TestImmBr { mask_imm, zero_inst, .. } => {
                    inc_u32(imm_uses, to_idx(mask_imm));
                    inc_u32(imm_uses, to_idx(zero_inst));
                }
                X64Fusion::CmpBr { b: bv, op_ty, .. } | X64Fusion::CmpSelect { b: bv, op_ty, .. } => {
                    if (op_ty.bits(64) == 64 || op_ty.bits(64) == 32) && at_opt(const_u64, to_idx(bv)).is_some_and(fits_i32) {
                        inc_u32(imm_uses, to_idx(bv));
                    }
                }
                X64Fusion::Unreachable { .. } | X64Fusion::MemRspOff { .. } | X64Fusion::Fma { .. }
                | X64Fusion::CarryBr => {}
                X64Fusion::None => {
                    let op = view.op(inst);
                    let ty = ty_at(view.tys, inst);
                    let bits = if ty == Ty::NONE || is_fp_ty(ty).is_some() { 0 } else { ty.bits(64) };
                    match op {
                        Op::Add | Op::And | Op::Or | Op::Xor | Op::Mul => {
                            let at = to_idx(at_u32(view.data, inst));
                            let (l, r) = (to_idx(at_u32(view.extra, at)), to_idx(at_u32(view.extra, at + 1)));
                            if at_opt(const_u64, r).is_some_and(fits_i32) {
                                inc_u32(imm_uses, r);
                            } else if at_opt(const_u64, l).is_some_and(fits_i32) {
                                inc_u32(imm_uses, l);
                            }
                        }
                        Op::PtrAdd => {
                            let at = to_idx(at_u32(view.data, inst));
                            let r = to_idx(at_u32(view.extra, at + 1));
                            if x64_displacement(&view, const_u64, r).is_some() {
                                inc_u32(imm_uses, r);
                            }
                        }
                        Op::Sub => {
                            let at = to_idx(at_u32(view.data, inst));
                            let r = to_idx(at_u32(view.extra, at + 1));
                            if at_opt(const_u64, r).is_some_and(fits_i32) {
                                inc_u32(imm_uses, r);
                            }
                        }
                        Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr if bits == 64 || bits == 32 => {
                            let at = to_idx(at_u32(view.data, inst));
                            let r = to_idx(at_u32(view.extra, at + 1));
                            if at_opt(const_u64, r).is_some() {
                                inc_u32(imm_uses, r);
                            }
                        }
                        Op::Udiv if bits == 64 => {
                            let at = to_idx(at_u32(view.data, inst));
                            let r = to_idx(at_u32(view.extra, at + 1));
                            if at_opt(const_u64, r).and_then(compute_magic_udiv64).is_some() {
                                inc_u32(imm_uses, r);
                            }
                        }
                        Op::Icmp => {
                            let at = to_idx(at_u32(view.data, inst));
                            let (a, bv) = (to_idx(at_u32(view.extra, at + 1)), to_idx(at_u32(view.extra, at + 2)));
                            let ab = ty_at(view.tys, a).bits(64);
                            if (ab == 64 || ab == 32) && at_opt(const_u64, bv).is_some_and(fits_i32) {
                                inc_u32(imm_uses, bv);
                            }
                        }
                        Op::Memcpy | Op::Memset => {
                            let at = to_idx(at_u32(view.data, inst));
                            let len_v = to_idx(at_u32(view.extra, at + 2));
                            if at_opt(const_u64, len_v).is_some_and(|n| n <= OPT_X64_BULK_INLINE_MOST) {
                                inc_u32(imm_uses, len_v);
                            }
                        }
                        Op::Memmove => {
                            let at = to_idx(at_u32(view.data, inst));
                            let len_v = to_idx(at_u32(view.extra, at + 2));
                            if at_opt(const_u64, len_v).is_some_and(|n| n <= OPT_X64_MEMMOVE_INLINE_MOST) {
                                inc_u32(imm_uses, len_v);
                            }
                        }
                        Op::Memcmp => {
                            let at = to_idx(at_u32(view.data, inst));
                            let len_v = to_idx(at_u32(view.extra, at + 2));
                            if at_opt(const_u64, len_v).is_some_and(|n| matches!(n, 0 | 1 | 2 | 4 | 8)) {
                                inc_u32(imm_uses, len_v);
                            }
                        }
                        Op::Return => {
                            if entry_carry {
                                let at = to_idx(at_u32(view.data, inst));
                                let tag = to_idx(at_u32(view.extra, at + func_sig.rets.len()));
                                if at_opt(const_u64, tag).is_some() {
                                    inc_u32(imm_uses, tag);
                                }
                            }
                        }
                        Op::Jump | Op::Br | Op::Switch | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
                        | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
                        | Op::Cancelled | Op::GpuDiscard | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
                        | Op::Asm | Op::TlsAddr | Op::Frem | Op::Load | Op::Store | Op::AtomicLoad
                        | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::MaskedLoad
                        | Op::MaskedStore | Op::Gather | Op::Scatter | Op::GpuBarrier | Op::Udiv | Op::Sdiv
                        | Op::Urem | Op::Srem | Op::DynAlloca | Op::StackRestore | Op::Param | Op::Iconst
                        | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
                        | Op::Neg | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
                        | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
                        | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow
                        | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
                        | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Fcmp | Op::Select
                        | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi
                        | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
                        | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
                        | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
                        | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume
                        | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
                        | Op::DataAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Splat
                        | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd
                        | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
                        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
                        | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::Project | Op::FrameAddress
                        | Op::ReturnAddress | Op::StackPointer | Op::AddrSpaceCast | Op::SubgroupOp
                        | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::StackSave => {}
                    }
                }
            }
        }
        for inst in 0..len {
            if at_opt(const_u64, inst).is_some() && at_u32(use_count, inst) > 0 && at_u32(imm_uses, inst) == at_u32(use_count, inst) {
                set_flag(inst_flags, inst, X64_SKIP_EMIT, true);
            }
        }

        // 3. Loop-Weighted, Coalescing Chordal-SSA Register Allocation for SysV64 / Win64!
        let mut win64_touches_xmm_scratch = false;
        let mut needs_third_xmm = false;
        for b in 0..blocks {
            let bw = 1u32 << (at_u32(block_depth, b).min(4) * 3);
            for inst in view.block(Block(u32_of(b))) {
                let op = view.op(inst);
                let ty = ty_at(view.tys, inst);
                // A spilled destination already uses XMM14. Keep the bias or false
                // operand independent of both reload registers until the final write.
                needs_third_xmm |= (op == Op::Icmp && is_vec_mask_ty(ty).is_some())
                    || (op == Op::Select && ty.is_vector());
                if func_abi == X64Abi::Win64
                    && (is_fp_ty(ty).is_some()
                        // Volatile i128 memory transfers use MOVDQU via XMM14/15.
                        || (view.flags(inst).contains(Flags::VOLATILE)
                            && ((op == Op::Load && is_i128_ty(ty))
                                || (op == Op::Store && is_i128_ty(view.ty(view.operands(inst).value())))))
                        || is_x64_vec_ty(ty, has_avx2, has_avx512).is_some()
                        || is_vec_mask_ty(ty).is_some()
                        || matches!(
                            op,
                            Op::Fcmp
                                | Op::FptoSi
                                | Op::FptoUi
                                | Op::SitoFp
                                | Op::UitoFp
                                | Op::Fpext
                                | Op::Fptrunc
                                | Op::Fneg
                                | Op::Fabs
                                | Op::Sqrt
                                | Op::Floor
                                | Op::Ceil
                                | Op::Ftrunc
                                | Op::Nearest
                                | Op::Fround
                                | Op::Fcopysign
                                | Op::FminNum
                                | Op::FmaxNum
                                | Op::Fminimum
                                | Op::Fmaximum
                                | Op::Frem
                                | Op::Bitcast
                                | Op::Memcpy
                                | Op::Memmove
                                | Op::Memset
                        ))
                {
                    win64_touches_xmm_scratch = true;
                }
                if (matches!(op, Op::Call | Op::CallIndirect) && !at_bool(tail_calls.as_slice(), inst))
                    || matches!(op, Op::Invoke | Op::InvokeIndirect | Op::Asm)
                {
                    // asm::place uses the SysV register pool on both ABIs, including
                    // RSI and RDI, and admits SysV clobbers.
                    let call_abi = if op == Op::Asm {
                        X64Abi::SysV64
                    } else {
                        let at = to_idx(at_u32(view.data, inst));
                        let call_sig = view.sig(SigId(at_u32(view.extra, at + 1)));
                        X64Abi::admitted_call(call_sig.conv, inst)?
                    };
                    call_sites.push(balloc, (inst, call_abi));
                    if func_abi == X64Abi::Win64 && call_abi == X64Abi::SysV64 {
                        // The SysV callee can destroy these even if this body never
                        // allocates them. Preserve the Win64 caller's original values.
                        for reg in [RDI, RSI] {
                            set_at(&mut used_callee, to_idx(reg), true);
                        }
                        for &reg in func_abi.all_callee_saved_xmms() {
                            set_at(&mut used_callee_xmm, to_idx(reg), true);
                        }
                    }
                } else if matches!(op, Op::Memcpy | Op::Memset | Op::Memmove | Op::Memcmp)
                    && x64_bulk_needs_call(&view, inst)
                {
                    call_sites.push(balloc, (inst, func_abi));
                } else if matches!(op, Op::TlsAddr | Op::Resume | Op::Frem) {
                    call_sites.push(balloc, (inst, func_abi));
                } else if is_i128_ty(ty_at(view.tys, inst))
                    && matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::FptoSi | Op::FptoUi)
                {
                    call_sites.push(balloc, (inst, func_abi));
                } else if matches!(op, Op::SitoFp | Op::UitoFp)
                    && is_i128_ty(ty_at(view.tys, to_idx(at_u32(view.data, inst))))
                {
                    call_sites.push(balloc, (inst, func_abi));
                }
                if let Some(slot) = use_weight.get_mut(inst) {
                    *slot = slot.saturating_add(bw);
                }
                lir_helpers::for_each_use(&view, inst, |v| {
                    let vi = to_idx(v);
                    if vi < len {
                        set_flag(inst_flags, vi, X64_HAS_ANY_USE, true);
                        if let Some(slot) = use_weight.get_mut(vi) {
                            *slot = slot.saturating_add(bw);
                        }
                        if inst > at_usize(last_use, vi) {
                            set_at(last_use, vi, inst);
                        }
                    }
                });
            }
        }
        // Keep `sret` pointer live through function exit so `Op::Return` returns it in `RAX`.
        if let Some(sp_inst) = sret_param {
            set_flag(inst_flags, sp_inst, X64_HAS_ANY_USE, true);
            set_at(last_use, sp_inst, len);
        }
        if win64_touches_xmm_scratch {
            if needs_third_xmm {
                set_at(&mut used_callee_xmm, to_idx(XMM13), true);
            }
            set_at(&mut used_callee_xmm, to_idx(XMM14), true);
            set_at(&mut used_callee_xmm, to_idx(XMM15), true);
        }
        for inst in (0..len).rev() {
            if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                let end = at_usize(last_use, inst);
                lir_helpers::for_each_use(&view, inst, |v| {
                    let vi = to_idx(v);
                    if vi < len && end > at_usize(last_use, vi) {
                        set_at(last_use, vi, end);
                    }
                });
            }
        }
        // O(N + H log H) exact backedge live-range extension: deduplicate backedges to per-header
        // `(tstart, max_term)` and answer `max { term | v < tstart <= last_use[v] }` with an
        // iterative bottom-up max-segment tree (instant O(0) exit for acyclic functions, O(1)
        // fast-skip for every block-local value).
        let mut header_max_term = LinearGuard::new(
            BrandedVec::from_elem_in(balloc, 0usize, blocks),
            |v| v.free(balloc),
        );
        let mut n_active_headers = 0usize;
        for b in 0..blocks {
            let term = view.terminator(Block(u32_of(b)));
            lir_helpers::for_each_edge(&view, term, |tb, _, _| {
                let tbi = to_idx(tb);
                let tstart = view.block(Block(tb)).start;
                if tstart > 0 && tstart <= term && tbi < blocks {
                    if let Some(slot) = header_max_term.get_mut(tbi) {
                        if *slot == 0 {
                            n_active_headers += 1;
                        }
                        if term > *slot {
                            *slot = term;
                        }
                    }
                }
            });
        }
        if n_active_headers > 0 {
            let mut headers = LinearGuard::new(
                BrandedVec::<(usize, usize)>::with_capacity_in(balloc, n_active_headers),
                |v| v.free(balloc),
            );
            for tb in 0..blocks {
                let max_term = at_usize(&header_max_term, tb);
                if max_term > 0 {
                    let tstart = view.block(Block(u32_of(tb))).start;
                    if let Some(last) = headers.last_mut().filter(|last| last.0 == tstart) {
                        last.1 = last.1.max(max_term);
                    } else {
                        headers.push(balloc, (tstart, max_term));
                    }
                }
            }
            let h_len = headers.len();
            let mut seg = LinearGuard::new(
                BrandedVec::from_elem_in(balloc, 0usize, h_len.saturating_mul(2)),
                |v| v.free(balloc),
            );
            for (i, &(_, max_term)) in headers.iter().enumerate() {
                set_at(&mut seg, h_len + i, max_term);
            }
            for i in (1..h_len).rev() {
                let best = at_usize(&seg, i * 2).max(at_usize(&seg, i * 2 + 1));
                set_at(&mut seg, i, best);
            }
            let query_max = |l: usize, r: usize| -> usize {
                let mut left = l + h_len;
                let mut right = r + h_len;
                let mut best = 0usize;
                while left < right {
                    if (left & 1) != 0 {
                        best = best.max(at_usize(&seg, left));
                        left += 1;
                    }
                    if (right & 1) != 0 {
                        right -= 1;
                        best = best.max(at_usize(&seg, right));
                    }
                    left >>= 1;
                    right >>= 1;
                }
                best
            };
            loop {
                let mut changed = false;
                let mut lo = 0usize;
                for v in 0..len {
                    while let Some(&(hs, _)) = headers.get(lo) {
                        if hs <= v {
                            lo += 1;
                        } else {
                            break;
                        }
                    }
                    let Some(&(lo_start, _)) = headers.get(lo) else {
                        break;
                    };
                    if !has_flag(inst_flags, v, X64_HAS_ANY_USE) {
                        continue;
                    }
                    let mut lu = at_usize(last_use, v);
                    while lu >= lo_start {
                        let hi = headers.partition_point(|&(hs, _)| hs <= lu);
                        let best = query_max(lo, hi);
                        if best > lu {
                            lu = best;
                            set_at(last_use, v, lu);
                            changed = true;
                        } else {
                            break;
                        }
                    }
                }
                if !changed {
                    break;
                }
                for inst in (0..len).rev() {
                    if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                        let end = at_usize(last_use, inst);
                        lir_helpers::for_each_use(&view, inst, |v| {
                            let vi = to_idx(v);
                            if vi < len && end > at_usize(last_use, vi) {
                                set_at(last_use, vi, end);
                            }
                        });
                    }
                }
            }
        }

        let (mut g_arg, mut f_arg, mut s_arg) = (0usize, 0usize, 0u32);
        for (k, p) in (entry_params.start..entry_params.end).enumerate() {
            if let Some(param_rec) = func_sig.params.get(k) {
                match next_x64_arg(&view, func_abi, k, param_rec, &mut g_arg, &mut f_arg, &mut s_arg) {
                    X64ArgLoc::Gpr(reg) | X64ArgLoc::Xmm(reg) | X64ArgLoc::Win64ByvalGpr { reg, .. } => {
                        set_at(hint, p, reg);
                    }
                    X64ArgLoc::GprPair(..)
                    | X64ArgLoc::Stack(_)
                    | X64ArgLoc::StackPair(_)
                    | X64ArgLoc::SysVByval { .. }
                    | X64ArgLoc::Win64ByvalStack { .. } => {}
                }
            }
        }
        for b in 0..blocks {
            let term = view.terminator(Block(u32_of(b)));
            if view.op(term) == Op::Return {
                let at = to_idx(at_u32(view.data, term));
                let retc = to_idx(at_u32(view.extra, at));
                let (mut gr, mut fr) = (0usize, 0usize);
                for ridx in 0..retc.min(2) {
                    let rv = to_idx(at_u32(view.extra, at + 1 + ridx));
                    let rty = ty_at(view.tys, rv);
                    if rv < len && at_u8(hint, rv) == u8::MAX && !is_i128_ty(rty) {
                        if is_fp_ty(rty).is_some() || rty == Ty::F128 {
                            set_at(hint, rv, if fr == 0 { 0 } else { 1 });
                            fr += 1;
                        } else {
                            set_at(hint, rv, if gr == 0 { RAX } else { RDX });
                            gr += 1;
                        }
                    }
                }
            } else {
                lir_helpers::for_each_edge(&view, term, |tb, astart, alen| {
                    let tp = view.params(Block(tb));
                    for k in 0..alen.min(tp.len()) {
                        let p = tp.start + k;
                        let arg = to_idx(at_u32(view.extra, astart + k));
                        if arg < len && arg > p && at_u32(phi_partner, arg) == u32::MAX {
                            set_at(phi_partner, arg, u32_of(p));
                        }
                    }
                });
            }
        }

        let active_set = || LinearGuard::new(
            BrandedVec::<ActiveX64>::with_capacity_in(balloc, 16),
            move |v| v.free(balloc),
        );
        let mut active_gpr = active_set();
        let mut active_xmm = active_set();
        let mut gpr_used = [false; 16];
        let mut xmm_used = [false; 16];
        set_at(&mut xmm_used, to_idx(XMM13), needs_third_xmm);
        let mut scalar_slots = SpillSlotPool::<1>::new(alloc);
        let mut vec128_slots = SpillSlotPool::<2>::new(alloc);
        let mut vec256_slots = SpillSlotPool::<4>::new(alloc);
        let mut vec512_slots = SpillSlotPool::<8>::new(alloc);

        let caller_gprs = func_abi.caller_saved_gprs();
        let callee_gprs = func_abi.callee_saved_gprs();
        let caller_xmms = func_abi.caller_saved_xmms();
        let callee_xmms = func_abi.callee_saved_xmms();
        if call_sites.iter().zip(call_sites.iter().skip(1)).any(|(a, b)| a.0 >= b.0) {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "unordered x86-64 call sites" });
        }
        let mut next_sysv_call = 0usize;
        let mut next_win64_call = 0usize;

        for inst in 0..len {
            expire_x64(&mut active_gpr, &mut gpr_used, inst);
            expire_x64(&mut active_xmm, &mut xmm_used, inst);
            let inst_ty = ty_at(view.tys, inst);
            if has_flag(inst_flags, inst, X64_SKIP_EMIT)
                || has_flag(inst_flags, inst, X64_RESULT_IN_CF)
                || inst_ty == Ty::NONE
                || !has_flag(inst_flags, inst, X64_HAS_ANY_USE)
            {
                continue;
            }
            // Reject an unencodable high-water mark before another allocation
            // can wrap it. A single instruction adds at most 16 asm outputs.
            if num_spills > (i32::MAX - spill_base).cast_unsigned() / 8 {
                return Err(TierError::TooLarge { tier: TIER, what: "x86-64 spill area" });
            }
            // Variable-width asm outputs and wide overflow tuples advance
            // the same high-water mark but never enter a reusable pool.
            if let Some(at) = asm::member_slots(&view, inst, &mut num_spills) {
                set_at(loc_of, inst, at);
                continue;
            }
            // A `{ i128, iN }` wide overflow pair: 3 contiguous spill slots (`lo`, `hi`, `overflow`).
            if is_x64_wide_ovf_pair(&view, inst_ty) {
                let base_slot = num_spills;
                num_spills += 3;
                set_at(loc_of, inst, X64Loc::WideOvfSpill(base_slot));
                continue;
            }
            let pp = at_u32(phi_partner, inst);
            if at_u8(hint, inst) == u8::MAX && pp != u32::MAX {
                if let X64Loc::Gpr(r) | X64Loc::Xmm(r) = at_loc(loc_of, to_idx(pp)) {
                    set_at(hint, inst, r);
                }
            }
            let end = at_usize(last_use, inst);
            // O(1) amortized call-crossing check over strictly-increasing `call_sites`.
            let crosses = |cursor: &mut usize, abi: X64Abi| {
                while let Some(&(c, cabi)) = call_sites.get(*cursor) {
                    if c > inst && cabi == abi {
                        return c < end;
                    }
                    *cursor += 1;
                }
                false
            };
            let crosses_sysv_call = crosses(&mut next_sysv_call, X64Abi::SysV64);
            let crosses_win64_call = crosses(&mut next_win64_call, X64Abi::Win64);
            let crosses_any_call = crosses_sysv_call || crosses_win64_call;
            let gpr_survives = |r: XReg| -> bool {
                (!crosses_sysv_call || X64Abi::SysV64.is_callee_saved_gpr(r))
                    && (!crosses_win64_call || X64Abi::Win64.is_callee_saved_gpr(r))
            };
            let xmm_survives = |x: XReg| -> bool {
                !crosses_sysv_call && (!crosses_win64_call || X64Abi::Win64.is_callee_saved_xmm(x))
            };
            let weight = at_u32(use_weight, inst);

            let pair_kind = if is_i128_ty(inst_ty) {
                Some(X64PairKind::GprGpr)
            } else {
                classify_x64_pair(&view, inst_ty)
            };
            let pick_gpr = |used: &[bool; 16]| {
                pick_x64_reg(used, caller_gprs, callee_gprs, crosses_any_call, gpr_survives)
            };
            let pick_xmm = |used: &[bool; 16]| {
                pick_x64_reg(used, caller_xmms, callee_xmms, crosses_any_call, xmm_survives)
            };
            if let Some(pkind) = pair_kind {
                // Reserve neither register until both are available. Mixed pairs always spill.
                let pair = match pkind {
                    X64PairKind::GprGpr => pick_x64_pair(gpr_used, pick_gpr),
                    X64PairKind::XmmXmm => pick_x64_pair(xmm_used, pick_xmm),
                    X64PairKind::Mixed => None,
                };
                let loc = if let Some((lo, hi)) = pair {
                    let (used, saved, active, loc) = if pkind == X64PairKind::GprGpr {
                        (&mut gpr_used, &mut used_callee, &mut active_gpr, X64Loc::GprPair(lo, hi))
                    } else {
                        (&mut xmm_used, &mut used_callee_xmm, &mut active_xmm, X64Loc::XmmPair(lo, hi))
                    };
                    for reg in [lo, hi] {
                        set_at(used, to_idx(reg), true);
                        let callee_saved = if pkind == X64PairKind::GprGpr {
                            func_abi.is_callee_saved_gpr(reg)
                        } else {
                            func_abi.is_callee_saved_xmm(reg)
                        };
                        if callee_saved {
                            set_at(saved, to_idx(reg), true);
                        }
                        active.push(balloc, ActiveX64 { end, reg, inst, weight: u32::MAX });
                    }
                    loc
                } else {
                    let s0 = scalar_slots.claim(&mut num_spills, inst, end);
                    let s1 = scalar_slots.claim(&mut num_spills, inst, end);
                    X64Loc::PairSpill(s0, s1)
                };
                set_at(loc_of, inst, loc);
                continue;
            }

            let vinfo = is_x64_vec_ty(inst_ty, has_avx2, has_avx512);
            let is_mask = is_vec_mask_ty(inst_ty).is_some();
            let is_vec = vinfo.is_some() || is_mask || inst_ty == Ty::F128;
            let vec_w = match vinfo {
                Some((_, _, vw)) => vw,
                None if is_mask && move_width != VecW::W128 && {
                    let at = to_idx(at_u32(view.data, inst));
                    view.op(inst) == Op::Icmp && is_vec256_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)))).is_some()
                } => VecW::W256,
                None => VecW::W128,
            };
            if is_fp_ty(inst_ty).is_some() || is_vec {
                // On Win64, scalar FP and 128-bit XMM survive Win64 calls in `xmm6..xmm13`!
                // YMM/ZMM upper lanes are always caller-saved on both SysV64 and Win64.
                let can_use_cs_xmm = !is_vec || vec_w == VecW::W128;
                let h = at_u8(hint, inst);
                let chosen = if crosses_any_call && !can_use_cs_xmm {
                    None
                } else if h < 14 && !at_bool(&xmm_used, to_idx(h)) && xmm_survives(h) {
                    Some(h)
                } else {
                    pick_xmm(&xmm_used)
                };
                if let Some(r) = chosen {
                    set_at(loc_of, inst, X64Loc::Xmm(r));
                    set_at(&mut xmm_used, to_idx(r), true);
                    if func_abi.is_callee_saved_xmm(r) {
                        set_at(&mut used_callee_xmm, to_idx(r), true);
                    }
                    active_xmm.push(balloc, ActiveX64 { end, reg: r, inst, weight });
                } else {
                    let loc = if is_vec {
                        match vec_w {
                            VecW::W512 => X64Loc::Vec512Spill(vec512_slots.claim(&mut num_spills, inst, end)),
                            VecW::W256 => X64Loc::Vec256Spill(vec256_slots.claim(&mut num_spills, inst, end)),
                            VecW::W128 => X64Loc::VecSpill(vec128_slots.claim(&mut num_spills, inst, end)),
                        }
                    } else {
                        X64Loc::XmmSpill(scalar_slots.claim(&mut num_spills, inst, end))
                    };
                    set_at(loc_of, inst, loc);
                }
            } else {
                let h = at_u8(hint, inst);
                let chosen = if h != u8::MAX && gpr_survives(h) && !at_bool(&gpr_used, to_idx(h))
                    && !matches!(h, RSP | RBP | R10 | R11)
                {
                    Some(h)
                } else {
                    pick_gpr(&gpr_used)
                };
                if let Some(r) = chosen {
                    set_at(loc_of, inst, X64Loc::Gpr(r));
                    set_at(&mut gpr_used, to_idx(r), true);
                    if func_abi.is_callee_saved_gpr(r) {
                        set_at(&mut used_callee, to_idx(r), true);
                    }
                    active_gpr.push(balloc, ActiveX64 { end, reg: r, inst, weight });
                } else {
                    // Loop-weighted Belady eviction: evict a strictly colder active register!
                    let mut victim_best: Option<(usize, u32, usize)> = None;
                    for (idx, a) in active_gpr.iter().enumerate() {
                        if a.weight >= weight || (crosses_any_call && !gpr_survives(a.reg)) {
                            continue;
                        }
                        let better = match victim_best {
                            None => true,
                            Some((_, bw, bend)) => a.weight < bw || (a.weight == bw && a.end > bend),
                        };
                        if better {
                            victim_best = Some((idx, a.weight, a.end));
                        }
                    }
                    if let Some((vidx, _, _)) = victim_best {
                        let victim = active_gpr.remove_swap(vidx);
                        let s = scalar_slots.claim(&mut num_spills, victim.inst, victim.end);
                        set_at(loc_of, victim.inst, X64Loc::GprSpill(s));
                        set_at(loc_of, inst, X64Loc::Gpr(victim.reg));
                        if func_abi.is_callee_saved_gpr(victim.reg) {
                            set_at(&mut used_callee, to_idx(victim.reg), true);
                        }
                        active_gpr.push(balloc, ActiveX64 { end, reg: victim.reg, inst, weight });
                    } else {
                        let s = scalar_slots.claim(&mut num_spills, inst, end);
                        set_at(loc_of, inst, X64Loc::GprSpill(s));
                    }
                }
            }
        }
    }

    // 4. Emit x86-64 machine bytes!
    let const_u64 = inst_soa.const_u64();
    let fusion = inst_soa.fusion();
    let inst_flags = inst_soa.flags();
    let loc_of = inst_soa.loc_of();
    let (_block_depth, is_loop_header, block_byte_off) = blk_soa.columns_mut();
    let is_loop_header: &[bool] = is_loop_header;
    let emitted = with alloc = alloc {
        emit_x64_body(
            view,
            names,
            call_mode,
            func_abi,
            entry_carry,
            has_bmi2,
            has_fma,
            has_avx2,
            has_avx512,
            has_sse41,
            move_width,
            len,
            win64_byval_base,
            outgoing_bytes,
            spill_base,
            num_spills,
            !call_sites.is_empty(),
            has_dyn_alloca,
            sret_param,
            &used_callee,
            &used_callee_xmm,
            slot_at.as_slice(),
            tail_calls.as_slice(),
            cleanup.as_slice(),
            block_order.order_mut(),
            entry_params,
            const_u64,
            fusion,
            inst_flags,
            loc_of,
            is_loop_header,
            block_byte_off,
            stack_protector,
        )?
    };
    Ok((emitted, stats))
    }).map_err(|mut error| {
        if let (Some(map), TierError::Refused { inst: Some(inst), .. }) = (old_inst_of_new, &mut error) {
            let Some(&old) = map.get(to_idx(*inst)) else {
                return TierError::Refused { tier: TIER, inst: None, what: "missing x86-64 instruction mapping" };
            };
            *inst = u32_of(old);
        }
        error
    })
}

/// Place a clean guard and its return before a leaf's saves. With no edge
/// arguments, SSA dominance confines every fast-path operand to these two
/// blocks. Check their final locations, including the entry argument shuffle.
/// Integer-only also excludes Win64's nonvolatile XMM parallel-copy scratch.
fn shrink_wrap_x64_leaf(view: &View<'_>, abi: X64Abi, locs: &[X64Loc], order: &mut [usize]) -> Result<bool, TierError> {
    let entry = Block(0);
    let branch = view.terminator(entry);
    if order.len() < 3 || order.first() != Some(&0) || view.op(branch) != Op::Br {
        return Ok(false);
    }
    let at = to_idx(at_u32(view.data, branch));
    if at_u32(view.extra, at + 2) != 0 || at_u32(view.extra, at + 4) != 0 {
        return Ok(false);
    }
    let a = Block(at_u32(view.extra, at + 1));
    let b = Block(at_u32(view.extra, at + 3));
    if a == b || a == entry || b == entry {
        return Ok(false);
    }
    let missing = || TierError::Refused {
        tier: TIER, inst: Some(u32_of(branch)), what: "x86-64 branch successor missing from layout",
    };
    if to_idx(a.0) >= view.blocks() || to_idx(b.0) >= view.blocks() {
        return Err(missing());
    }
    let clean = |block: Block| {
        let mut range = view.block(block);
        range.len() <= view.params(block).len() + 8 && range.all(|i| {
            let ty = ty_at(view.tys, i);
            let loc = at_loc(locs, i);
            is_supported_x64_scalar(ty) && is_fp_ty(ty).is_none()
                && (loc == X64Loc::None || matches!(loc, X64Loc::Gpr(r) if abi.caller_saved_gprs().contains(&r)))
                && matches!(view.op(i),
                    Op::Param | Op::Iconst | Op::IconstWide | Op::Null | Op::Icmp
                    | Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor | Op::Br | Op::Return)
        })
    };
    if !clean(entry) {
        return Ok(false);
    }
    let (early, slow) = if view.op(view.terminator(a)) == Op::Return && clean(a) {
        (a, b)
    } else if view.op(view.terminator(b)) == Op::Return && clean(b) {
        (b, a)
    } else {
        return Ok(false);
    };
    // No framed edge may enter the frameless prefix or execute the saves twice.
    for &block in order.iter().skip(1) {
        let term = view.terminator(Block(u32_of(block)));
        let mut reenters = false;
        lir_helpers::for_each_edge(view, term, |dst, _, _| {
            reenters |= dst == 0 || dst == early.0 || dst == slow.0;
        });
        if reenters {
            return Ok(false);
        }
    }
    if view.slots.iter().any(|slot| slot.align > 4) || (0..view.len()).any(|i| matches!(view.op(i),
        Op::Trap | Op::Unreachable | Op::Sdiv | Op::Srem | Op::Udiv | Op::Urem
        | Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect))
    {
        return Ok(false);
    }
    // Preserve the relative order of blocks beyond the guard.
    for (index, block) in [(1, early), (2, slow)] {
        let tail = order.get_mut(index..).ok_or_else(missing)?;
        let pos = tail.iter().position(|&b| b == to_idx(block.0)).ok_or_else(missing)?;
        tail.get_mut(..=pos).ok_or_else(missing)?.rotate_right(1);
    }
    Ok(true)
}

#[expect(clippy::too_many_arguments, reason = "Phase 4 x86-64 machine-code emission state from Phases 0-3")]
fn emit_x64_body<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    func_abi: X64Abi,
    entry_carry: bool,
    has_bmi2: bool,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
    has_sse41: bool,
    move_width: VecW,
    len: usize,
    win64_byval_base: i32,
    outgoing_bytes: i32,
    spill_base: i32,
    num_spills: u32,
    has_calls: bool,
    has_dyn_alloca: bool,
    sret_param: Option<usize>,
    used_callee: &[bool],
    used_callee_xmm: &[bool],
    slot_at: &[i32],
    tail_calls: &[bool],
    cleanup: &[bool],
    block_order: &mut [usize],
    entry_params: core::ops::Range<usize>,
    const_u64: &[Option<u64>],
    fusion: &[X64Fusion],
    inst_flags: &[u8],
    loc_of: &[X64Loc],
    is_loop_header: &[bool],
    block_byte_off: &mut [usize],
    stack_protector: StackProtectorMode,
) -> Result<Emitted<'a>, TierError> using alloc: Alloc<'a> {
    let mut code = scratch_vec(cap::Vec::with_capacity(len * 6 + 32));
    let mut patches =
        scratch_vec(cap::Vec::with_capacity(block_order.len().saturating_mul(2)));
    let mut jt_patches = scratch_vec(cap::Vec::<JumpTablePatch>::new());
    let mut guard_patches = scratch_vec(cap::Vec::new());
    let mut out = Emitted::new_in(alloc);
    out.is_x86_64 = true;

    let mut saved_cs = scratch_vec(cap::Vec::<XReg>::with_capacity(7));
    // Frame::x64_prologue and x64_frame_program describe the SysV pushes in
    // order. Keep any additional Win64 saves below that common prefix.
    for &r in SYSV64_ABI.callee_saved_gprs.iter().chain(&[RDI, RSI]) {
        if at_bool(used_callee, to_idx(r)) {
            saved_cs.0.push(r);
        }
    }
    let mut saved_cs_xmm = scratch_vec(cap::Vec::<XReg>::with_capacity(10));
    for &x in func_abi.all_callee_saved_xmms() {
        if at_bool(used_callee_xmm, to_idx(x)) {
            saved_cs_xmm.0.push(x);
        }
    }
    let func_sig = view.sig(SigId(view.head.sig));
    let (named_gp, named_fp, named_stack) = x64_named_args(&view, func_sig, func_abi);
    let has_incoming_stack_args = named_stack > 0;
    let spills_end = u64::try_from(spill_base).unwrap_or(0) + u64::from(num_spills) * 8;
    let xmm_save_base_u64 = if saved_cs_xmm.is_empty() { spills_end } else { align_u64(spills_end, 16).ok_or(FRAME_OVERFLOW)? };
    let Ok(xmm_save_base) = i32::try_from(xmm_save_base_u64) else {
        return Err(FRAME_OVERFLOW);
    };
    let raw_frame = xmm_save_base_u64 + u64::try_from(saved_cs_xmm.len()).unwrap_or(0) * 16;
    let va_save_at = (func_sig.bits & blaze_lir::func::SigRec::VARIADIC != 0)
        .then(|| align_u64(raw_frame, 16).ok_or(FRAME_OVERFLOW)).transpose()?;
    let raw_frame = va_save_at.map_or(raw_frame, |at| at + VA_SAVE_BYTES);
    let has_landing = !cleanup.is_empty();
    let mut needs_frame = has_calls || has_landing || has_dyn_alloca || !saved_cs.is_empty() || !saved_cs_xmm.is_empty() || raw_frame > 0 || has_incoming_stack_args;
    // push rbp aligns RSP. Round the entire area below RBP once, including
    // the callee-save pushes, so both calls and the register save area align.
    let cs_bytes_i32 = i32_of(saved_cs.len()) * 8;
    let below_rbp = align_u64(raw_frame + u64::from(cs_bytes_i32.cast_unsigned()), 16).ok_or(FRAME_OVERFLOW)?;
    let Ok(below_rbp) = i32::try_from(below_rbp) else {
        return Err(TierError::TooLarge { tier: TIER, what: "x86-64 aligned frame exceeds i32" });
    };
    let mut frame_bytes = below_rbp.checked_sub(cs_bytes_i32).ok_or(FRAME_OVERFLOW)?;

    let guard_plan = stack_protect::stack_protector_policy(&view, stack_protector)
        .place(frame_bytes.cast_unsigned())
        .ok_or(TierError::Refused { tier: TIER, inst: None, what: "stack protector frame overflow" })?;
    let stack_guard_disp = if guard_plan.needs_guard {
        if func_abi != X64Abi::SysV64 {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "stack protector requires the Linux SysV runtime" });
        }
        needs_frame = true;
        let (Ok(delta), Ok(offset)) = (
            i32::try_from(guard_plan.frame_delta),
            i32::try_from(guard_plan.guard_slot_offset),
        ) else {
            return Err(TierError::TooLarge { tier: TIER, what: "stack protector offset exceeds i32" });
        };
        frame_bytes = frame_bytes.checked_add(delta).ok_or(FRAME_OVERFLOW)?;
        // The guard is immediately above the padded RSP-relative locals, spills and XMM
        // saves, and immediately below the RBP-relative push area.
        Some(offset.checked_sub(frame_bytes).and_then(|d| d.checked_sub(cs_bytes_i32)).ok_or(FRAME_OVERFLOW)?)
    } else {
        None
    };

    let total = frame_bytes.checked_add(cs_bytes_i32)
        .ok_or(FRAME_OVERFLOW)?;
    // Like AArch64, only shrink-wrap leaves that need no unwind record.
    // Frame::x64_prologue describes saves at PC zero and cannot encode split CFI.
    let wrapped = needs_frame && total < 4096 && !has_calls && !has_landing && !has_dyn_alloca
        && !has_incoming_stack_args && sret_param.is_none()
        && stack_protector == StackProtectorMode::None
        && func_sig.bits & blaze_lir::func::SigRec::VARIADIC == 0
        && shrink_wrap_x64_leaf(&view, func_abi, loc_of, block_order)?;
    if needs_frame {
        let mut x_pairs = 0u8;
        for (bit, &cs_reg) in X64Abi::SysV64.callee_saved_gprs().iter().enumerate() {
            if at_bool(used_callee, to_idx(cs_reg)) {
                x_pairs |= 1u8 << u8_of(bit);
            }
        }
        let mut d_pairs = 0u8;
        if func_abi == X64Abi::Win64 {
            if at_bool(used_callee, to_idx(RDI)) {
                d_pairs |= 1 << 0;
            }
            if at_bool(used_callee, to_idx(RSI)) {
                d_pairs |= 1 << 1;
            }
            if !saved_cs_xmm.is_empty() {
                d_pairs |= 1 << 2;
            }
            // The SysV personality accepts only the common GPR push prefix.
            // Its Frame descriptor cannot recover Win64-only nonvolatiles.
            if has_landing && d_pairs != 0 {
                return Err(TierError::Refused {
                    tier: TIER, inst: None, what: "Win64 landing pads with RDI, RSI or XMM saves",
                });
            }
        }
        out.frame = total.cast_unsigned();
        out.unwind_frame = (!wrapped).then_some(Frame { x_pairs, d_pairs });
    }

    let frame_reg = if has_dyn_alloca { RBP } else { RSP };
    let frame_delta = if has_dyn_alloca { -total } else { 0 };
    let spill_base = spill_base.wrapping_add(frame_delta);

    // Anchor both addresses to rbp so dynamic allocations never move the list's backing storage.
    let va_start = if let Some(at) = va_save_at {
        let overflow_rbp = i32::try_from(named_stack).ok()
            .and_then(|bytes| func_abi.incoming_stack_base().checked_add(bytes))
            .ok_or(TierError::Refused { tier: TIER, inst: None, what: "x86-64 va_list stack offset overflow" })?;
        Some(X64VaStart {
            gp_offset: u32_of(named_gp * 8),
            fp_offset: u32_of(VA_FP_BASE + named_fp * 16),
            overflow_rbp,
            save_rbp: i32_of(at) - total,
        })
    } else {
        None
    };
    let mut ctx = X64EmitCtx {
        asm_effects: asm::AsmEffects::default(),
        c_routines: BTreeMap::new_in(alloc),
        view,
        va_start,
        names,
        call_mode,
        func_abi,
        entry_carry,
        has_bmi2,
        has_fma,
        has_avx2,
        has_avx512,
        has_sse41,
        move_width,
        needs_frame: needs_frame && !wrapped,
        record_continue: false,
        has_dyn_alloca,
        frame_reg,
        frame_delta,
        cs_bytes: cs_bytes_i32,
        frame_bytes,
        stack_guard_disp,
        win64_byval_base,
        outgoing_bytes,
        spill_base,
        xmm_save_base,
        sret_param,
        saved_cs: saved_cs.as_slice(),
        saved_cs_xmm: saved_cs_xmm.as_slice(),
        slot_at,
        tail_calls,
        const_u64,
        fusion,
        loc_of,
    };
    if ctx.needs_frame {
        ctx.emit_prologue(&mut code.0)?;
    }

    // Save incoming registers before parallel copies. AL is an upper bound on
    // the number of SSE argument registers. Zero allows skipping the entire bank.
    if let Some(va) = &ctx.va_start {
        for (i, &reg) in SYSV64_ABI.arg_gprs.iter().enumerate() {
            x64::store_disp(&mut (&mut code.0, alloc), 8, reg, RBP, va.save_rbp + i32_of(i * 8));
        }
        code.0.extend_from_slice(&[0x84, 0xc0]); // test al, al
        let skip_xmm = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
        for (i, &reg) in SYSV64_ABI.arg_fps.iter().enumerate() {
            x64::movdqu_store(&mut (&mut code.0, alloc), reg, RBP, va.save_rbp + i32_of(VA_FP_BASE + i * 16));
        }
        patch_here(code.as_mut_slice(), skip_xmm)?;
    }

    // Marshal SysV64 / Win64 entry arguments (registers + incoming stack slots + byval) into allocated locs.
    let mut moves = scratch_vec(cap::Vec::<(X64Loc, X64Loc)>::with_capacity(16));
    let mut const_writes = scratch_vec(cap::Vec::<(X64Loc, u64)>::with_capacity(8));
    let mut remat = scratch_vec(cap::Vec::<(XReg, u32)>::new());
    let mut win64_byval_reg_leas = scratch_vec(cap::Vec::<(XReg, i32)>::new());
    {
        #[derive(Clone, Copy)]
        enum IncomingStack {
            Scalar(usize, u32),
            Pair(usize, u32),
            ByvalAddr(usize, u32),
        }
        let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
        let mut stack_loads =
            scratch_vec(cap::Vec::with_capacity(func_sig.params.len()));
        for (k, p) in (entry_params.start..entry_params.end).enumerate() {
            let Some(param_rec) = func_sig.params.get(k) else {
                continue;
            };
            let dst = at_loc(loc_of, p);
            // Advance the ABI cursor even for unused parameters.
            let arg = next_x64_arg(&view, func_abi, k, param_rec, &mut gi, &mut fi, &mut sb);
            if dst == X64Loc::None {
                continue;
            }
            match arg {
                X64ArgLoc::Gpr(reg) | X64ArgLoc::Win64ByvalGpr { reg, .. } => {
                    moves.0.push((dst, X64Loc::Gpr(reg)));
                }
                X64ArgLoc::GprPair(lo, hi) => {
                    if !queue_x64_pair(&mut moves.0, dst, X64Loc::GprPair(lo, hi)) {
                        return Err(TierError::Refused {
                            tier: TIER, inst: Some(u32_of(p)), what: "expected x64 i128 entry pair",
                        });
                    }
                }
                X64ArgLoc::Xmm(reg) => moves.0.push((dst, X64Loc::Xmm(reg))),
                X64ArgLoc::Stack(off) | X64ArgLoc::Win64ByvalStack { stack_off: off, .. } => {
                    stack_loads.0.push(IncomingStack::Scalar(p, off));
                }
                X64ArgLoc::StackPair(off) => stack_loads.0.push(IncomingStack::Pair(p, off)),
                X64ArgLoc::SysVByval { stack_off, .. } => stack_loads.0.push(IncomingStack::ByvalAddr(p, stack_off)),
            }
        }
        emit_x64_copies(&mut code.0, &mut moves.0, frame_reg, spill_base, move_width)?;
        let in_base = func_abi.incoming_stack_base();
        for &item in stack_loads.as_slice() {
            match item {
                IncomingStack::Scalar(p, stack_off) => {
                    let ty = ty_at(view.tys, p);
                    let off = in_base.wrapping_add(i32_of(stack_off));
                    let dst = at_loc(loc_of, p);
                    if ty == Ty::F128 {
                        let (reg, spill) = ctx.dst_vec(p)?;
                        x64::movdqu_load(&mut (&mut code.0, alloc), reg, RBP, off);
                        ctx.store_vec_spill(&mut code.0, reg, spill);
                    } else if let Some(double) = is_fp_ty(ty) {
                        if let X64Loc::Xmm(r) = dst {
                            x64::load_fp_disp(&mut code.0, double, r, RBP, off);
                        } else if let X64Loc::XmmSpill(s) = dst {
                            x64::load_fp_disp(&mut code.0, double, XMM14, RBP, off);
                            x64::store_fp_disp(&mut code.0, double, XMM14, frame_reg, spill_off(spill_base, s));
                        }
                    } else {
                        if let X64Loc::Gpr(r) = dst {
                            x64::load_disp(&mut (&mut code.0, alloc), 8, r, RBP, off);
                        } else if let X64Loc::GprSpill(s) = dst {
                            x64::load_disp(&mut (&mut code.0, alloc), 8, R10, RBP, off);
                            x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, s));
                        }
                    }
                }
                IncomingStack::Pair(p, stack_off) => {
                    let off = in_base.wrapping_add(i32_of(stack_off));
                    let dst = at_loc(loc_of, p);
                    if let X64Loc::GprPair(d_lo, d_hi) = dst {
                        x64::load_disp(&mut (&mut code.0, alloc), 8, d_lo, RBP, off);
                        x64::load_disp(&mut (&mut code.0, alloc), 8, d_hi, RBP, off.wrapping_add(8));
                    } else if let X64Loc::PairSpill(s0, s1) = dst {
                        x64::load_disp(&mut (&mut code.0, alloc), 8, R10, RBP, off);
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, s0));
                        x64::load_disp(&mut (&mut code.0, alloc), 8, R10, RBP, off.wrapping_add(8));
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, s1));
                    }
                }
                IncomingStack::ByvalAddr(p, stack_off) => {
                    let off = in_base.wrapping_add(i32_of(stack_off));
                    let loc = at_loc(loc_of, p);
                    if let X64Loc::Gpr(r) = loc {
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, r, RBP, off);
                    } else if let X64Loc::GprSpill(s) = loc {
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, R10, RBP, off);
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, s));
                    }
                }
            }
        }
        // Normalize narrow integers once after all register and stack moves.
        // This removes undefined and sign-extended high bits alike.
        for p in entry_params {
            let ty = ty_at(view.tys, p);
            if is_fp_ty(ty).is_some() || is_i128_ty(ty) || ty.bits(64) >= 64 {
                continue;
            }
            let loc = at_loc(loc_of, p);
            if let X64Loc::Gpr(r) = loc {
                X64EmitCtx::narrow_x64(&mut code.0, r, ty.bits(64));
            } else if let X64Loc::GprSpill(s) = loc {
                x64::load_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, s));
                X64EmitCtx::narrow_x64(&mut code.0, R10, ty.bits(64));
                x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, s));
            }
        }
    }

    // Emit blocks in hot-first order (cold/trap blocks sunk; loop headers 16B-aligned with optimal NOPs)!
    for (order_idx, &b) in block_order.iter().enumerate() {
        ctx.record_continue = has_landing && !*cleanup.get(b).ok_or(TierError::Refused {
            tier: TIER, inst: None, what: "missing x86-64 block cleanup flag",
        })?;
        let next_block = block_order.get(order_idx + 1).copied();
        if b != 0 && at_bool(is_loop_header, b) {
            let rem = code.len() % 16;
            if rem != 0 {
                x64::emit_nops(&mut code.0, 16 - rem);
            }
        }
        set_at(block_byte_off, b, code.len());
        if wrapped && order_idx == 2 {
            ctx.needs_frame = true;
            ctx.emit_prologue(&mut code.0)?;
        }
        let range = view.block(Block(u32_of(b)));
        // A landing block's one parameter is the exception, which the unwinder left in `rax`
        // (the Itanium ABI's first data register on x86-64).
        if view.block_kind(Block(u32_of(b))).is_landing() {
            for p in view.params(Block(u32_of(b))) {
                let loc = at_loc(loc_of, p);
                if let X64Loc::Gpr(r) = loc {
                    copy_gpr(&mut code.0, true, r, RAX);
                } else if let X64Loc::GprSpill(s) = loc {
                    x64::store_disp(&mut (&mut code.0, alloc), 8, RAX, frame_reg, spill_off(spill_base, s));
                }
            }
        }
        let mut inst = range.start;
        while inst < range.end {
            if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                inst += 1;
                continue;
            }
            if has_dyn_alloca && view.op(inst) == Op::Asm {
                // asm::emit and its projections address spills through RSP, but
                // dynamic frames have negative, RBP-relative spill offsets.
                let spilled = |i| matches!(at_loc(loc_of, i),
                    X64Loc::GprSpill(_) | X64Loc::XmmSpill(_) | X64Loc::AsmSpill(_));
                let mut needs_spill = spilled(inst);
                lir_helpers::for_each_use(&view, inst, |v| needs_spill |= spilled(to_idx(v)));
                if needs_spill {
                    return Err(TierError::Refused {
                        tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 asm spill in a dynamic frame",
                    });
                }
            }
            let first_target = out.targets.len();
            if asm::emit(&mut ctx, &mut out, &mut code.0, inst)? {
                index_x64_outsides(&mut ctx.c_routines, &out, first_target);
                inst += 1;
                continue;
            }
            let op = view.op(inst);
            let ty = ty_at(view.tys, inst);
            let fp_ty = is_fp_ty(ty);
            let vec_ty = if ty == Ty::F128 && matches!(op, Op::Load | Op::Freeze | Op::Uninit) {
                Some((3, false, VecW::W128))
            } else {
                is_x64_vec_ty(ty, has_avx2, has_avx512)
            };
            let mask_ty = is_vec_mask_ty(ty);
            let pair_ty = classify_x64_pair(&view, ty);
            let bits = if ty == Ty::NONE
                || fp_ty.is_some()
                || vec_ty.is_some()
                || mask_ty.is_some()
                || pair_ty.is_some()
                || is_i128_ty(ty)
            {
                0
            } else {
                ty.bits(64)
            };
            let loc = at_loc(loc_of, inst);
            let (_, has_side_effect) = x64_op_properties(op);
            if !has_side_effect && loc == X64Loc::None {
                inst += 1;
                continue;
            }
            let (next_code, vec_handled) = emit_x64_vec_inst(&ctx, code, inst, op, vec_ty, mask_ty)?;
            code = next_code;
            if vec_handled {
                inst += 1;
                continue;
            }
            let (next_code, i128_handled) =
                emit_x64_i128_inst(&mut ctx, code, &mut out, &mut moves.0, inst, op, ty, bits)?;
            code = next_code;
            if i128_handled {
                inst += 1;
                continue;
            }
            let (next_code, alu_handled) = emit_x64_alu_mem_inst(
                &mut ctx,
                code,
                &mut out,
                &mut moves.0,
                inst,
                op,
                fp_ty,
                bits,
            )?;
            code = next_code;
            if alu_handled {
                inst += 1;
                continue;
            }
            let (next_code, advance) = emit_x64_fp_call_ctrl_inst(
                &mut ctx,
                code,
                &mut out,
                &mut patches.0,
                &mut jt_patches.0,
                &mut guard_patches.0,
                &mut moves.0,
                &mut const_writes.0,
                &mut remat.0,
                &mut win64_byval_reg_leas.0,
                inst,
                op,
                fp_ty,
                bits,
                next_block,
            )?;
            code = next_code;
            inst += advance;
        }
    }

    // 5. Patch all intra-function rel32 jump displacements and PIC switch jump-table entries.
    for p in patches.as_slice() {
        let target_off = at_usize(block_byte_off, to_idx(p.target_block));
        patch_x64_delta(code.as_mut_slice(), p.disp_at, p.disp_at + 4, target_off)?;
    }
    for jp in jt_patches.as_slice() {
        let target_off = at_usize(block_byte_off, to_idx(jp.target_block));
        patch_x64_delta(code.as_mut_slice(), jp.entry_at, jp.table_base, target_off)?;
    }

    // 6. Resolve each landing row's block number to its byte offset and populate `out.pads`.
    for row in out.unwind.iter_mut() {
        if row.action != blaze_code::unwind::Action::Continue {
            row.landing = u32_of(at_usize(block_byte_off, to_idx(row.landing)));
        }
    }
    out.pads.reserve(out.unwind.len());
    for row in out.unwind.iter() {
        out.pads.push(row.pad());
    }

    if !guard_patches.is_empty() {
        let cold_offset = code.len();
        let got = call_mode == CallMode::GotSlot;
        let at = stack_protect::emit_x86_64_fail_block(&mut (&mut code.0, alloc), got);
        let target = resolve_x64_c_routine(stack_protect::STACK_CHK_FAIL, &mut out, &mut ctx.c_routines);
        let kind = if got { RelocKind::GotPc32 } else { RelocKind::Pc32 };
        out.relocs.push(Reloc { at: u32_of(at), in_relro: false, kind, target, addend: -4 });
        for &disp_at in guard_patches.as_slice() {
            patch_x64_delta(code.as_mut_slice(), disp_at, disp_at + 4, cold_offset)?;
        }
    }
    ctx.asm_effects.record(&mut out);
    blaze_own::swap_linear(&mut out.code, &mut code.0);
    Ok(out)
}

impl VecW {
    fn bytes(self) -> i32 {
        match self {
            Self::W128 => 16,
            Self::W256 => 32,
            Self::W512 => 64,
        }
    }

    // Shuffle and insert use legacy 128-bit moves even on AVX2 targets.
    fn load(self, buf: &mut cap::Vec<u8>, vex128: bool, dst: XReg, base: XReg, off: i32) using alloc: Alloc<'_> {
        match self {
            Self::W128 if !vex128 => x64::movdqu_load(&mut (&mut *buf, alloc), dst, base, off),
            Self::W128 | Self::W256 => x64::vmovdqu_load(buf, self == Self::W256, dst, base, off),
            Self::W512 => x64::avx512_vmovdqu64_load(buf, dst, base, off),
        }
    }

    fn store(self, buf: &mut cap::Vec<u8>, vex128: bool, src: XReg, base: XReg, off: i32) using alloc: Alloc<'_> {
        match self {
            Self::W128 if !vex128 => x64::movdqu_store(&mut (&mut *buf, alloc), src, base, off),
            Self::W128 | Self::W256 => x64::vmovdqu_store(buf, self == Self::W256, src, base, off),
            Self::W512 => x64::avx512_vmovdqu64_store(buf, src, base, off),
        }
    }
}

// Only elide moves at sites where a self-copy was already optional. In
// particular, an unconditional 32-bit move may clear the upper half.
fn copy_gpr(buf: &mut cap::Vec<u8>, wide: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    if dst != src {
        x64::mov_rr(&mut (&mut *buf, alloc), wide, dst, src);
    }
}

fn copy_fp(buf: &mut cap::Vec<u8>, double: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    if dst != src {
        x64::movfp_rr(buf, double, dst, src);
    }
}

fn copy_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    if dst != src {
        x64::movdqa_rr(buf, dst, src);
    }
}

/// Prepare a destructive SSE operation. Preserve the RHS before replacing an aliased
/// destination, including the original self-move when the RHS is already XMM15.
fn sse_rhs(buf: &mut cap::Vec<u8>, dst: XReg, lhs: XReg, rhs: XReg) -> XReg using alloc: Alloc<'_> {
    let operand = if dst == rhs && dst != lhs {
        x64::movdqa_rr(buf, XMM15, rhs);
        XMM15
    } else {
        rhs
    };
    copy_xmm(buf, dst, lhs);
    operand
}

/// SSE2 mandatory prefix before REX, ModRM.reg for the destination.
fn emit_packed_conversion(
    code: &mut cap::Vec<u8>, kind: X64VecConvKind, vd: XReg, vs: XReg,
) using alloc: Alloc<'_> {
    match kind {
        X64VecConvKind::DqToPs => x64::vec_fp_bin(code, false, 0x5b, vd, vs),
        X64VecConvKind::PsToDq => x64::fp_bin(code, false, 0x5b, vd, vs),
        X64VecConvKind::PsToPd => x64::vec_fp_bin(code, false, 0x5a, vd, vs),
        X64VecConvKind::PdToPs => x64::vec_fp_bin(code, true, 0x5a, vd, vs),
        X64VecConvKind::DqToPd => x64::fp_bin(code, false, 0xe6, vd, vs),
    }
}

/// Save the entire source before touching XMM14, which can be both the
/// input and output spill register. Both temporary areas are disjoint and
/// at most 32 bytes each. No calls or frame accesses while RSP is displaced.
fn emit_conversion_lanes(
    code: &mut cap::Vec<u8>, op: Op, src: Ty, dst: Ty, in_range: bool,
    vs: XReg, vd: XReg, sw: VecW, dw: VecW,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let from = src.lane().bits(64);
    let to = dst.lane().bits(64);
    let input = u8_of(from / 8);
    let output = u8_of(to / 8);
    let bytes = sw.bytes() + dw.bytes();
    x64::alu_ri(&mut (&mut *code, alloc), true, 5, RSP, bytes);
    sw.store(code, false, vs, RSP, 0);
    if dst.bits(64) < 128 {
        // Define the unused high bytes before reloading a whole XMM.
        x64::vec_int_bin(code, 0xef, XMM14, XMM14);
        dw.store(code, false, XMM14, RSP, sw.bytes());
    }
    for lane in 0..i32_of(src.lanes()) {
        let src_off = lane * i32::from(input);
        let dst_off = sw.bytes() + lane * i32::from(output);
        if src.is_int() {
            x64::load_disp(&mut (&mut *code, alloc), input, R10, RSP, src_off);
            emit_int_to_fp(code, to == 64, op == Op::SitoFp, from, XMM14, R10)?;
        } else {
            x64::load_fp_disp(code, from == 64, XMM14, RSP, src_off);
            if dst.is_int() {
                emit_fp_to_integer(
                    code, from == 64, op == Op::FptoSi, to, R10, XMM14, in_range, [XMM14, XMM15],
                )?;
                x64::store_disp(&mut (&mut *code, alloc), output, R10, RSP, dst_off);
                continue;
            }
            if to == 64 {
                x64::cvtss2sd(code, XMM14, XMM14);
            } else {
                x64::cvtsd2ss(code, XMM14, XMM14);
            }
        }
        x64::store_fp_disp(code, to == 64, XMM14, RSP, dst_off);
    }
    dw.load(code, false, vd, RSP, sw.bytes());
    x64::alu_ri(&mut (&mut *code, alloc), true, 0, RSP, bytes);
    Ok(())
}

fn emit_x64_vec_inst<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    mut code: ScratchVecGuard<'a, u8>,
    inst: usize,
    op: Op,
    vec_ty: Option<(u32, bool, VecW)>,
    mask_ty: Option<u32>,
) -> Result<(ScratchVecGuard<'a, u8>, bool), TierError> using alloc: Alloc<'a> {
    let view = ctx.view;
    let has_avx2 = ctx.has_avx2;
    let has_avx512 = ctx.has_avx512;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let const_u64 = ctx.const_u64;
    let loc_of = ctx.loc_of;
    {
        {
            let int_bin = |buf: &mut cap::Vec<u8>, wide: bool, opc: u8, dst: XReg, a: XReg, b: XReg| {
                if has_avx2 {
                    x64::avx_vec_int_bin_w(buf, wide, opc, dst, a, b);
                } else {
                    let rhs_reg = sse_rhs(buf, dst, a, b);
                    x64::vec_int_bin(buf, opc, dst, rhs_reg);
                }
            };
            // 128-bit SSE2 & 256-bit AVX2 vector lane-mask comparison (`Icmp` -> `<lanes x i1>`).
            if mask_ty.is_some() && op == Op::Icmp {
                let at = to_idx(at_u32(view.data, inst));
                let cond = IntCond::from_word(at_u32(view.extra, at)).ok_or(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "invalid x86-64 vec icmp cond",
                })?;
                let a_v = at_u32(view.extra, at + 1);
                let b_v = at_u32(view.extra, at + 2);
                let (vsize, _, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(a_v)), has_avx2, has_avx512).ok_or(
                    TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 mask icmp" },
                )?;
                let l256 = vw == VecW::W256;
                let (vd, sp) = ctx.dst_vec(inst)?;
                let (is_eq, swap, invert) = match cond {
                    IntCond::Eq => (true, false, false),
                    IntCond::Ne => (true, false, true),
                    IntCond::Sgt | IntCond::Ugt => (false, false, false),
                    IntCond::Slt | IntCond::Ult => (false, true, false),
                    IntCond::Sle | IntCond::Ule => (false, false, true), // !(a > b)
                    IntCond::Sge | IntCond::Uge => (false, true, true),  // !(b > a)
                };
                let (left, right) = if swap { (b_v, a_v) } else { (a_v, b_v) };
                let mut lhs = ctx.load_vec(&mut code.0, left, XMM14)?;
                let mut rhs = ctx.load_vec(&mut code.0, right, XMM15)?;
                if matches!(cond, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge) {
                    // Flipping each lane's sign bit maps unsigned order to signed order.
                    if has_avx2 {
                        let sign_bit = 1u64 << ((8u32 << vsize) - 1);
                        x64::mov_imm64(&mut code.0, R10, sign_bit);
                        x64::mov_gpr_to_xmm(&mut code.0, vsize == 3, XMM13, R10);
                        x64::avx2_vpbroadcast(&mut code.0, l256, broadcast_width(vsize, inst)?, XMM13, XMM13);
                        x64::avx_vec_int_bin_w(&mut code.0, l256, 0xef, XMM14, lhs, XMM13);
                        x64::avx_vec_int_bin_w(&mut code.0, l256, 0xef, XMM15, rhs, XMM13);
                    } else {
                        let mask32 = match vsize {
                            0 => 0x8080_8080u64,
                            1 => 0x8000_8000u64,
                            _ => 0x8000_0000u64,
                        };
                        x64::mov_imm64(&mut code.0, R10, mask32);
                        x64::mov_gpr_to_xmm(&mut code.0, false, XMM13, R10);
                        x64::pshufd(&mut code.0, XMM13, XMM13, 0x00);
                        for (dst, src) in [(XMM14, lhs), (XMM15, rhs)] {
                            copy_xmm(&mut code.0, dst, src);
                            x64::vec_int_bin(&mut code.0, 0xef, dst, XMM13);
                        }
                    }
                    lhs = XMM14;
                    rhs = XMM15;
                }
                if has_avx2 && vsize == 3 {
                    x64::avx_vec_int_0f38(&mut code.0, l256, if is_eq { 0x29 } else { 0x37 }, vd, lhs, rhs);
                } else {
                    // PCMPEQ[BWD] and PCMPGT[BWD] have consecutive lane opcodes.
                    let opc = (if is_eq { 0x74 } else { 0x64 }) + u8_of(vsize.min(2));
                    int_bin(&mut code.0, l256, opc, vd, lhs, rhs);
                }
                if invert {
                    int_bin(&mut code.0, l256, 0x76, XMM15, XMM15, XMM15); // all ones
                    int_bin(&mut code.0, l256, 0xef, vd, vd, XMM15);
                }
                ctx.store_vec_spill(&mut code.0, vd, sp);
                return Ok((code, true));
            }

            if op == Op::Bitmask {
                let src = at_u32(view.data, inst);
                let (bits, vw) = x64_mask_lanes(&view, to_idx(src), has_avx2, has_avx512).ok_or(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "an x86-64 bitmask of other than a compare's mask",
                })?;
                let lanes = ty_at(view.tys, to_idx(src)).lanes();
                let (rd, sp) = ctx.dst_gpr(inst)?;
                let vs = ctx.load_vec(&mut code.0, src, XMM14)?;
                if bits == 16 {
                    // Saturating keeps each all-ones or zero lane: its bytes then hold the lanes.
                    copy_xmm(&mut code.0, XMM15, vs);
                    x64::packsswb(&mut code.0, XMM15, XMM15);
                    x64::movmsk(&mut code.0, false, x64::MovmskWidth::B8, rd, XMM15);
                } else {
                    let width = match bits {
                        8 => x64::MovmskWidth::B8,
                        32 => x64::MovmskWidth::B32,
                        64 => x64::MovmskWidth::B64,
                        _ => return Err(TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "unsupported x86-64 MOVMSK lane width",
                        }),
                    };
                    x64::movmsk(&mut code.0, vw == VecW::W256, width, rd, vs);
                }
                // A register wider than the lanes (a 64-bit vector's, or 16-bit lanes doubled).
                if lanes < 32 {
                    x64::alu_ri(&mut (&mut code.0, alloc), false, 4, rd, i32_of(u64::from((1u32 << lanes) - 1)));
                }
                ctx.store_gpr_spill(&mut code.0, rd, sp);
                return Ok((code, true));
            }
            if op == Op::Shuffle {
                // Reserve full register widths even for 64-bit vectors. Only their low
                // lanes are meaningful, but MOVDQU still accesses all 16 bytes.
                let mut o = view.operands(inst);
                let (a, b, mask) = (o.value(), o.value(), o.mask());
                let refuse = |what| TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what };
                let input_ty = ty_at(view.tys, to_idx(a.0));
                let (lsize, _, aw) = is_x64_vec_ty(input_ty, has_avx2, has_avx512).ok_or(refuse("non-vector x86-64 shuffle"))?;
                let output_ty = ty_at(view.tys, inst);
                let (_, _, dw) = is_x64_vec_ty(output_ty, has_avx2, has_avx512).ok_or(refuse("non-vector x86-64 shuffle result"))?;
                if input_ty == output_ty {
                    if let Some((src, imm)) = single_source_pshufd(input_ty, a.0, b.0, mask) {
                        let vs = ctx.load_vec(&mut code.0, src, XMM14)?;
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        x64::pshufd(&mut code.0, vd, vs, imm);
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                        return Ok((code, true));
                    }
                }
                let bytes = 2 * aw.bytes() + dw.bytes();
                if bytes > 128 {
                    return Err(refuse("an x86-64 shuffle past the 128-byte red zone"));
                }
                let lane = 1i32 << lsize;
                let Ok(lane_u8) = u8::try_from(lane) else {
                    return Err(refuse("x86-64 shuffle lane width exceeds u8"));
                };
                let n = input_ty.lanes();
                // Win64 has no red zone. Reload both spills before changing RSP.
                let win64 = ctx.func_abi == X64Abi::Win64;
                let a_off = if win64 { 0 } else { -bytes };
                let b_off = a_off + aw.bytes();
                let out_off = b_off + aw.bytes();
                let va = ctx.load_vec(&mut code.0, a.0, XMM14)?;
                let vb = ctx.load_vec(&mut code.0, b.0, XMM15)?;
                if win64 {
                    x64::alu_ri(&mut (&mut code.0, alloc), true, 5, RSP, bytes);
                }
                aw.store(&mut code.0, false, va, RSP, a_off);
                aw.store(&mut code.0, false, vb, RSP, b_off);
                for (i, &k) in (0i32..).zip(mask) {
                    if k >= 2 * n {
                        return Err(refuse("an x86-64 shuffle lane past both operands"));
                    }
                    let (base, index) = if k < n { (a_off, k) } else { (b_off, k - n) };
                    let Ok(index) = i32::try_from(index) else {
                        return Err(refuse("x86-64 shuffle lane index exceeds i32"));
                    };
                    let src = base + index * lane;
                    x64::load_disp(&mut (&mut code.0, alloc), lane_u8, R11, RSP, src);
                    x64::store_disp(&mut (&mut code.0, alloc), lane_u8, R11, RSP, out_off + i * lane);
                }
                let (vd, sp) = ctx.dst_vec(inst)?;
                if small_vec_ty(output_ty).is_some() {
                    x64::load_fp_disp(&mut code.0, true, vd, RSP, out_off);
                } else {
                    dw.load(&mut code.0, false, vd, RSP, out_off);
                }
                if win64 {
                    x64::alu_ri(&mut (&mut code.0, alloc), true, 0, RSP, bytes);
                }
                ctx.store_vec_spill(&mut code.0, vd, sp);
                return Ok((code, true));
            }

            // 128-bit SSE2, 256-bit AVX2 (`ymm`), and 512-bit AVX-512 (`zmm`, 256B/iter!) vector fast path!
            if let Some((vsize, vfp, vw)) = vec_ty {
                let l256 = vw == VecW::W256;
                let l512 = vw == VecW::W512;
                let zero_vec = |buf: &mut cap::Vec<u8>, dst: XReg| {
                    if l512 {
                        x64::avx512_int_bin(buf, false, 0xef, dst, dst, dst);
                    } else {
                        int_bin(buf, l256, 0xef, dst, dst, dst);
                    }
                };
                match op {
                    Op::Param => {}
                    Op::Uninit => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        zero_vec(&mut code.0, vd);
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Fpext | Op::Fptrunc | Op::SitoFp | Op::UitoFp | Op::FptoSi | Op::FptoUi => {
                        let src_v = at_u32(view.data, inst);
                        let src = ty_at(view.tys, to_idx(src_v));
                        let dst = ty_at(view.tys, inst);
                        let flags = view.flags(inst);
                        let invalid = || TierError::Refused {
                            tier: TIER, inst: Some(u32_of(inst)), what: "invalid x86-64 vector conversion",
                        };
                        let plan = X64VecConvPlan::plan_op(op, src, dst, flags, has_avx2).ok_or_else(invalid)?;
                        let vs = ctx.load_vec(&mut code.0, src_v, XMM14)?;
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        match plan {
                            X64VecConvPlan::Packed(kind) => emit_packed_conversion(&mut code.0, kind, vd, vs),
                            X64VecConvPlan::Lanes => {
                                let (_, _, sw) = is_x64_vec_ty(src, has_avx2, has_avx512).ok_or_else(invalid)?;
                                emit_conversion_lanes(
                                    &mut code.0, op, src, dst, flags.contains(Flags::IN_RANGE), vs, vd, sw, vw,
                                )?;
                            }
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Freeze | Op::Bitcast | Op::Sext | Op::Zext => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        let ext = if matches!(op, Op::Sext | Op::Zext) {
                            let src_ty = ty_at(view.tys, to_idx(src_v));
                            let dst_ty = ty_at(view.tys, inst);
                            x64_vec_int_ext_opc(op == Op::Sext, src_ty, dst_ty, has_avx2, has_avx512)
                        } else {
                            None
                        };
                        let vs = ctx.load_vec(&mut code.0, src_v, XMM14)?;
                        if let Some(opc) = ext {
                            x64::vpmovx_rr(&mut code.0, l256, opc, vd, vs);
                        } else if op != Op::Zext {
                            // Freeze, bitcast, or a mask sign extension preserves the bits.
                            if vd != vs {
                                if l512 {
                                    x64::avx512_int_bin(&mut code.0, false, 0xeb, vd, vs, vs);
                                } else if has_avx2 {
                                    x64::vmovdqa_rr(&mut code.0, l256, vd, vs);
                                } else {
                                    x64::movdqa_rr(&mut code.0, vd, vs);
                                }
                            }
                        } else if has_avx2 {
                            // Compare mask (`0` or all-ones per lane) -> `0` or `1` per lane.
                            x64::mov_imm64(&mut code.0, R10, 1);
                            x64::mov_gpr_to_xmm(&mut code.0, vsize == 3, XMM15, R10);
                            x64::avx2_vpbroadcast(&mut code.0, l256, broadcast_width(vsize, inst)?, XMM15, XMM15);
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xdb, vd, vs, XMM15);
                        } else {
                            let one32 = match vsize {
                                0 => 0x0101_0101u64,
                                1 => 0x0001_0001u64,
                                _ => 0x0000_0001u64,
                            };
                            x64::mov_imm64(&mut code.0, R10, one32);
                            x64::mov_gpr_to_xmm(&mut code.0, false, XMM15, R10);
                            x64::pshufd(&mut code.0, XMM15, XMM15, 0x00);
                            copy_xmm(&mut code.0, vd, vs);
                            x64::vec_int_bin(&mut code.0, 0xdb, vd, XMM15);
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Trunc => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        let src_ty = ty_at(view.tys, to_idx(src_v));
                        let dst_ty = ty_at(view.tys, inst);
                        let vs = ctx.load_vec(&mut code.0, src_v, XMM14)?;
                        let src_bytes = i32_of(u64::from(src_ty.elem().bits(64) / 8));
                        let dst_bytes = i32_of(u64::from(dst_ty.elem().bits(64) / 8));
                        let dst_u8 = u8::try_from(dst_bytes).unwrap_or(1);
                        let lanes = i32_of(u64::from(dst_ty.lanes()));
                        x64::alu_ri(&mut (&mut code.0, alloc), true, 5, RSP, 32); // sub rsp, 32
                        x64::vmovdqu_store(&mut code.0, true, vs, RSP, 0);
                        for k in 1..lanes {
                            x64::load_disp(&mut (&mut code.0, alloc), dst_u8, R10, RSP, k * src_bytes);
                            x64::store_disp(&mut (&mut code.0, alloc), dst_u8, R10, RSP, k * dst_bytes);
                        }
                        x64::vmovdqu_load(&mut code.0, false, vd, RSP, 0);
                        x64::alu_ri(&mut (&mut code.0, alloc), true, 0, RSP, 32); // add rsp, 32
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Splat => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        if !vfp && at_opt(const_u64, to_idx(src_v)) == Some(0) {
                            zero_vec(&mut code.0, vd);
                        } else {
                            let qword = vsize == 3;
                            let vs = if vfp {
                                ctx.load_xmm(&mut code.0, src_v, qword, XMM14)?
                            } else {
                                let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
                                // SSE2 needs a complete dword before PSHUFD.
                                let packed = if has_avx2 || matches!(vsize, 2 | 3) {
                                    rs
                                } else if vsize == 1 {
                                    x64::movzx_w(&mut code.0, R10, rs);
                                    x64::mov_rr(&mut (&mut code.0, alloc), false, R11, R10);
                                    x64::shift_ri(&mut code.0, false, 4, R11, 16);
                                    x64::alu_rr(&mut (&mut code.0, alloc), false, 0x09, R10, R11);
                                    R10
                                } else {
                                    x64::movzx_b(&mut code.0, R10, rs);
                                    x64::imul_rri(&mut code.0, false, R10, R10, 0x0101_0101i32);
                                    R10
                                };
                                x64::mov_gpr_to_xmm(&mut code.0, qword, vd, packed);
                                vd
                            };
                            if has_avx2 {
                                x64::avx2_vpbroadcast(&mut code.0, l256, broadcast_width(vsize, inst)?, vd, vs);
                            } else {
                                copy_xmm(&mut code.0, vd, vs);
                                if qword {
                                    x64::punpcklqdq(&mut code.0, vd, vd);
                                } else {
                                    x64::pshufd(&mut code.0, vd, vd, 0x00);
                                }
                            }
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Load => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let bits = ty_at(view.tys, inst).bits(64);
                        let (base, off) = ctx.mem_base_disp(&mut code.0, inst, op)?;
                        if bits < 32 {
                            x64::load_disp(&mut (&mut code.0, alloc), u8_of(bits / 8), R10, base, off);
                            x64::mov_gpr_to_xmm(&mut code.0, false, vd, R10);
                        } else if bits <= 64 {
                            x64::load_fp_disp(&mut code.0, bits == 64, vd, base, off);
                        } else {
                            vw.load(&mut code.0, has_avx2, vd, base, off);
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let va = ctx.load_vec(&mut code.0, at_u32(view.extra, at), XMM14)?;
                        let vb = ctx.load_vec(&mut code.0, at_u32(view.extra, at + 1), XMM15)?;
                        if op == Op::Mul && vsize == 2 {
                            x64::avx_vec_int_0f38(&mut code.0, l256, 0x40, vd, va, vb); // vpmulld
                        } else {
                            let opc = if op == Op::Add {
                                *PACKED_ADD.get(to_idx(vsize)).ok_or(TierError::Refused {
                                    tier: TIER, inst: Some(u32_of(inst)), what: "invalid x86-64 packed lane width",
                                })?
                            } else if op == Op::Sub {
                                *PACKED_SUB.get(to_idx(vsize)).ok_or(TierError::Refused {
                                    tier: TIER, inst: Some(u32_of(inst)), what: "invalid x86-64 packed lane width",
                                })?
                            } else if op == Op::Mul {
                                0xd5 // pmullw
                            } else if op == Op::And {
                                0xdb
                            } else if op == Op::Or {
                                0xeb
                            } else {
                                0xef // pxor
                            };
                            if l512 {
                                let w64 = matches!(op, Op::Add | Op::Sub) && vsize == 3;
                                x64::avx512_int_bin(&mut code.0, w64, opc, vd, va, vb);
                            } else {
                                int_bin(&mut code.0, l256, opc, vd, va, vb);
                            }
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => {
                        let (a_v, b_v) = ctx.binary_args(inst);
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        if vsize <= 1 {
                            let va = ctx.load_vec(&mut code.0, a_v, XMM14)?;
                            let vb = ctx.load_vec(&mut code.0, b_v, XMM15)?;
                            // Start with psubsb or psubusb. Add sets bit 2, word lanes set bit 0.
                            let signed = matches!(op, Op::SaddSat | Op::SsubSat);
                            let add = matches!(op, Op::SaddSat | Op::UaddSat);
                            let opc = (if signed { 0xe8 } else { 0xd8 }) | (u8::from(add) << 2) | u8_of(vsize);
                            int_bin(&mut code.0, l256, opc, vd, va, vb);
                        } else if has_avx2 && vsize == 2 && op == Op::UsubSat {
                            // `usub_sat(a, b) = umax(a, b) - b`: `XMM14` never aliases `vb` (`xmm0..13` or `XMM15`).
                            let va = ctx.load_vec(&mut code.0, a_v, XMM14)?;
                            let vb = ctx.load_vec(&mut code.0, b_v, XMM15)?;
                            x64::vpmaxud(&mut code.0, l256, XMM14, va, vb);
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xfa, vd, XMM14, vb); // vpsubd
                        } else if has_avx2 && vsize == 2 && op == Op::UaddSat {
                            // `uadd_sat(a, b) = b + umin(a, !b)`: zero overflow, zero register aliasing.
                            let vb_tmp = ctx.load_vec(&mut code.0, b_v, XMM14)?;
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0x76, XMM15, XMM15, XMM15); // all 1s
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xef, XMM14, vb_tmp, XMM15); // !b
                            let va = ctx.load_vec(&mut code.0, a_v, XMM15)?;
                            x64::vpminud(&mut code.0, l256, XMM14, va, XMM14); // umin(a, !b)
                            let vb = ctx.load_vec(&mut code.0, b_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xfe, vd, vb, XMM14); // vpaddd
                        } else {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x86-64 vector saturating op",
                            });
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Insert => {
                        let at = to_idx(at_u32(view.data, inst));
                        let vec_v = at_u32(view.extra, at);
                        let val_v = at_u32(view.extra, at + 1);
                        let lane = at_u32(view.extra, at + 2);
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let vs = ctx.load_vec(&mut code.0, vec_v, XMM14)?;
                        let vec_bytes = vw.bytes();
                        let lane_bytes: i32 = 1i32 << vsize;
                        let lane_off = i32_of(lane) * lane_bytes;
                        let Ok(lane_u8) = u8::try_from(lane_bytes) else {
                            return Err(TierError::Refused {
                                tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 vector insert lane width exceeds u8",
                            });
                        };
                        // Load scalar before adjusting `RSP` so any frame-relative spill load stays valid.
                        let value = if vfp {
                            ctx.load_xmm(&mut code.0, val_v, vsize == 3, XMM15)?
                        } else {
                            ctx.load_gpr(&mut code.0, val_v, R10)?
                        };
                        x64::alu_ri(&mut (&mut code.0, alloc), true, 5, RSP, vec_bytes);
                        vw.store(&mut code.0, false, vs, RSP, 0);
                        if vfp {
                            x64::store_fp_disp(&mut code.0, vsize == 3, value, RSP, lane_off);
                        } else {
                            x64::store_disp(&mut (&mut code.0, alloc), lane_u8, value, RSP, lane_off);
                        }
                        vw.load(&mut code.0, false, vd, RSP, 0);
                        x64::alu_ri(&mut (&mut code.0, alloc), true, 0, RSP, vec_bytes);
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Not => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let va = ctx.load_vec(&mut code.0, at_u32(view.data, inst), XMM14)?;
                        if has_avx2 {
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0x76, XMM15, XMM15, XMM15); // vpcmpeqd all-1s
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xef, vd, va, XMM15); // vpxor
                        } else {
                            x64::vec_int_bin(&mut code.0, 0x76, XMM15, XMM15); // pcmpeqd all-1s
                            copy_xmm(&mut code.0, vd, va);
                            x64::vec_int_bin(&mut code.0, 0xef, vd, XMM15); // pxor
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Neg => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let va = ctx.load_vec(&mut code.0, at_u32(view.data, inst), XMM14)?;
                        let sub_opc = match vsize {
                            0 => 0xf8u8,
                            1 => 0xf9,
                            2 => 0xfa,
                            _ => 0xfb,
                        };
                        if has_avx2 {
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xef, XMM15, XMM15, XMM15); // vpxor zero
                            x64::avx_vec_int_bin_w(&mut code.0, l256, sub_opc, vd, XMM15, va); // vpsub*
                        } else {
                            x64::vec_int_bin(&mut code.0, 0xef, XMM15, XMM15); // pxor zero
                            x64::vec_int_bin(&mut code.0, sub_opc, XMM15, va); // psub*
                            copy_xmm(&mut code.0, vd, XMM15);
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Shl | Op::Lshr | Op::Ashr => {
                        let (lhs_v, rhs_v) = ctx.binary_args(inst);
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        if has_avx2 && !l512 && (vsize == 2 || (vsize == 3 && op != Op::Ashr)) {
                            // AVX2 1-instruction per-lane variable shift (`vpsllvd`/`vpsrlvd`/`vpsravd`/
                            // `vpsllvq`/`vpsrlvq`), masking counts modulo lane width to match LIR semantics.
                            let vb = ctx.load_vec(&mut code.0, rhs_v, XMM15)?;
                            let mask = (8u64 << vsize) - 1;
                            x64::mov_imm64(&mut code.0, R10, mask);
                            x64::mov_gpr_to_xmm(&mut code.0, vsize == 3, XMM14, R10);
                            x64::avx2_vpbroadcast(&mut code.0, l256, broadcast_width(vsize, inst)?, XMM14, XMM14);
                            x64::avx_vec_int_bin_w(&mut code.0, l256, 0xdb, XMM15, vb, XMM14); // vpand
                            let va = ctx.load_vec(&mut code.0, lhs_v, XMM14)?;
                            let opc = if op == Op::Shl { 0x47u8 } else if op == Op::Lshr { 0x45 } else { 0x46 };
                            x64::avx_vec_int_0f38_w(&mut code.0, l256, vsize == 3, opc, vd, va, XMM15);
                        } else {
                            // Baseline SSE2 (`!has_avx2`), `i8`/`i16`, `i64` `ashr`, or 512-bit:
                            // spill both vectors to a temporary stack scratch (no red zone needed) and
                            // shift lane-by-lane with exact modulo-width LIR semantics.
                            let va = ctx.load_vec(&mut code.0, lhs_v, XMM14)?;
                            let vb = ctx.load_vec(&mut code.0, rhs_v, XMM15)?;
                            let vec_bytes = vw.bytes();
                            let lane_bytes: i32 = 1i32 << vsize;
                            let Ok(lane_u8) = u8::try_from(lane_bytes) else {
                                return Err(TierError::Refused {
                                    tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 vector shift lane width exceeds u8",
                                });
                            };
                            let lane_bits: u32 = 8u32 << vsize;
                            let lanes = vec_bytes / lane_bytes;
                            let ext = if op == Op::Shl { 4u8 } else if op == Op::Lshr { 5 } else { 7 };
                            x64::push_r64(&mut (&mut code.0, alloc), RCX);
                            x64::alu_ri(&mut (&mut code.0, alloc), true, 5, RSP, 2 * vec_bytes);
                            vw.store(&mut code.0, has_avx2, va, RSP, 0);
                            vw.store(&mut code.0, has_avx2, vb, RSP, vec_bytes);
                            for k in 0..lanes {
                                let off = k * lane_bytes;
                                x64::load_disp(&mut (&mut code.0, alloc), lane_u8, R10, RSP, off);
                                x64::load_disp(&mut (&mut code.0, alloc), lane_u8, RCX, RSP, vec_bytes + off);
                                if lane_bits < 32 {
                                    X64EmitCtx::extend_x64(&mut code.0, R10, R10, lane_bits, op == Op::Ashr);
                                    x64::alu_ri(&mut (&mut code.0, alloc), false, 4, RCX, i32_of(u64::from(lane_bits - 1)));
                                }
                                x64::shift_cl(&mut code.0, lane_bits == 64, ext, R10);
                                x64::store_disp(&mut (&mut code.0, alloc), lane_u8, R10, RSP, off);
                            }
                            vw.load(&mut code.0, has_avx2, vd, RSP, 0);
                            x64::alu_ri(&mut (&mut code.0, alloc), true, 0, RSP, 2 * vec_bytes);
                            x64::pop_r64(&mut (&mut code.0, alloc), RCX);
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Smin | Op::Smax | Op::Umin | Op::Umax => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let va = ctx.load_vec(&mut code.0, at_u32(view.extra, at), XMM14)?;
                        let vb = ctx.load_vec(&mut code.0, at_u32(view.extra, at + 1), XMM15)?;
                        let signed = matches!(op, Op::Smin | Op::Smax);
                        let max = matches!(op, Op::Smax | Op::Umax);
                        match (signed, max, vsize) {
                            (true, false, 2) => x64::vpminsd(&mut code.0, l256, vd, va, vb),
                            (true, true, 2) => x64::vpmaxsd(&mut code.0, l256, vd, va, vb),
                            (false, false, 2) => x64::vpminud(&mut code.0, l256, vd, va, vb),
                            (false, true, 2) => x64::vpmaxud(&mut code.0, l256, vd, va, vb),
                            (_, _, 0 | 1) => {
                                let lanes = match (signed, max) {
                                    (false, false) => PACKED_UMIN,
                                    (false, true) => PACKED_UMAX,
                                    (true, false) => PACKED_SMIN,
                                    (true, true) => PACKED_SMAX,
                                };
                                let (extended, opc) = *lanes.get(to_idx(vsize)).ok_or(TierError::Refused {
                                    tier: TIER, inst: Some(u32_of(inst)), what: "invalid x86-64 packed lane width",
                                })?;
                                if extended {
                                    x64::avx_vec_int_0f38(&mut code.0, l256, opc, vd, va, vb);
                                } else {
                                    x64::avx_vec_int_bin_w(&mut code.0, l256, opc, vd, va, vb);
                                }
                            }
                            _ => {
                                return Err(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "unsupported x86-64 vector min/max width",
                                });
                            }
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Select => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (cv, tv, fv) = (at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let fvi = to_idx(fv);
                        let is_zero_splat = view.op(fvi) == Op::Splat
                            && at_opt(const_u64, to_idx(at_u32(view.data, fvi))) == Some(0);
                        let vm = ctx.load_vec(&mut code.0, cv, XMM14)?;
                        let vt = ctx.load_vec(&mut code.0, tv, XMM15)?;
                        if is_zero_splat {
                            if has_avx2 {
                                x64::avx_vec_int_bin_w(&mut code.0, l256, 0xdb, vd, vt, vm); // vpand
                            } else if vd == vm && vd != vt {
                                x64::vec_int_bin(&mut code.0, 0xdb, vd, vt);
                            } else {
                                copy_xmm(&mut code.0, vd, vt);
                                x64::vec_int_bin(&mut code.0, 0xdb, vd, vm);
                            }
                        } else {
                            let vf = ctx.load_vec(&mut code.0, fv, XMM13)?;
                            if has_avx2 {
                                x64::avx2_vpblendvb(&mut code.0, l256, vd, vf, vt, vm);
                            } else {
                                copy_xmm(&mut code.0, XMM15, vt);
                                x64::vec_int_bin(&mut code.0, 0xdb, XMM15, vm); // true & mask
                                copy_xmm(&mut code.0, XMM14, vm);
                                x64::vec_int_bin(&mut code.0, 0xdf, XMM14, vf); // ~mask & false
                                x64::vec_int_bin(&mut code.0, 0xeb, XMM14, XMM15);
                                copy_xmm(&mut code.0, vd, XMM14);
                            }
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Fma | Op::Fmuladd => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let double = vsize == 3;
                        let fma_ops = ctx.fma_operands(op, inst, at);
                        if let Some((a_v, b_v, c_v)) = fma_ops {
                            let emit_vfmadd231 = |buf: &mut cap::Vec<u8>, dst: XReg, s1: XReg, s2: XReg| {
                                match (l256, double) {
                                    (false, false) => x64::vfmadd231ps_xmm(buf, dst, s1, s2),
                                    (false, true) => x64::vfmadd231pd_xmm(buf, dst, s1, s2),
                                    (true, false) => x64::vfmadd231ps_ymm(buf, dst, s1, s2),
                                    (true, true) => x64::vfmadd231pd_ymm(buf, dst, s1, s2),
                                }
                            };
                            let loc_a = at_loc(loc_of, to_idx(a_v));
                            let loc_b = at_loc(loc_of, to_idx(b_v));
                            let loc_c = at_loc(loc_of, to_idx(c_v));
                            let fold_spill = sp.is_some() && !matches!(loc_a, X64Loc::Xmm(_)) && !matches!(loc_c, X64Loc::Xmm(_));
                            if let (X64Loc::VecSpill(sb) | X64Loc::Vec256Spill(sb), true) = (loc_b, fold_spill) {
                                let vc = ctx.load_vec(&mut code.0, c_v, XMM14)?;
                                if vc != vd {
                                    x64::vmovdqa_rr(&mut code.0, l256, vd, vc);
                                }
                                let va = ctx.load_vec(&mut code.0, a_v, XMM15)?;
                                x64::fma3_vfmadd231_mem_w(&mut code.0, l256, double, true, vd, va, frame_reg, spill_off(spill_base, sb));
                            } else {
                                let va = ctx.load_vec(&mut code.0, a_v, XMM14)?;
                                let vb = ctx.load_vec(&mut code.0, b_v, XMM15)?;
                                let vc = if let X64Loc::Xmm(r) = loc_c {
                                    r
                                } else {
                                    let dst_c = if vd != va && vd != vb { vd } else if va != XMM14 && vb != XMM14 { XMM14 } else { XMM15 };
                                    ctx.load_vec(&mut code.0, c_v, dst_c)?
                                };
                                if vd == vc {
                                    emit_vfmadd231(&mut code.0, vd, va, vb);
                                } else if vd == va {
                                    x64::fma3_vfmadd213_w(&mut code.0, l256, double, true, vd, vb, vc);
                                } else if vd == vb {
                                    x64::fma3_vfmadd213_w(&mut code.0, l256, double, true, vd, va, vc);
                                } else {
                                    if has_avx2 {
                                        x64::vmovdqa_rr(&mut code.0, l256, vd, vc);
                                    } else {
                                        x64::movdqa_rr(&mut code.0, vd, vc);
                                    }
                                    emit_vfmadd231(&mut code.0, vd, va, vb);
                                }
                            }
                        } else if op == Op::Fmuladd {
                            let va = ctx.load_vec(&mut code.0, at_u32(view.extra, at), XMM14)?;
                            let vb = ctx.load_vec(&mut code.0, at_u32(view.extra, at + 1), XMM15)?;
                            let c_v = at_u32(view.extra, at + 2);
                            if has_avx2 {
                                x64::avx_vec_fp_bin_w(&mut code.0, l256, double, 0x59, XMM14, va, vb);
                                let vc = ctx.load_vec(&mut code.0, c_v, XMM15)?;
                                x64::avx_vec_fp_bin_w(&mut code.0, l256, double, 0x58, vd, XMM14, vc);
                            } else {
                                copy_xmm(&mut code.0, XMM14, va);
                                x64::vec_fp_bin(&mut code.0, double, 0x59, XMM14, vb);
                                let vc = ctx.load_vec(&mut code.0, c_v, XMM15)?;
                                x64::vec_fp_bin(&mut code.0, double, 0x58, XMM14, vc);
                                copy_xmm(&mut code.0, vd, XMM14);
                            }
                        } else {
                            let va = ctx.load_vec(&mut code.0, at_u32(view.extra, at), XMM14)?;
                            let vb = ctx.load_vec(&mut code.0, at_u32(view.extra, at + 1), XMM15)?;
                            let opc = x64_fp_bin_opcode(op, inst)?;
                            if has_avx2 {
                                x64::avx_vec_fp_bin_w(&mut code.0, l256, double, opc, vd, va, vb);
                            } else {
                                let rhs_reg = sse_rhs(&mut code.0, vd, va, vb);
                                x64::vec_fp_bin(&mut code.0, double, opc, vd, rhs_reg);
                            }
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Sqrt => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let double = vsize == 3;
                        let va = ctx.load_vec(&mut code.0, at_u32(view.data, inst), XMM14)?;
                        if has_avx2 {
                            x64::avx_vec_fp_bin_w(&mut code.0, l256, double, 0x51, vd, 0, va); // vsqrtps/vsqrtpd
                        } else {
                            x64::vec_fp_bin(&mut code.0, double, 0x51, vd, va); // sqrtps/sqrtpd
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Fneg | Op::Fabs => {
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        let double = vsize == 3;
                        let va = ctx.load_vec(&mut code.0, at_u32(view.data, inst), XMM14)?;
                        let sign = if double { 1u64 << 63 } else { 1u64 << 31 };
                        let (mask, bit_opc) = if op == Op::Fneg { (sign, 0xef) } else { (sign - 1, 0xdb) };
                        x64::mov_imm64(&mut code.0, R10, mask);
                        x64::mov_gpr_to_xmm(&mut code.0, double, XMM15, R10);
                        if has_avx2 {
                            x64::avx2_vpbroadcast(&mut code.0, l256, broadcast_width(vsize, inst)?, XMM15, XMM15);
                            x64::avx_vec_int_bin_w(&mut code.0, l256, bit_opc, vd, va, XMM15);
                        } else {
                            if double {
                                x64::punpcklqdq(&mut code.0, XMM15, XMM15);
                            } else {
                                x64::pshufd(&mut code.0, XMM15, XMM15, 0x00);
                            }
                            copy_xmm(&mut code.0, vd, va);
                            x64::vec_int_bin(&mut code.0, bit_opc, vd, XMM15);
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::TargetIntrinsic => {
                        let at = to_idx(at_u32(view.data, inst));
                        let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
                        let (vd, sp) = ctx.dst_vec(inst)?;
                        if name == b"blaze.neon.tbl16" {
                            let tbl_v = at_u32(view.extra, at + 2);
                            let idx_v = at_u32(view.extra, at + 3);
                            // NEON `tbl16` zeroes any lane with `idx >= 16`; x86 `vpshufb` zeroes when bit 7 is set
                            // (`idx >= 128`) and masks low 4 bits otherwise. Saturating-adding `0x70` (`112`) maps:
                            // - `0..=15`    -> `0x70..=0x7f` (bit 7 = 0, low nibble unchanged -> `tbl[idx]`)
                            // - `16..=127`  -> `0x80..=0xef` (bit 7 = 1 -> `0`)
                            // - `128..=255` -> `0xf0..=0xff` (bit 7 = 1 -> `0`)
                            x64::mov_imm64(&mut code.0, R10, 0x70);
                            x64::mov_gpr_to_xmm(&mut code.0, false, XMM15, R10);
                            x64::avx2_vpbroadcast(&mut code.0, false, x64::OperandWidth::B8, XMM15, XMM15);
                            let vi = ctx.load_vec(&mut code.0, idx_v, XMM14)?;
                            x64::avx_vec_int_bin_w(&mut code.0, false, 0xdc, XMM15, vi, XMM15); // vpaddusb
                            let vt = ctx.load_vec(&mut code.0, tbl_v, XMM14)?;
                            x64::vpshufb_xmm(&mut code.0, vd, vt, XMM15);
                        } else if name == b"blaze.neon.sdot" || name == b"blaze.neon.udot" {
                            let acc_v = at_u32(view.extra, at + 2);
                            let a_v = at_u32(view.extra, at + 3);
                            let b_v = at_u32(view.extra, at + 4);
                            let signed = name == b"blaze.neon.sdot";
                            for (value, scratch) in [(a_v, XMM14), (b_v, XMM15)] {
                                let src = ctx.load_vec(&mut code.0, value, scratch)?;
                                if signed {
                                    x64::vpmovsxbw_ymm(&mut code.0, scratch, src);
                                } else {
                                    x64::vpmovzxbw_ymm(&mut code.0, scratch, src);
                                }
                            }
                            // Exact 16-bit -> 32-bit pairwise multiply-add (ZERO 16-bit saturation overflow even
                            // for `(-128)*(-128)` in `sdot` or `255*255` in `udot`!), then horizontal pairwise add.
                            x64::vpmaddwd_ymm(&mut code.0, XMM14, XMM14, XMM15);
                            x64::avx2_vextracti128(&mut code.0, XMM15, XMM14, 1);
                            x64::vphaddd_xmm(&mut code.0, XMM14, XMM14, XMM15);
                            let vc = ctx.load_vec(&mut code.0, acc_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code.0, false, 0xfe, vd, vc, XMM14); // vpaddd
                        } else if name == b"llvm.x86.ssse3.pshuf.b.128" || name == b"llvm.x86.avx2.pshuf.b" {
                            let tbl_v = at_u32(view.extra, at + 2);
                            let idx_v = at_u32(view.extra, at + 3);
                            let vt = ctx.load_vec(&mut code.0, tbl_v, XMM14)?;
                            let vi = ctx.load_vec(&mut code.0, idx_v, XMM15)?;
                            if name == b"llvm.x86.avx2.pshuf.b" {
                                x64::vpshufb_ymm(&mut code.0, vd, vt, vi);
                            } else if has_avx2 {
                                x64::vpshufb_xmm(&mut code.0, vd, vt, vi);
                            } else {
                                let rhs_reg = sse_rhs(&mut code.0, vd, vt, vi);
                                x64::pshufb_xmm(&mut code.0, vd, rhs_reg);
                            }
                        } else {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x86-64 vector target_intrinsic",
                            });
                        }
                        ctx.store_vec_spill(&mut code.0, vd, sp);
                    }
                    Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
                    | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
                    | Op::Cancelled | Op::GpuDiscard | Op::Call | Op::CallIndirect | Op::Asm | Op::TlsAddr
                    | Op::Frem | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
                    | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
                    | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::GpuBarrier
                    | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::DynAlloca | Op::StackRestore
                    | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
                    | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddOverflow | Op::SaddOverflow
                    | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz
                    | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::FminNum
                    | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Floor | Op::Ceil
                    | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Assume | Op::PtrAdd | Op::PtrAddr
                    | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr
                    | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Extract | Op::Shuffle | Op::Swizzle
                    | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
                    | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
                    | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::Project
                    | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::AddrSpaceCast
                    | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample | Op::RayQuery
                    | Op::StackSave => {
                        return Err(TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "unsupported x86-64 vector op",
                        });
                    }
                }
                return Ok((code, true));
            }
            if op == Op::Store {
                let at = to_idx(at_u32(view.data, inst));
                let st_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
                let width = if st_ty == Ty::F128 {
                    Some(VecW::W128)
                } else {
                    is_x64_vec_ty(st_ty, has_avx2, has_avx512).map(|(_, _, width)| width)
                };
                if let Some(vw) = width {
                    let vs = ctx.load_vec(&mut code.0, at_u32(view.extra, at), XMM14)?;
                    let bits = st_ty.bits(64);
                    let (base, off) = ctx.mem_base_disp(&mut code.0, inst, op)?;
                    if bits < 32 {
                        x64::mov_xmm_to_gpr(&mut code.0, false, R10, vs);
                        x64::store_disp(&mut (&mut code.0, alloc), u8_of(bits / 8), R10, base, off);
                    } else if bits <= 64 {
                        x64::store_fp_disp(&mut code.0, bits == 64, vs, base, off);
                    } else {
                        vw.store(&mut code.0, has_avx2, vs, base, off);
                    }
                    return Ok((code, true));
                }
            }
            if op == Op::Extract {
                let (vec_v, lane) = ctx.binary_args(inst);
                let (vsize, vfp, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                    TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 extract" },
                )?;
                let lanes_per_128 = 16u32 >> vsize;
                let chunk128 = lane / lanes_per_128;
                let lane128 = lane % lanes_per_128;
                // Load source vector using `XMM15` so `dst_xmm`'s `XMM14` spill scratch never collides.
                let vs = ctx.load_vec(&mut code.0, vec_v, XMM15)?;
                let src128 = match vw {
                    VecW::W128 => vs,
                    VecW::W256 => {
                        if chunk128 == 0 {
                            vs
                        } else {
                            x64::avx2_vextracti128(&mut code.0, XMM15, vs, 1);
                            XMM15
                        }
                    }
                    VecW::W512 => {
                        let chunk256 = chunk128 / 2;
                        let sub128 = chunk128 % 2;
                        if chunk256 == 1 {
                            x64::avx512_vextracti64x4(&mut code.0, XMM15, vs, 1);
                            if sub128 == 1 {
                                x64::avx2_vextracti128(&mut code.0, XMM15, XMM15, 1);
                            }
                            XMM15
                        } else if sub128 == 1 {
                            x64::avx2_vextracti128(&mut code.0, XMM15, vs, 1);
                            XMM15
                        } else {
                            vs
                        }
                    }
                };
                if vfp {
                    let double = vsize == 3;
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    if lane128 == 0 {
                        copy_xmm(&mut code.0, vd, src128);
                    } else {
                        // 0xee puts both dwords of the upper f64 in the low half.
                        let shuffle = if double { 0xee } else { u8_of(lane128) };
                        x64::pshufd(&mut code.0, vd, src128, shuffle);
                    }
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                } else {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    // Bring the containing dword (or qword) down once, then isolate subword lanes.
                    let group = match vsize {
                        3 | 2 => lane128,
                        1 => lane128 / 2,
                        _ => lane128 / 4,
                    };
                    let xmm_src = if group == 0 {
                        src128
                    } else {
                        let shuffle = if vsize == 3 { 0xee } else { u8_of(group) };
                        x64::pshufd(&mut code.0, XMM14, src128, shuffle);
                        XMM14
                    };
                    x64::mov_xmm_to_gpr(&mut code.0, vsize == 3, rd, xmm_src);
                    if vsize == 1 {
                        if lane128 % 2 == 1 {
                            x64::shift_ri(&mut code.0, false, 5, rd, 16);
                        } else {
                            x64::movzx_w(&mut code.0, rd, rd);
                        }
                    } else if !matches!(vsize, 2 | 3) {
                        let byte_in_dword = lane128 % 4;
                        if byte_in_dword > 0 {
                            x64::shift_ri(&mut code.0, false, 5, rd, u8_of(byte_in_dword * 8));
                        }
                        if byte_in_dword < 3 {
                            x64::movzx_b(&mut code.0, rd, rd);
                        }
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                return Ok((code, true));
            }
            if matches!(
                op,
                Op::ReduceAdd
                    | Op::ReduceAnd
                    | Op::ReduceOr
                    | Op::ReduceXor
                    | Op::ReduceUmax
                    | Op::ReduceUmin
                    | Op::ReduceSmax
                    | Op::ReduceSmin
                    | Op::ReduceFadd
            ) {
                if op == Op::ReduceFadd {
                    let (start_v, vec_v) = ctx.binary_args(inst);
                    let (vsize, _, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                        TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce_fadd" },
                    )?;
                    let l256 = vw == VecW::W256;
                    let double = vsize == 3;
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let vs = ctx.load_vec(&mut code.0, vec_v, XMM14)?;
                    if l256 {
                        x64::avx2_vextracti128(&mut code.0, XMM15, vs, 1);
                        x64::avx_vec_fp_bin_w(&mut code.0, false, double, 0x58, XMM14, vs, XMM15);
                    } else {
                        x64::movdqa_rr(&mut code.0, XMM14, vs);
                    }
                    x64::pshufd(&mut code.0, XMM15, XMM14, 0x4e); // swap high/low 64b
                    if !double {
                        x64::vec_fp_bin(&mut code.0, false, 0x58, XMM14, XMM15);
                        x64::pshufd(&mut code.0, XMM15, XMM14, 0xb1);
                    }
                    x64::fp_bin(&mut code.0, double, 0x58, XMM14, XMM15);
                    // The last shuffle frees XMM15. A spilled destination is XMM14 itself.
                    let seed = ctx.load_xmm(&mut code.0, start_v, double, XMM15)?;
                    x64::fp_bin(&mut code.0, double, 0x58, XMM14, seed);
                    copy_fp(&mut code.0, double, vd, XMM14);
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                } else {
                    let vec_v = at_u32(view.data, inst);
                    let (vsize, _, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                        TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce" },
                    )?;
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let vs = ctx.load_vec(&mut code.0, vec_v, XMM14)?;
                    let (is_0f38, opc) = x64_reduce_int_opc(op, vsize, vw, has_avx2).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 reduce op",
                    })?;
                    let emit_red_bin = |buf: &mut cap::Vec<u8>, l256_w: bool, dst: XReg, a: XReg, b: XReg| {
                        if is_0f38 {
                            x64::avx_vec_int_0f38(buf, l256_w, opc, dst, a, b);
                        } else if has_avx2 || l256_w {
                            x64::avx_vec_int_bin_w(buf, l256_w, opc, dst, a, b);
                        } else {
                            copy_xmm(buf, dst, a);
                            x64::vec_int_bin(buf, opc, dst, b);
                        }
                    };
                    match vw {
                        VecW::W512 => {
                            // 512b -> 256b -> 128b horizontal AVX-512 reduction!
                            x64::avx512_vextracti64x4(&mut code.0, XMM15, vs, 1);
                            emit_red_bin(&mut code.0, true, XMM14, vs, XMM15);
                            x64::avx2_vextracti128(&mut code.0, XMM15, XMM14, 1);
                            emit_red_bin(&mut code.0, false, XMM14, XMM14, XMM15);
                        }
                        VecW::W256 => {
                            x64::avx2_vextracti128(&mut code.0, XMM15, vs, 1);
                            emit_red_bin(&mut code.0, false, XMM14, vs, XMM15);
                        }
                        VecW::W128 => {
                            x64::movdqa_rr(&mut code.0, XMM14, vs);
                        }
                    }
                    let elem_bytes = 1u8 << vsize;
                    // A 64-bit vector folds its own 8 bytes: the halving starts at 4.
                    let mut step = if small_vec_ty(ty_at(view.tys, to_idx(vec_v))).is_some() { 4u8 } else { 8u8 };
                    while step >= elem_bytes {
                        x64::movdqa_rr(&mut code.0, XMM15, XMM14);
                        x64::psrldq(&mut code.0, XMM15, step);
                        emit_red_bin(&mut code.0, false, XMM14, XMM14, XMM15);
                        step >>= 1;
                    }
                    x64::mov_xmm_to_gpr(&mut code.0, vsize == 3, rd, XMM14);
                    if vsize < 2 {
                        X64EmitCtx::narrow_x64(&mut code.0, rd, 8 << vsize);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                return Ok((code, true));
            }
        }
    }
    Ok((code, false))
}

pub(crate) fn emit_x64_intrinsic_trap<'a>(
    buf: &mut cap::Vec<u8>, out: &mut Emitted<'a>, ordinal: Option<u32>,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let Ok(at) = u32::try_from(buf.len()) else {
        return Err(TierError::TooLarge { tier: TIER, what: "x86-64 trap offset exceeds u32" });
    };
    with alloc = out.allocator() {
        out.traps.push(TrapRow {
            at,
            kind: TrapKind::Intrinsic,
            site: ordinal.map(|ord| (0, ord)),
            held: Held::Unknown,
            subject: None,
        });
    }
    x64::ud2(&mut (&mut *buf, alloc));
    Ok(())
}

/// A pushed source must be read from its saved slot even if the register
/// now holds a partial result. Frame-relative spills ignore temporary pushes.
fn load_saved_x64_half<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    buf: &mut cap::Vec<u8>,
    v: u32,
    hi: bool,
    scratch: XReg,
    sp_adj: i32,
    saved_offset: impl FnOnce(XReg) -> Option<i32>,
) -> Result<XReg, TierError> using alloc: Alloc<'_> {
    let loc = at_loc(ctx.loc_of, to_idx(v));
    if let X64Loc::GprPair(lo_reg, hi_reg) = loc {
        let reg = if hi { hi_reg } else { lo_reg };
        let Some(off) = saved_offset(reg) else { return Ok(reg) };
        x64::load_disp(&mut (&mut *buf, alloc), 8, scratch, RSP, off);
    } else if let X64Loc::PairSpill(lo_slot, hi_slot) = loc {
        let slot = if hi { hi_slot } else { lo_slot };
        x64::load_disp(&mut (&mut *buf, alloc), 8, scratch, ctx.frame_reg, ctx.adjusted_spill(slot, sp_adj)?);
    } else {
        return Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 i128 pair" });
    }
    Ok(scratch)
}

/// Emits native x86-64 2-GPR (`GprPair` / `PairSpill`) machine code for `Ty::I128` instructions:
/// constants, `Add` (`add+adc`), `Sub` (`sub+sbb`), `Neg`, `Mul` (`mul` + cross `imul`),
/// `Udiv`/`Sdiv`/`Urem`/`Srem` (with traps + SysV64 `__udivti3`/`__divti3`/`__umodti3`/`__modti3`),
/// `UaddSat`/`UsubSat`/`SaddSat`/`SsubSat`, `And`/`Or`/`Xor`/`Not`, `Shl`/`Lshr`/`Ashr`
/// (`shld`/`shrd` + shift >= 64), `Bswap`, `Clz`/`Ctz`/`Popcnt`, `Umin`/`Umax`/`Smin`/`Smax`,
/// `Icmp` (signed & unsigned 128-bit compare), `Zext`/`Sext`/`Trunc`, `Select`, and 128-bit
/// `Load`/`Store`.
#[expect(clippy::too_many_arguments, reason = "i128 opcode emission in Phase 4")]
fn emit_x64_i128_inst<'a>(
    ctx: &mut X64EmitCtx<'_, 'a>,
    mut code: ScratchVecGuard<'a, u8>,
    out: &mut Emitted<'a>,
    gpr_moves: &mut cap::Vec<(X64Loc, X64Loc)>,
    inst: usize,
    op: Op,
    ty: Ty,
    bits: u32,
) -> Result<(ScratchVecGuard<'a, u8>, bool), TierError> using alloc: Alloc<'a> {
    let view = ctx.view;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let loc_of = ctx.loc_of;
    let dst_loc = at_loc(loc_of, inst);

    let mem_disp = |buf: &mut cap::Vec<u8>| -> Result<(XReg, i32, i32), TierError> {
        let (reg, disp) = ctx.mem_base_disp(buf, inst, op)?;
        Ok(X64EmitCtx::pair_mem_disp(buf, reg, disp))
    };
    let cmp_half = |buf: &mut cap::Vec<u8>, lhs, rhs, hi| -> Result<(), TierError> {
        let a = ctx.load_pair_half(buf, lhs, hi, R10, 0)?;
        let b = ctx.load_pair_half(buf, rhs, hi, R11, 0)?;
        x64::alu_rr(&mut (&mut *buf, alloc), true, 0x39, a, b);
        Ok(())
    };

    // 1. 128-bit `Store` (`ty == Ty::NONE`, value type is `Ty::I128`).
    if op == Op::Store {
        let at = to_idx(at_u32(view.data, inst));
        let val = at_u32(view.extra, at);
        if !is_i128_ty(ty_at(view.tys, to_idx(val))) {
            return Ok((code, false));
        }
        if view.flags(inst).contains(Flags::VOLATILE) {
            // Pack before touching the destination. Both halves may reload via R10.
            let (base, off) = ctx.mem_base_disp(&mut code.0, inst, op)?;
            let lo = ctx.load_pair_half(&mut code.0, val, false, R10, 0)?;
            x64::mov_gpr_to_xmm(&mut code.0, true, XMM14, lo);
            let hi = ctx.load_pair_half(&mut code.0, val, true, R10, 0)?;
            x64::mov_gpr_to_xmm(&mut code.0, true, XMM15, hi);
            x64::punpcklqdq(&mut code.0, XMM14, XMM15);
            x64::movdqu_store(&mut (&mut code.0, alloc), XMM14, base, off);
            return Ok((code, true));
        }
        let (base_reg, off, off_hi) = mem_disp(&mut code.0)?;
        let r_lo = ctx.load_pair_half(&mut code.0, val, false, R10, 0)?;
        x64::store_disp(&mut (&mut code.0, alloc), 8, r_lo, base_reg, off);
        let r_hi = ctx.load_pair_half(&mut code.0, val, true, R10, 0)?;
        x64::store_disp(&mut (&mut code.0, alloc), 8, r_hi, base_reg, off_hi);
        return Ok((code, true));
    }

    // 2. `Trunc` from `Ty::I128` -> scalar int (`<= 64` bits).
    if op == Op::Trunc {
        let src_v = at_u32(view.data, inst);
        if !is_i128_ty(ty_at(view.tys, to_idx(src_v))) {
            return Ok((code, false));
        }
        let (rd, sp) = ctx.dst_gpr(inst)?;
        let r_lo = ctx.load_pair_half(&mut code.0, src_v, false, R10, 0)?;
        copy_gpr(&mut code.0, true, rd, r_lo);
        X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
        ctx.store_gpr_spill(&mut code.0, rd, sp);
        return Ok((code, true));
    }

    // 3. `Icmp` on `Ty::I128` operands -> `i1` in GPR.
    if op == Op::Icmp {
        let at = to_idx(at_u32(view.data, inst));
        let a_v = at_u32(view.extra, at + 1);
        if !is_i128_ty(ty_at(view.tys, to_idx(a_v))) {
            return Ok((code, false));
        }
        let cond = IntCond::from_word(at_u32(view.extra, at)).ok_or(TierError::Refused {
            tier: TIER,
            inst: Some(u32_of(inst)),
            what: "invalid x86-64 i128 icmp cond",
        })?;
        let b_v = at_u32(view.extra, at + 2);
        let (rd, sp) = ctx.dst_gpr(inst)?;
        let order = match cond {
            IntCond::Eq | IntCond::Ne => None,
            IntCond::Ult => Some((Cc::B, Cc::B)),
            IntCond::Ule => Some((Cc::B, Cc::Be)),
            IntCond::Ugt => Some((Cc::A, Cc::A)),
            IntCond::Uge => Some((Cc::A, Cc::Ae)),
            IntCond::Slt => Some((Cc::L, Cc::B)),
            IntCond::Sle => Some((Cc::L, Cc::Be)),
            IntCond::Sgt => Some((Cc::G, Cc::A)),
            IntCond::Sge => Some((Cc::G, Cc::Ae)),
        };
        match order {
            None => {
                cmp_half(&mut code.0, a_v, b_v, false)?;
                let neq = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                cmp_half(&mut code.0, a_v, b_v, true)?;
                patch_here(code.as_mut_slice(), neq)?;
                x64::setcc_zext(&mut code.0, if cond == IntCond::Eq { Cc::E } else { Cc::Ne }, rd);
            }
            Some((hi_cc, lo_cc)) => {
                cmp_half(&mut code.0, a_v, b_v, true)?;
                let to_eq = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                x64::setcc_zext(&mut code.0, hi_cc, rd);
                let to_done = x64::jmp_rel32(&mut (&mut code.0, alloc));
                patch_here(code.as_mut_slice(), to_eq)?;
                cmp_half(&mut code.0, a_v, b_v, false)?;
                x64::setcc_zext(&mut code.0, lo_cc, rd);
                patch_here(code.as_mut_slice(), to_done)?;
            }
        }
        ctx.store_gpr_spill(&mut code.0, rd, sp);
        return Ok((code, true));
    }

    // 3b. 128-bit overflow ops (`{ i128, iN }` stored in `WideOvfSpill(base)` as `lo`, `hi`, `ovf`).
    if is_x64_wide_ovf_pair(&view, ty)
        && matches!(
            op,
            Op::UaddOverflow
                | Op::SaddOverflow
                | Op::UsubOverflow
                | Op::SsubOverflow
                | Op::UmulOverflow
                | Op::SmulOverflow
        )
    {
        let X64Loc::WideOvfSpill(base_slot) = dst_loc else {
            return Ok((code, true));
        };
        let (lhs, rhs) = ctx.binary_args(inst);
        if matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow) {
            let is_sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
            ctx.emit_i128_add_sub(&mut code.0, lhs, rhs, is_sub)?;
            // `store_disp` preserves `CF` and `OF` from `adc`/`sbb`.
            x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, base_slot));
            x64::store_disp(&mut (&mut code.0, alloc), 8, R11, frame_reg, spill_off(spill_base, base_slot + 1));
            let cc = if matches!(op, Op::UaddOverflow | Op::UsubOverflow) { Cc::B } else { Cc::O };
            x64::setcc_zext(&mut code.0, cc, R10);
            x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, base_slot + 2));
        } else if matches!(op, Op::UmulOverflow | Op::SmulOverflow) {
            // Save 7 scratch GPRs so `a0=RDI, a1=RSI, b0=RCX, b1=R8, sign=R9, RAX:RDX` are free.
            let saved_regs = [RAX, RCX, RDX, RDI, RSI, R8, R9];
            let sp_adj = i32_of(saved_regs.len()) * 8;
            let mut offsets = [None; 16];
            for (i, &reg) in saved_regs.iter().enumerate() {
                x64::push_r64(&mut (&mut code.0, alloc), reg);
                set_at(&mut offsets, to_idx(reg), Some(sp_adj - 8 * (i32_of(i) + 1)));
            }
            let saved_offset = |reg: XReg| offsets.get(to_idx(reg)).copied().flatten();
            for (v, hi, dst) in [(lhs, false, RDI), (lhs, true, RSI), (rhs, false, RCX), (rhs, true, R8)] {
                let src = load_saved_x64_half(ctx, &mut code.0, v, hi, dst, sp_adj, saved_offset)?;
                copy_gpr(&mut code.0, true, dst, src);
            }

            let signed = op == Op::SmulOverflow;
            if signed {
                // Conditionally negate each operand as (value ^ sign) - sign.
                for (lo, hi, sign) in [(RDI, RSI, R10), (RCX, R8, R11)] {
                    x64::mov_rr(&mut (&mut code.0, alloc), true, sign, hi);
                    x64::shift_ri(&mut code.0, true, 7, sign, 63);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, lo, sign);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, hi, sign);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x29, lo, sign);
                    x64::sbb_rr(&mut code.0, hi, sign);
                }
                // `R9 = sign(a) ^ sign(b)` (all-1s if signed product is negative).
                x64::mov_rr(&mut (&mut code.0, alloc), true, R9, R10);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, R9, R11);
            }

            // Unsigned 128x128 -> `(RAX=lo, RDX=hi, R11=overflow)`.
            // 1. Both high halves non-zero (`a1 != 0 && b1 != 0`) -> overflow.
            x64::test_rr(&mut (&mut code.0, alloc), true, RSI, RSI);
            x64::setcc_zext(&mut code.0, Cc::Ne, R10);
            x64::test_rr(&mut (&mut code.0, alloc), true, R8, R8);
            x64::setcc_zext(&mut code.0, Cc::Ne, R11);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, R11, R10);
            // 2. `a0 * b1` -> high half in `RDX` must be 0; save low half in `R8`.
            x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, RDI);
            x64::mul_r64(&mut code.0, R8);
            x64::test_rr(&mut (&mut code.0, alloc), true, RDX, RDX);
            x64::setcc_zext(&mut code.0, Cc::Ne, R10);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R11, R10);
            x64::mov_rr(&mut (&mut code.0, alloc), true, R8, RAX);
            // 3. `a1 * b0` -> high half in `RDX` must be 0; add low half to `R8` with carry check.
            x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, RSI);
            x64::mul_r64(&mut code.0, RCX);
            x64::test_rr(&mut (&mut code.0, alloc), true, RDX, RDX);
            x64::setcc_zext(&mut code.0, Cc::Ne, R10);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R11, R10);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, R8, RAX);
            x64::setcc_zext(&mut code.0, Cc::B, R10);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R11, R10);
            // 4. `a0 * b0` -> `RAX=lo`, `RDX=(a0*b0)_hi + R8` with carry check.
            x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, RDI);
            x64::mul_r64(&mut code.0, RCX);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, RDX, R8);
            x64::setcc_zext(&mut code.0, Cc::B, R10);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R11, R10);

            if signed {
                // Restore product sign: `RAX:RDX = (RAX:RDX ^ R9) - R9`.
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, RAX, R9);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, RDX, R9);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x29, RAX, R9);
                x64::sbb_rr(&mut code.0, RDX, R9);
                // Signed overflow if result != 0 and sign(result) != expected sign (`R9`).
                x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, R10, R9);
                x64::shift_ri(&mut code.0, true, 5, R10, 63);
                x64::mov_rr(&mut (&mut code.0, alloc), true, RDI, RAX);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, RDI, RDX);
                x64::test_rr(&mut (&mut code.0, alloc), true, RDI, RDI);
                x64::setcc_zext(&mut code.0, Cc::Ne, RDI);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, R10, RDI);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R11, R10);
            }

            x64::store_disp(&mut (&mut code.0, alloc), 8, RAX, frame_reg, ctx.adjusted_spill(base_slot, sp_adj)?);
            x64::store_disp(&mut (&mut code.0, alloc), 8, RDX, frame_reg, ctx.adjusted_spill(base_slot + 1, sp_adj)?);
            x64::store_disp(&mut (&mut code.0, alloc), 8, R11, frame_reg, ctx.adjusted_spill(base_slot + 2, sp_adj)?);
            for &r in saved_regs.iter().rev() {
                x64::pop_r64(&mut (&mut code.0, alloc), r);
            }
        }
        return Ok((code, true));
    }

    if !is_i128_ty(ty) {
        return Ok((code, false));
    }

    let load_into = |buf: &mut cap::Vec<u8>, v, hi, dst, adj| -> Result<(), TierError> {
        let src = ctx.load_pair_half(buf, v, hi, dst, adj)?;
        copy_gpr(buf, true, dst, src);
        Ok(())
    };
    let load_scratch = |buf: &mut cap::Vec<u8>, v, adj| {
        load_into(buf, v, false, R10, adj)?;
        load_into(buf, v, true, R11, adj)
    };
    let copy_pair = |buf: &mut cap::Vec<u8>, v| -> Result<(), TierError> {
        let lo = ctx.load_pair_half(buf, v, false, R10, 0)?;
        let hi = ctx.load_pair_half(buf, v, true, R11, 0)?;
        ctx.store_pair_from_scratch(buf, dst_loc, lo, hi);
        Ok(())
    };

    // 4. All instructions producing a `Ty::I128` result (calls/invokes are handled by `emit_x64_fp_call_ctrl_inst`).
    match op {
        Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect => {
            return Ok((code, false));
        }
        Op::Param => {}
        Op::Uninit => {
            x64::mov_imm64(&mut code.0, R10, 0);
            x64::mov_imm64(&mut code.0, R11, 0);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Iconst | Op::IconstWide => {
            let (lo, hi) = extract_const_i128(&view, inst).ok_or(TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "invalid x86-64 i128 constant",
            })?;
            if let X64Loc::GprPair(d_lo, d_hi) = dst_loc {
                x64::mov_imm64(&mut code.0, d_lo, lo);
                x64::mov_imm64(&mut code.0, d_hi, hi);
            } else if let X64Loc::PairSpill(s0, s1) = dst_loc {
                for (value, slot) in [(lo, s0), (hi, s1)] {
                    x64::mov_imm64(&mut code.0, R10, value);
                    x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, slot));
                }
            }
        }
        Op::Freeze | Op::Bitcast => copy_pair(&mut code.0, at_u32(view.data, inst))?,
        Op::Load => {
            if view.flags(inst).contains(Flags::VOLATILE) {
                let (base, off) = ctx.mem_base_disp(&mut code.0, inst, op)?;
                x64::movdqu_load(&mut (&mut code.0, alloc), XMM14, base, off);
                x64::mov_xmm_to_gpr(&mut code.0, true, R10, XMM14);
                x64::psrldq(&mut code.0, XMM14, 8);
                x64::mov_xmm_to_gpr(&mut code.0, true, R11, XMM14);
            } else {
                let (base_reg, off, off_hi) = mem_disp(&mut code.0)?;
                x64::load_disp(&mut (&mut code.0, alloc), 8, R10, base_reg, off);
                x64::load_disp(&mut (&mut code.0, alloc), 8, R11, base_reg, off_hi);
            }
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Add | Op::Sub => {
            let (lhs, rhs) = ctx.binary_args(inst);
            let is_sub = op == Op::Sub;
            ctx.emit_i128_add_sub(&mut code.0, lhs, rhs, is_sub)?;
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Neg | Op::Not => {
            load_scratch(&mut code.0, at_u32(view.data, inst), 0)?;
            if op == Op::Neg {
                x64::neg_r(&mut code.0, true, R10);
                x64::adc_ri(&mut code.0, R11, 0);
                x64::neg_r(&mut code.0, true, R11);
            } else {
                x64::not_r(&mut code.0, true, R10);
                x64::not_r(&mut code.0, true, R11);
            }
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::And | Op::Or | Op::Xor => {
            let (lhs, rhs) = ctx.binary_args(inst);
            let opc = if op == Op::And { 0x21 } else if op == Op::Or { 0x09 } else { 0x31 };
            // `dst_loc` is guaranteed disjoint from live operands at `inst` (`active.end >= inst`),
            // so we write `lo` first and reuse `R10`/`R11` cleanly for `hi`.
            for hi in [false, true] {
                load_into(&mut code.0, lhs, hi, R10, 0)?;
                let b = ctx.load_pair_half(&mut code.0, rhs, hi, R11, 0)?;
                x64::alu_rr(&mut (&mut code.0, alloc), true, opc, R10, b);
                if let X64Loc::GprPair(lo_reg, hi_reg) = dst_loc {
                    x64::mov_rr(&mut (&mut code.0, alloc), true, if hi { hi_reg } else { lo_reg }, R10);
                } else if let X64Loc::PairSpill(s0, s1) = dst_loc {
                    x64::store_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, if hi { s1 } else { s0 }));
                }
            }
        }
        Op::Mul => {
            let (lhs, rhs) = ctx.binary_args(inst);
            let save_rax = !matches!(dst_loc, X64Loc::GprPair(d0, d1) if d0 == RAX || d1 == RAX);
            let save_rdx = !matches!(dst_loc, X64Loc::GprPair(d0, d1) if d0 == RDX || d1 == RDX);
            if save_rax {
                x64::push_r64(&mut (&mut code.0, alloc), RAX);
            }
            if save_rdx {
                x64::push_r64(&mut (&mut code.0, alloc), RDX);
            }
            let rdx_saved = if save_rdx { Some(0i32) } else { None };
            let rax_saved = if save_rax { Some(if save_rdx { 8i32 } else { 0i32 }) } else { None };
            let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rdx { 8i32 } else { 0i32 });
            let load_saved = |buf: &mut cap::Vec<u8>, v, hi, scratch| {
                load_saved_x64_half(ctx, buf, v, hi, scratch, sp_adj, |reg| {
                    if reg == RAX { rax_saved } else if reg == RDX { rdx_saved } else { None }
                })
            };
            // `(hi_prod:lo_prod) = a_lo * b_lo`, then `hi = hi_prod + a_lo*b_hi + a_hi*b_lo`.
            let r_alo = load_saved(&mut code.0, lhs, false, R10)?;
            x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, r_alo);
            let r_blo = load_saved(&mut code.0, rhs, false, R11)?;
            x64::mul_r64(&mut code.0, r_blo);
            for hi in [false, true] {
                let a = load_saved(&mut code.0, lhs, hi, R10)?;
                copy_gpr(&mut code.0, true, R10, a);
                let b = load_saved(&mut code.0, rhs, !hi, R11)?;
                x64::imul_rr(&mut code.0, true, R10, b);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, RDX, R10);
            }
            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX);
            x64::mov_rr(&mut (&mut code.0, alloc), true, R11, RDX);
            if save_rdx {
                x64::pop_r64(&mut (&mut code.0, alloc), RDX);
            }
            if save_rax {
                x64::pop_r64(&mut (&mut code.0, alloc), RAX);
            }
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Shl | Op::Lshr | Op::Ashr => {
            let (lhs, rhs) = ctx.binary_args(inst);
            // `cross` receives bits from `edge`, which shifts in zeros or the sign.
            let left = op == Op::Shl;
            let (cross, edge, ext) = if left {
                (R11, R10, 4)
            } else if op == Op::Lshr {
                (R10, R11, 5)
            } else {
                (R10, R11, 7)
            };
            if let Some((k_lo, _)) = extract_const_i128(&view, to_idx(rhs)) {
                let sh = u8_of(k_lo & 127);
                if sh == 0 {
                    copy_pair(&mut code.0, lhs)?;
                    return Ok((code, true));
                }
                if sh < 64 {
                    load_scratch(&mut code.0, lhs, 0)?;
                    if left {
                        x64::shld_ri(&mut code.0, cross, edge, sh);
                    } else {
                        x64::shrd_ri(&mut code.0, cross, edge, sh);
                    }
                    x64::shift_ri(&mut code.0, true, ext, edge, sh);
                } else {
                    let rem = sh - 64;
                    load_into(&mut code.0, lhs, !left, cross, 0)?;
                    if op == Op::Ashr {
                        x64::mov_rr(&mut (&mut code.0, alloc), true, edge, cross);
                    }
                    if rem > 0 {
                        x64::shift_ri(&mut code.0, true, ext, cross, rem);
                    }
                    if op == Op::Ashr {
                        x64::shift_ri(&mut code.0, true, 7, edge, 63);
                    } else {
                        x64::mov_imm64(&mut code.0, edge, 0);
                    }
                }
            } else {
                // Dynamic shift by `rhs_lo & 127` in `CL`: `shld`/`shrd` + `test ecx, 64` + `cmovnz`!
                let save_rcx = !matches!(dst_loc, X64Loc::GprPair(d0, d1) if d0 == RCX || d1 == RCX);
                if save_rcx {
                    x64::push_r64(&mut (&mut code.0, alloc), RCX);
                }
                let sp_adj = if save_rcx { 8i32 } else { 0i32 };
                // Load `lhs` BEFORE touching `RCX` in case either half of `lhs` lives in `RCX`!
                load_scratch(&mut code.0, lhs, sp_adj)?;
                let r_sh = ctx.load_pair_half(&mut code.0, rhs, false, RCX, sp_adj)?;
                copy_gpr(&mut code.0, false, RCX, r_sh);
                if left {
                    x64::shld_cl(&mut code.0, cross, edge);
                } else {
                    x64::shrd_cl(&mut code.0, cross, edge);
                }
                x64::shift_cl(&mut code.0, true, ext, edge);
                x64::test_ri(&mut code.0, false, RCX, 64);
                x64::cmovcc(&mut code.0, true, Cc::Ne, cross, edge);
                let skip = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                if op == Op::Ashr {
                    x64::shift_ri(&mut code.0, true, 7, edge, 63);
                } else {
                    x64::mov_imm64(&mut code.0, edge, 0);
                }
                patch_here(code.as_mut_slice(), skip)?;
                if save_rcx {
                    x64::pop_r64(&mut (&mut code.0, alloc), RCX);
                }
            }
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Rotl | Op::Rotr => {
            let (lhs, rhs) = ctx.binary_args(inst);
            x64::push_r64(&mut (&mut code.0, alloc), RCX);
            x64::push_r64(&mut (&mut code.0, alloc), RAX);
            let lo = ctx.load_pair_half(&mut code.0, lhs, false, R10, 16)?;
            let hi = ctx.load_pair_half(&mut code.0, lhs, true, R11, 16)?;
            copy_gpr(&mut code.0, true, R10, lo);
            copy_gpr(&mut code.0, true, R11, hi);
            let count = ctx.load_pair_half(&mut code.0, rhs, false, RCX, 16)?;
            copy_gpr(&mut code.0, false, RCX, count);
            // SHLD/SHRD mask CL to six bits. Bit six swaps the two halves.
            x64::test_ri(&mut code.0, false, RCX, 64);
            let skip_swap = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
            x64::xchg_rr(&mut (&mut code.0, alloc), true, R10, R11);
            patch_here(code.as_mut_slice(), skip_swap)?;
            x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, R10);
            if op == Op::Rotl {
                x64::shld_cl(&mut code.0, R10, R11);
                x64::shld_cl(&mut code.0, R11, RAX);
            } else {
                x64::shrd_cl(&mut code.0, R10, R11);
                x64::shrd_cl(&mut code.0, R11, RAX);
            }
            x64::pop_r64(&mut (&mut code.0, alloc), RAX);
            x64::pop_r64(&mut (&mut code.0, alloc), RCX);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Zext => {
            let src_v = at_u32(view.data, inst);
            let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
            let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
            copy_gpr(&mut code.0, true, R10, rs);
            if src_bits < 64 {
                X64EmitCtx::narrow_x64(&mut code.0, R10, src_bits);
            }
            x64::mov_imm64(&mut code.0, R11, 0);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Sext => {
            let src_v = at_u32(view.data, inst);
            let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
            let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
            match src_bits {
                1 => {
                    copy_gpr(&mut code.0, false, R10, rs);
                    x64::alu_ri(&mut (&mut code.0, alloc), false, 4, R10, 1);
                    x64::neg_r(&mut code.0, true, R10);
                }
                8 => x64::movsx_b(&mut code.0, R10, rs),
                16 => x64::movsx_w(&mut code.0, R10, rs),
                32 => x64::movsxd(&mut code.0, R10, rs),
                _ => {
                    copy_gpr(&mut code.0, true, R10, rs);
                }
            }
            x64::mov_rr(&mut (&mut code.0, alloc), true, R11, R10);
            x64::shift_ri(&mut code.0, true, 7, R11, 63);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
            let (lhs, rhs) = ctx.binary_args(inst);
            ctx.emit_i128_args(&mut code.0, gpr_moves, &[(lhs, RDI, RSI), (rhs, RDX, RCX)])?;
            // 1. Divisor-is-zero trap (`(RDX | RCX) == 0 -> ud2`).
            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R10, RCX);
            x64::jcc_rel8(&mut code.0, Cc::Ne, 2);
            emit_x64_intrinsic_trap(&mut code.0, out, None)?;
            // 2. Signed `i128::MIN / -1` overflow trap (`Sdiv` only; `Srem` of `MIN % -1` is 0).
            if op == Op::Sdiv {
                x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, R10, RCX);
                x64::alu_ri(&mut (&mut code.0, alloc), true, 7, R10, -1);
                let skip_ovf = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                x64::mov_imm64(&mut code.0, R10, 1u64 << 63);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x31, R10, RSI);
                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R10, RDI);
                x64::jcc_rel8(&mut code.0, Cc::Ne, 2);
                emit_x64_intrinsic_trap(&mut code.0, out, None)?;
                patch_here(code.as_mut_slice(), skip_ovf)?;
            }
            let rname = match (matches!(op, Op::Sdiv | Op::Srem), matches!(op, Op::Urem | Op::Srem)) {
                (false, false) => "__udivti3",
                (false, true) => "__umodti3",
                (true, false) => "__divti3",
                (true, true) => "__modti3",
            };
            ctx.emit_runtime_call(&mut code.0, out, rname, ctx.record_continue);
            ctx.store_i128_result(&mut code.0, gpr_moves, dst_loc)?;
        }
        Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat => {
            let (lhs, rhs) = ctx.binary_args(inst);
            let is_sub = matches!(op, Op::UsubSat | Op::SsubSat);
            ctx.emit_i128_add_sub(&mut code.0, lhs, rhs, is_sub)?;
            if matches!(op, Op::UaddSat | Op::UsubSat) {
                let done = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ae);
                let limit = if is_sub { 0 } else { u64::MAX };
                x64::mov_imm64(&mut code.0, R10, limit);
                x64::mov_imm64(&mut code.0, R11, limit);
                patch_here(code.as_mut_slice(), done)?;
            } else {
                let no_ovf = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::No);
                // Signed overflow: SF==1 means wrapped negative => positive overflow => i128::MAX.
                let to_pos = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::S);
                x64::mov_imm64(&mut code.0, R10, 0);
                x64::mov_imm64(&mut code.0, R11, 1u64 << 63);
                let to_done = x64::jmp_rel32(&mut (&mut code.0, alloc));
                patch_here(code.as_mut_slice(), to_pos)?;
                x64::mov_imm64(&mut code.0, R10, u64::MAX);
                x64::mov_imm64(&mut code.0, R11, i64::MAX.cast_unsigned());
                patch_here(code.as_mut_slice(), no_ovf)?;
                patch_here(code.as_mut_slice(), to_done)?;
            }
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Bswap => {
            let src_v = at_u32(view.data, inst);
            load_into(&mut code.0, src_v, true, R10, 0)?;
            load_into(&mut code.0, src_v, false, R11, 0)?;
            x64::bswap(&mut code.0, true, R10);
            x64::bswap(&mut code.0, true, R11);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Bitrev => {
            let src_v = at_u32(view.data, inst);
            x64::push_r64(&mut (&mut code.0, alloc), RAX);
            x64::push_r64(&mut (&mut code.0, alloc), RCX);
            for (hi, dst) in [(true, RCX), (false, RAX)] {
                let src = load_saved_x64_half(ctx, &mut code.0, src_v, hi, dst, 16, |reg| {
                    if reg == RCX { Some(0) } else if reg == RAX { Some(8) } else { None }
                })?;
                copy_gpr(&mut code.0, true, dst, src);
            }
            for reg in [RCX, RAX] {
                for (mask, sh) in [
                    (0x5555_5555_5555_5555u64, 1u8),
                    (0x3333_3333_3333_3333u64, 2u8),
                    (0x0f0f_0f0f_0f0f_0f0fu64, 4u8),
                ] {
                    x64::mov_imm64(&mut code.0, R10, mask);
                    x64::mov_rr(&mut (&mut code.0, alloc), true, R11, reg);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, reg, R10);
                    x64::shift_ri(&mut code.0, true, 4, reg, sh);
                    x64::shift_ri(&mut code.0, true, 5, R11, sh);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, R11, R10);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, reg, R11);
                }
                x64::bswap(&mut code.0, true, reg);
            }
            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RCX);
            x64::mov_rr(&mut (&mut code.0, alloc), true, R11, RAX);
            x64::pop_r64(&mut (&mut code.0, alloc), RCX);
            x64::pop_r64(&mut (&mut code.0, alloc), RAX);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Project => {
            let at = to_idx(at_u32(view.data, inst));
            let src_v = to_idx(at_u32(view.extra, at));
            let X64Loc::WideOvfSpill(base_slot) = at_loc(loc_of, src_v) else {
                return Err(TierError::Refused {
                    tier: TIER,
                    inst: Some(u32_of(inst)),
                    what: "unexpected x64 i128 project source",
                });
            };
            x64::load_disp(&mut (&mut code.0, alloc), 8, R10, frame_reg, spill_off(spill_base, base_slot));
            x64::load_disp(&mut (&mut code.0, alloc), 8, R11, frame_reg, spill_off(spill_base, base_slot + 1));
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::FptoSi | Op::FptoUi => {
            let src_v = at_u32(view.data, inst);
            let double = is_fp_ty(ty_at(view.tys, to_idx(src_v))).ok_or(TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "non-fp x64 i128 fp-to-int",
            })?;
            let vs = ctx.load_xmm(&mut code.0, src_v, double, 0)?;
            copy_fp(&mut code.0, double, 0, vs);
            crate::lower_shared::emit_x64_fp_to_i128(
                &mut code.0, op == Op::FptoSi, double,
                |buf, name| ctx.emit_runtime_call(buf, out, name, ctx.record_continue),
            )?;
            ctx.store_i128_result(&mut code.0, gpr_moves, dst_loc)?;
        }
        Op::Clz | Op::Ctz => {
            let src_v = at_u32(view.data, inst);
            let leading = op == Op::Clz;
            let count_half = |buf: &mut cap::Vec<u8>, second: bool| -> Result<usize, TierError> {
                let reg = ctx.load_pair_half(buf, src_v, leading != second, R10, 0)?;
                x64::test_rr(&mut (&mut *buf, alloc), true, reg, reg);
                let zero = x64::jcc_rel32(&mut (&mut *buf, alloc), Cc::E);
                if leading {
                    x64::bsr(buf, true, R10, reg);
                    x64::alu_ri(&mut (&mut *buf, alloc), true, 6, R10, 63);
                } else {
                    x64::bsf(buf, true, R10, reg);
                }
                if second {
                    x64::alu_ri(&mut (&mut *buf, alloc), true, 0, R10, 64);
                }
                let done = x64::jmp_rel32(&mut (&mut *buf, alloc));
                patch_here(buf, zero)?;
                Ok(done)
            };
            let first_done = count_half(&mut code.0, false)?;
            let second_done = count_half(&mut code.0, true)?;
            x64::mov_imm64(&mut code.0, R10, 128);
            patch_here(code.as_mut_slice(), first_done)?;
            patch_here(code.as_mut_slice(), second_done)?;
            x64::mov_imm64(&mut code.0, R11, 0);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Popcnt => {
            let src_v = at_u32(view.data, inst);
            let r_lo = ctx.load_pair_half(&mut code.0, src_v, false, R10, 0)?;
            if ctx.has_avx2 && ctx.has_fma {
                x64::popcnt(&mut code.0, true, R10, r_lo);
                let r_hi = ctx.load_pair_half(&mut code.0, src_v, true, R11, 0)?;
                x64::popcnt(&mut code.0, true, R11, r_hi);
            } else {
                emit_scalar_count(&mut code.0, op, 64, R10, r_lo, false);
                x64::push_r64(&mut (&mut code.0, alloc), R10);
                let r_hi = ctx.load_pair_half(&mut code.0, src_v, true, R10, 8)?;
                emit_scalar_count(&mut code.0, op, 64, R10, r_hi, false);
                x64::pop_r64(&mut (&mut code.0, alloc), R11);
            }
            x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, R10, R11);
            x64::mov_imm64(&mut code.0, R11, 0);
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
            let (a_v, b_v) = ctx.binary_args(inst);
            let min = matches!(op, Op::Smin | Op::Umin);
            let lo_cc = if min { Cc::B } else { Cc::A };
            let hi_cc = if op == Op::Smin { Cc::L } else if op == Op::Smax { Cc::G } else { lo_cc };
            cmp_half(&mut code.0, a_v, b_v, true)?;
            let pick_a_hi = x64::jcc_rel32(&mut (&mut code.0, alloc), hi_cc);
            let pick_b_hi = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
            cmp_half(&mut code.0, a_v, b_v, false)?;
            let pick_a_lo = x64::jcc_rel32(&mut (&mut code.0, alloc), lo_cc);
            patch_here(code.as_mut_slice(), pick_b_hi)?;
            load_scratch(&mut code.0, b_v, 0)?;
            let to_done = x64::jmp_rel32(&mut (&mut code.0, alloc));
            patch_here(code.as_mut_slice(), pick_a_hi)?;
            patch_here(code.as_mut_slice(), pick_a_lo)?;
            load_scratch(&mut code.0, a_v, 0)?;
            patch_here(code.as_mut_slice(), to_done)?;
            ctx.store_pair_from_scratch(&mut code.0, dst_loc, R10, R11);
        }
        Op::Select => {
            let at = to_idx(at_u32(view.data, inst));
            let (cv, tv, fv) = (at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
            let rc = ctx.load_gpr(&mut code.0, cv, R10)?;
            x64::test_rr(&mut (&mut code.0, alloc), false, rc, rc);
            let to_false = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
            copy_pair(&mut code.0, tv)?;
            let to_done = x64::jmp_rel32(&mut (&mut code.0, alloc));
            patch_here(code.as_mut_slice(), to_false)?;
            copy_pair(&mut code.0, fv)?;
            patch_here(code.as_mut_slice(), to_done)?;
        }
        Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::GpuDiscard | Op::TargetIntrinsic | Op::Asm | Op::TlsAddr
        | Op::Frem | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad
        | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::MaskedLoad | Op::MaskedStore
        | Op::Gather | Op::Scatter | Op::GpuBarrier | Op::DynAlloca | Op::StackRestore | Op::Fconst
        | Op::FconstWide | Op::Vconst | Op::Null | Op::Umulhi | Op::Smulhi | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
        | Op::Icmp | Op::Fcmp | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::UitoFp | Op::SitoFp
        | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
        | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::PtrAdd | Op::PtrAddr
        | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
        | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::FrameAddress | Op::ReturnAddress
        | Op::StackPointer | Op::AddrSpaceCast | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv
        | Op::TexSample | Op::RayQuery | Op::StackSave => {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 i128 op" });
        }
    }
    Ok((code, true))
}

#[derive(Clone, Copy)]
enum X64ScalarAddr {
    Disp(XReg, i32),
    Sib(XReg, XReg, u8),
}

impl X64ScalarAddr {
    fn resolve<'a>(
        ctx: &X64EmitCtx<'_, 'a>,
        buf: &mut cap::Vec<u8>,
        inst: usize,
        op: Op,
    ) -> Result<Self, TierError> using alloc: Alloc<'_> {
        if let X64Fusion::MemSib { base, idx, scale_log2, .. } = at_fusion(ctx.fusion, inst) {
            let rb = ctx.load_gpr(buf, base, R10)?;
            let ri = ctx.load_gpr(buf, idx, R11)?;
            return Ok(Self::Sib(rb, ri, scale_log2));
        }
        let (base, off) = ctx.mem_base_disp(buf, inst, op)?;
        Ok(Self::Disp(base, off))
    }

    // Scalar FP and spilled stores need a free scratch register or a base+disp operand.
    fn base_disp(self, buf: &mut cap::Vec<u8>) -> (XReg, i32) using alloc: Alloc<'_> {
        match self {
            Self::Disp(base, off) => (base, off),
            Self::Sib(base, idx, scale) => {
                x64::lea_sib(buf, true, R11, base, idx, scale, 0);
                (R11, 0)
            }
        }
    }
}

// For len >= 16, overlap the last chunk with its predecessor when necessary.
// A fill arrives with XMM14 already set, a copy reloads it for each chunk.
fn emit_x64_bulk_chunks(buf: &mut cap::Vec<u8>, len: usize, dst: XReg, src: Option<XReg>) using alloc: Alloc<'_> {
    let last = len - 16;
    let mut off = 0usize;
    loop {
        if let Some(base) = src {
            x64::movdqu_load(&mut (&mut *buf, alloc), XMM14, base, i32_of(off));
        }
        x64::movdqu_store(&mut (&mut *buf, alloc), XMM14, dst, i32_of(off));
        if off == last {
            break;
        }
        off = (off + 16).min(last);
    }
}

// A flag result always uses a 32-bit move, even when the register already matches.
fn store_x64_flag_pair<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    buf: &mut cap::Vec<u8>,
    inst: usize,
    what: &'static str,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    match at_loc(ctx.loc_of, inst) {
        X64Loc::GprPair(value, flag) => {
            x64::mov_rr(&mut (&mut *buf, alloc), true, value, R10);
            x64::mov_rr(&mut (&mut *buf, alloc), false, flag, R11);
        }
        X64Loc::PairSpill(s0, s1) => {
            x64::store_disp(&mut (&mut *buf, alloc), 8, R10, ctx.frame_reg, spill_off(ctx.spill_base, s0));
            x64::store_disp(&mut (&mut *buf, alloc), 8, R11, ctx.frame_reg, spill_off(ctx.spill_base, s1));
        }
        X64Loc::None => {}
        X64Loc::Gpr(_) | X64Loc::Xmm(_) | X64Loc::GprSpill(_) | X64Loc::XmmSpill(_)
        | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_)
        | X64Loc::XmmPair(..) | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) => {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what });
        }
    }
    Ok(())
}

fn broadcast_width(vsize: u32, inst: usize) -> Result<x64::OperandWidth, TierError> {
    match vsize {
        0 => Ok(x64::OperandWidth::B8),
        1 => Ok(x64::OperandWidth::B16),
        2 => Ok(x64::OperandWidth::B32),
        3 => Ok(x64::OperandWidth::B64),
        _ => Err(TierError::Refused {
            tier: TIER,
            inst: Some(u32_of(inst)),
            what: "unsupported x86-64 broadcast lane size",
        }),
    }
}

fn x64_alu_width(bits: u32, inst: usize) -> Result<x64::OperandWidth, TierError> {
    match bits {
        8 => Ok(x64::OperandWidth::B8),
        16 => Ok(x64::OperandWidth::B16),
        32 => Ok(x64::OperandWidth::B32),
        // The i1 min/max path compares zero-extended registers.
        1 | 64 => Ok(x64::OperandWidth::B64),
        _ => Err(TierError::Refused {
            tier: TIER,
            inst: Some(u32_of(inst)),
            what: "unsupported x86-64 ALU operand width",
        }),
    }
}

// Group 1 integer encodings use the same operation number in the immediate
// ModRM extension and bits 5:3 of the register opcode. IMUL has its own map.
#[derive(Clone, Copy)]
enum X64IntBin {
    Group1(u8),
    Mul,
}

impl X64IntBin {
    fn emit_imm(self, buf: &mut cap::Vec<u8>, w64: bool, rd: XReg, src: XReg, imm: i32) using alloc: Alloc<'_> {
        match self {
            Self::Mul => match imm {
                3 => x64::lea_sib(buf, w64, rd, src, src, 1, 0),
                5 => x64::lea_sib(buf, w64, rd, src, src, 2, 0),
                9 => x64::lea_sib(buf, w64, rd, src, src, 3, 0),
                _ => x64::imul_rri(buf, w64, rd, src, imm),
            },
            Self::Group1(ext) => {
                if rd != src {
                    let disp = match ext {
                        0 => Some(imm),
                        5 => imm.checked_neg(),
                        _ => None,
                    };
                    if let Some(off) = disp {
                        x64::lea_base_disp(&mut (&mut *buf, alloc), w64, rd, src, off);
                        return;
                    }
                    x64::mov_rr(&mut (&mut *buf, alloc), w64, rd, src);
                }
                x64::alu_ri(&mut (&mut *buf, alloc), w64, ext, rd, imm);
            }
        }
    }

    fn emit_regs(self, buf: &mut cap::Vec<u8>, w64: bool, rd: XReg, lhs: XReg, rhs: XReg) using alloc: Alloc<'_> {
        if matches!(self, Self::Group1(0)) && rd != lhs && rd != rhs {
            x64::lea_sib(buf, w64, rd, lhs, rhs, 0, 0);
            return;
        }
        let src = if rd == lhs {
            rhs
        } else if rd != rhs {
            x64::mov_rr(&mut (&mut *buf, alloc), w64, rd, lhs);
            rhs
        } else if matches!(self, Self::Group1(5)) {
            // SUB cannot commute when its destination aliases the right operand.
            x64::mov_rr(&mut (&mut *buf, alloc), w64, R11, rhs);
            x64::mov_rr(&mut (&mut *buf, alloc), w64, rd, lhs);
            R11
        } else {
            lhs
        };
        match self {
            Self::Group1(ext) => x64::alu_rr(&mut (&mut *buf, alloc), w64, 0x01 | (ext << 3), rd, src),
            Self::Mul => x64::imul_rr(buf, w64, rd, src),
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "ALU/memory opcode emission in Phase 4")]
fn emit_x64_alu_mem_inst<'a>(
    ctx: &mut X64EmitCtx<'_, 'a>,
    mut code: ScratchVecGuard<'a, u8>,
    out: &mut Emitted<'a>,
    gpr_moves: &mut cap::Vec<(X64Loc, X64Loc)>,
    inst: usize,
    op: Op,
    fp_ty: Option<bool>,
    bits: u32,
) -> Result<(ScratchVecGuard<'a, u8>, bool), TierError> using alloc: Alloc<'a> {
    let view = ctx.view;
    let ty = ty_at(view.tys, inst);
    let names = ctx.names;
    let has_bmi2 = ctx.has_bmi2;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let slot_at = ctx.slot_at;
    let const_u64 = ctx.const_u64;
    let fusion = ctx.fusion;
    let loc_of = ctx.loc_of;
    {
        {
            match op {
                Op::Param | Op::SlotLive | Op::SlotDead | Op::Assume => {}
                Op::Null | Op::Uninit => {
                    if fp_ty.is_some() {
                        let (vd, sp) = ctx.dst_xmm(inst)?;
                        x64::mov_imm64(&mut code.0, R10, 0);
                        x64::mov_gpr_to_xmm(&mut code.0, true, vd, R10);
                        ctx.store_fp_spill(&mut code.0, true, vd, sp);
                    } else {
                        let (rd, sp) = ctx.dst_gpr(inst)?;
                        x64::mov_imm64(&mut code.0, rd, 0);
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                    }
                }
                Op::Iconst | Op::IconstWide => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    x64::mov_imm64(&mut code.0, rd, at_opt(const_u64, inst).unwrap_or(0));
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Fconst => {
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    x64::mov_imm64(&mut code.0, R10, u64::from(at_u32(view.data, inst)));
                    x64::mov_gpr_to_xmm(&mut code.0, false, vd, R10);
                    ctx.store_fp_spill(&mut code.0, false, vd, sp);
                }
                Op::FconstWide if ty == Ty::F128 => {
                    let (vd, sp) = ctx.dst_vec(inst)?;
                    let at = to_idx(at_u32(view.data, inst));
                    for (offset, reg) in [(at, vd), (at + 2, XMM15)] {
                        let bits = u64::from(at_u32(view.extra, offset)) | (u64::from(at_u32(view.extra, offset + 1)) << 32);
                        x64::mov_imm64(&mut code.0, R10, bits);
                        x64::mov_gpr_to_xmm(&mut code.0, true, reg, R10);
                    }
                    x64::punpcklqdq(&mut code.0, vd, XMM15);
                    ctx.store_vec_spill(&mut code.0, vd, sp);
                }
                Op::FconstWide => {
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let at = to_idx(at_u32(view.data, inst));
                    let fb = u64::from(at_u32(view.extra, at)) | (u64::from(at_u32(view.extra, at + 1)) << 32);
                    x64::mov_imm64(&mut code.0, R10, fb);
                    x64::mov_gpr_to_xmm(&mut code.0, true, vd, R10);
                    ctx.store_fp_spill(&mut code.0, true, vd, sp);
                }
                Op::Freeze | Op::PtrAddr | Op::Expose | Op::FromExposed => {
                    if let Some(double) = fp_ty {
                        let (vd, sp) = ctx.dst_xmm(inst)?;
                        let vs = ctx.load_xmm(&mut code.0, at_u32(view.data, inst), double, XMM14)?;
                        copy_fp(&mut code.0, double, vd, vs);
                        ctx.store_fp_spill(&mut code.0, double, vd, sp);
                    } else {
                        let (rd, sp) = ctx.dst_gpr(inst)?;
                        let rs = ctx.load_gpr(&mut code.0, at_u32(view.data, inst), R10)?;
                        copy_gpr(&mut code.0, true, rd, rs);
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                    }
                }
                Op::PtrWithAddr => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rs = ctx.load_gpr(&mut code.0, at_u32(view.extra, at + 1), R10)?;
                    copy_gpr(&mut code.0, true, rd, rs);
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::SlotAddr => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    x64::lea_base_disp(
                        &mut (&mut code.0, alloc),
                        true,
                        rd,
                        frame_reg,
                        at_i32(&slot_at, to_idx(at_u32(view.data, inst))).wrapping_add(ctx.frame_delta),
                    );
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::StackSave => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    x64::mov_rr(&mut (&mut code.0, alloc), true, rd, RSP);
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::StackRestore => {
                    let rs = ctx.load_gpr(&mut code.0, at_u32(view.data, inst), R10)?;
                    x64::mov_rr(&mut (&mut code.0, alloc), true, RSP, rs);
                }
                Op::DynAlloca => {
                    let (size_v, align_v) = ctx.binary_args(inst);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rs = ctx.load_gpr(&mut code.0, size_v, R10)?;
                    copy_gpr(&mut code.0, true, R10, rs);
                    let ra = ctx.load_gpr(&mut code.0, align_v, R11)?;
                    copy_gpr(&mut code.0, true, R11, ra);
                    // ZST fast path: if size == 0, return max(align, 1) without moving RSP.
                    x64::test_rr(&mut (&mut code.0, alloc), true, R10, R10);
                    let jnz_alloc = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                    x64::alu_ri(&mut (&mut code.0, alloc), true, 7, R11, 1); // cmp r11, 1
                    x64::mov_imm64(&mut code.0, R10, 1);
                    x64::cmovcc(&mut code.0, true, Cc::B, R11, R10);
                    copy_gpr(&mut code.0, true, rd, R11);
                    let jmp_done = x64::jmp_rel32(&mut (&mut code.0, alloc));

                    // Non-zero path: eff_align = max(align, 16); target = (rsp - size) & -eff_align.
                    patch_here(code.as_mut_slice(), jnz_alloc)?;
                    x64::alu_ri(&mut (&mut code.0, alloc), true, 7, R11, 16); // cmp r11, 16
                    let jae_al = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ae);
                    x64::mov_imm64(&mut code.0, R11, 16);
                    patch_here(code.as_mut_slice(), jae_al)?;
                    x64::neg_r(&mut code.0, true, R11); // r11 = -eff_align = !(eff_align - 1)
                    x64::neg_r(&mut code.0, true, R10); // r10 = -size
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, R10, RSP); // r10 = rsp - size
                    // For nonzero size, ADD carries exactly when RSP >= size.
                    x64::jcc_rel8(&mut code.0, Cc::B, 2);
                    emit_x64_intrinsic_trap(&mut code.0, out, None)?;
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, R10, R11); // r10 = aligned_ptr
                    // Reserve outgoing call-arg space below aligned_ptr so future calls never clobber it.
                    let out_bytes = ctx.outgoing_bytes;
                    if out_bytes > 0 {
                        x64::alu_ri(&mut (&mut code.0, alloc), true, 5, R10, out_bytes); // r10 = final_sp = aligned_ptr - out
                    }
                    // SUB reports borrow and zero. Without SUB, AND cleared CF
                    // and set ZF from the aligned pointer.
                    x64::jcc_rel8(&mut code.0, Cc::A, 2);
                    emit_x64_intrinsic_trap(&mut code.0, out, None)?;
                    // Compare the remaining distance before subtracting a page
                    // so the final step cannot wrap below address zero.
                    let probe_loop = code.len();
                    x64::mov_rr(&mut (&mut code.0, alloc), true, R11, RSP);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x29, R11, R10);
                    x64::alu_ri(&mut (&mut code.0, alloc), true, 7, R11, 4096);
                    let jbe_done = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Be);
                    x64::alu_ri(&mut (&mut code.0, alloc), true, 5, RSP, 4096);
                    x64::alu_rr(&mut (&mut code.0, alloc), false, 0x31, R11, R11); // xor r11d, r11d
                    x64::store_disp(&mut (&mut code.0, alloc), 8, R11, RSP, 0);
                    let jmp_loop = x64::jmp_rel32(&mut (&mut code.0, alloc));
                    patch_rel32(code.as_mut_slice(), jmp_loop, probe_loop)?;

                    patch_here(code.as_mut_slice(), jbe_done)?;
                    x64::mov_rr(&mut (&mut code.0, alloc), true, RSP, R10);
                    x64::alu_rr(&mut (&mut code.0, alloc), false, 0x31, R11, R11);
                    x64::store_disp(&mut (&mut code.0, alloc), 8, R11, RSP, 0);
                    if out_bytes > 0 {
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, rd, R10, out_bytes);
                    } else if rd != R10 {
                        x64::mov_rr(&mut (&mut code.0, alloc), true, rd, R10);
                    }

                    patch_here(code.as_mut_slice(), jmp_done)?;
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::PtrAdd => {
                    let (ptr, by) = ctx.binary_args(inst);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rp = ctx.load_gpr(&mut code.0, ptr, R10)?;
                    if let Some(imm) = x64_displacement(&view, const_u64, to_idx(by)) {
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, rd, rp, imm);
                    } else {
                        let width = ty_at(view.tys, to_idx(by)).bits(64);
                        let rb = if width == 128 {
                            ctx.load_pair_half(&mut code.0, by, false, R11, 0)?
                        } else {
                            let reg = ctx.load_gpr(&mut code.0, by, R11)?;
                            if width < 64 {
                                X64EmitCtx::extend_x64(&mut code.0, R11, reg, width, true);
                                R11
                            } else {
                                reg
                            }
                        };
                        x64::lea_sib(&mut code.0, true, rd, rp, rb, 0, 0);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Load => {
                    let (bytes, is_fp) = mem_bytes_of(ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 load type",
                    })?;
                    let double = bytes == 8;
                    let (dst, sp) = if is_fp { ctx.dst_xmm(inst)? } else { ctx.dst_gpr(inst)? };
                    let addr = X64ScalarAddr::resolve(ctx, &mut code.0, inst, op)?;
                    if is_fp {
                        let (base, off) = addr.base_disp(&mut code.0);
                        x64::load_fp_disp(&mut code.0, double, dst, base, off);
                    } else {
                        match addr {
                            X64ScalarAddr::Disp(base, off) => x64::load_disp(&mut (&mut code.0, alloc), bytes, dst, base, off),
                            X64ScalarAddr::Sib(base, idx, scale) => x64::load_sib(&mut code.0, bytes, dst, base, idx, scale),
                        }
                        if ty == Ty::I1 {
                            X64EmitCtx::narrow_x64(&mut code.0, dst, 1);
                        }
                    }
                    if let Some(s) = sp {
                        if is_fp {
                            x64::store_fp_disp(&mut code.0, double, dst, frame_reg, spill_off(spill_base, s));
                        } else {
                            x64::store_disp(&mut (&mut code.0, alloc), 8, dst, frame_reg, spill_off(spill_base, s));
                        }
                    }
                }
                Op::Store => {
                    let at = to_idx(at_u32(view.data, inst));
                    let val = at_u32(view.extra, at);
                    let (bytes, is_fp) = mem_bytes_of(ty_at(view.tys, to_idx(val))).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 store type",
                    })?;
                    let double = bytes == 8;
                    let addr = X64ScalarAddr::resolve(ctx, &mut code.0, inst, op)?;
                    if is_fp {
                        let rv = ctx.load_xmm(&mut code.0, val, double, XMM14)?;
                        let (base, off) = addr.base_disp(&mut code.0);
                        x64::store_fp_disp(&mut code.0, double, rv, base, off);
                    } else if let (X64ScalarAddr::Sib(base, idx, scale), X64Loc::Gpr(rv)) =
                        (addr, at_loc(loc_of, to_idx(val)))
                    {
                        x64::store_sib(&mut code.0, bytes, rv, base, idx, scale);
                    } else {
                        // Materialize a SIB address before reusing R10 for the value.
                        let (base, off) = addr.base_disp(&mut code.0);
                        let rv = ctx.load_gpr(&mut code.0, val, R10)?;
                        x64::store_disp(&mut (&mut code.0, alloc), bytes, rv, base, off);
                    }
                }
                Op::Memset => {
                    let at = to_idx(at_u32(view.data, inst));
                    let dst_v = at_u32(view.extra, at);
                    let val_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    if let Some(n) = at_opt(const_u64, to_idx(len_v)).filter(|&n| n <= OPT_X64_BULK_INLINE_MOST) {
                        let orig_len = to_idx(n);
                        if orig_len > 0 {
                            let is_zero = at_opt(const_u64, to_idx(val_v)) == Some(0);
                            if orig_len >= 16 && is_zero {
                                x64::vec_int_bin(&mut code.0, 0xef, XMM14, XMM14); // pxor xmm14, xmm14
                            } else {
                                let rv = ctx.load_gpr(&mut code.0, val_v, R11)?;
                                if orig_len == 1 {
                                    copy_gpr(&mut code.0, false, R11, rv);
                                } else {
                                    x64::movzx_b(&mut code.0, R11, rv);
                                    x64::mov_imm64(&mut code.0, R10, 0x0101_0101_0101_0101);
                                    x64::imul_rr(&mut code.0, true, R11, R10);
                                    if orig_len >= 16 {
                                        x64::mov_gpr_to_xmm(&mut code.0, true, XMM14, R11);
                                        x64::punpcklqdq(&mut code.0, XMM14, XMM14);
                                    }
                                }
                            }
                            let rdst = ctx.load_gpr(&mut code.0, dst_v, R10)?;
                            if orig_len == 3 {
                                x64::store_disp(&mut (&mut code.0, alloc), 2, R11, rdst, 0);
                                x64::store_disp(&mut (&mut code.0, alloc), 1, R11, rdst, 2);
                            } else if orig_len < 16 {
                                let width = if orig_len >= 8 { 8 } else if orig_len >= 4 { 4 } else { orig_len };
                                x64::store_disp(&mut (&mut code.0, alloc), u8_of(width), R11, rdst, 0);
                                if width < orig_len {
                                    x64::store_disp(&mut (&mut code.0, alloc), u8_of(width), R11, rdst, i32_of(orig_len - width));
                                }
                            } else {
                                emit_x64_bulk_chunks(&mut code.0, orig_len, rdst, None);
                            }
                        }
                    } else {
                        ctx.emit_c_routine_call(&mut code.0, out, gpr_moves, "memset", [dst_v, val_v, len_v])?;
                    }
                }
                Op::Memcmp => {
                    let at = to_idx(at_u32(view.data, inst));
                    let a_v = at_u32(view.extra, at);
                    let b_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    match at_opt(const_u64, to_idx(len_v)) {
                        Some(0) => {
                            x64::mov_imm64(&mut code.0, rd, 0);
                        }
                        Some(n) if matches!(n, 1 | 2 | 4 | 8) => {
                            // Compare in big-endian order. A 16-bit input needs a shift before BSWAP.
                            for (ptr, reg) in [(a_v, R10), (b_v, R11)] {
                                let base = ctx.load_gpr(&mut code.0, ptr, reg)?;
                                x64::load_disp(&mut (&mut code.0, alloc), u8_of(n), reg, base, 0);
                                if n == 2 {
                                    x64::shift_ri(&mut code.0, false, 4, reg, 16);
                                }
                                if n > 1 {
                                    x64::bswap(&mut code.0, n == 8, reg);
                                }
                            }
                            if n >= 4 {
                                x64::alu_rr(&mut (&mut code.0, alloc), n == 8, 0x39, R10, R11);
                                x64::setcc_zext(&mut code.0, Cc::A, R10);
                                x64::setcc_zext(&mut code.0, Cc::B, R11);
                            }
                            x64::alu_rr(&mut (&mut code.0, alloc), false, 0x29, R10, R11);
                            copy_gpr(&mut code.0, false, rd, R10);
                        }
                        Some(_) | None => {
                            ctx.emit_c_routine_call(&mut code.0, out, gpr_moves, "memcmp", [a_v, b_v, len_v])?;
                            // Even a self-move clears the high half of RAX.
                            x64::mov_rr(&mut (&mut code.0, alloc), false, rd, RAX);
                        }
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Memcpy | Op::Memmove => {
                    let at = to_idx(at_u32(view.data, inst));
                    let dst_v = at_u32(view.extra, at);
                    let src_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    let is_move = op == Op::Memmove;
                    let (limit, routine) = if is_move {
                        (OPT_X64_MEMMOVE_INLINE_MOST, "memmove")
                    } else {
                        (OPT_X64_BULK_INLINE_MOST, "memcpy")
                    };
                    let Some(orig_len) = at_opt(const_u64, to_idx(len_v))
                        .filter(|&n| n <= limit)
                        .map(to_idx)
                    else {
                        ctx.emit_c_routine_call(&mut code.0, out, gpr_moves, routine, [dst_v, src_v, len_v])?;
                        return Ok((code, true));
                    };
                    match orig_len {
                        0 => {}
                        1 | 2 => {
                            let bytes = u8_of(orig_len);
                            let rsrc = ctx.load_gpr(&mut code.0, src_v, R11)?;
                            x64::load_disp(&mut (&mut code.0, alloc), bytes, R11, rsrc, 0);
                            let rdst = ctx.load_gpr(&mut code.0, dst_v, R10)?;
                            x64::store_disp(&mut (&mut code.0, alloc), bytes, R11, rdst, 0);
                        }
                        3 => {
                            let rsrc = ctx.load_gpr(&mut code.0, src_v, R11)?;
                            x64::load_disp(&mut (&mut code.0, alloc), 2, R10, rsrc, 0);
                            x64::load_disp(&mut (&mut code.0, alloc), 1, R11, rsrc, 2);
                            x64::mov_gpr_to_xmm(&mut code.0, false, XMM14, R10);
                            x64::mov_gpr_to_xmm(&mut code.0, false, XMM15, R11);
                            let rdst = ctx.load_gpr(&mut code.0, dst_v, R10)?;
                            x64::mov_xmm_to_gpr(&mut code.0, false, R11, XMM14);
                            x64::store_disp(&mut (&mut code.0, alloc), 2, R11, rdst, 0);
                            x64::mov_xmm_to_gpr(&mut code.0, false, R11, XMM15);
                            x64::store_disp(&mut (&mut code.0, alloc), 1, R11, rdst, 2);
                        }
                        4.. => {
                            let rdst = ctx.load_gpr(&mut code.0, dst_v, R10)?;
                            let rsrc = ctx.load_gpr(&mut code.0, src_v, R11)?;
                            if orig_len < 16 {
                                let double = orig_len >= 8;
                                let tail = i32_of(orig_len - if double { 8 } else { 4 });
                                x64::load_fp_disp(&mut code.0, double, XMM14, rsrc, 0);
                                if is_move && tail != 0 {
                                    x64::load_fp_disp(&mut code.0, double, XMM15, rsrc, tail);
                                }
                                x64::store_fp_disp(&mut code.0, double, XMM14, rdst, 0);
                                if tail != 0 {
                                    if !is_move {
                                        x64::load_fp_disp(&mut code.0, double, XMM14, rsrc, tail);
                                    }
                                    let last = if is_move { XMM15 } else { XMM14 };
                                    x64::store_fp_disp(&mut code.0, double, last, rdst, tail);
                                }
                            } else if is_move && (17..=32).contains(&orig_len) {
                                // Read both chunks before writing. Keep the exact 8-byte tail at 24.
                                x64::movdqu_load(&mut (&mut code.0, alloc), XMM14, rsrc, 0);
                                if orig_len == 24 {
                                    x64::load_fp_disp(&mut code.0, true, XMM15, rsrc, 16);
                                    x64::movdqu_store(&mut (&mut code.0, alloc), XMM14, rdst, 0);
                                    x64::store_fp_disp(&mut code.0, true, XMM15, rdst, 16);
                                } else {
                                    let tail = i32_of(orig_len - 16);
                                    x64::movdqu_load(&mut (&mut code.0, alloc), XMM15, rsrc, tail);
                                    x64::movdqu_store(&mut (&mut code.0, alloc), XMM14, rdst, 0);
                                    x64::movdqu_store(&mut (&mut code.0, alloc), XMM15, rdst, tail);
                                }
                            } else {
                                emit_x64_bulk_chunks(&mut code.0, orig_len, rdst, Some(rsrc));
                            }
                        }
                    }
                }
                Op::AtomicLoad => {
                    let bytes = atomic_bytes(ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 atomic load type",
                    })?;
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rp = ctx.load_gpr(&mut code.0, at_u32(view.data, inst), R11)?;
                    // x86-64 TSO: aligned loads are acquire/seq_cst automatically!
                    x64::load_disp(&mut (&mut code.0, alloc), bytes, rd, rp, 0);
                    if ty == Ty::I1 {
                        X64EmitCtx::narrow_x64(&mut code.0, rd, 1);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::AtomicStore => {
                    let (val, ptr) = ctx.binary_args(inst);
                    let val_ty = ty_at(view.tys, to_idx(val));
                    let bytes = atomic_bytes(val_ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 atomic store type",
                    })?;
                    let mut rv = ctx.load_gpr(&mut code.0, val, R10)?;
                    let rp = ctx.load_gpr(&mut code.0, ptr, R11)?;
                    if val_ty == Ty::I1 {
                        copy_gpr(&mut code.0, false, R10, rv);
                        X64EmitCtx::narrow_x64(&mut code.0, R10, 1);
                        rv = R10;
                    }
                    x64::store_disp(&mut (&mut code.0, alloc), bytes, rv, rp, 0);
                    if Flags(at_u8(view.flags, inst)).ordering() == Some(Ordering::SeqCst) {
                        x64::mfence(&mut code.0);
                    }
                }
                Op::AtomicRmw => {
                    let at = to_idx(at_u32(view.data, inst));
                    let kind = AtomicRmw::from_word(at_u32(view.extra, at)).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "invalid x86-64 atomic_rmw kind",
                    })?;
                    let ptr_v = at_u32(view.extra, at + 1);
                    let val_v = at_u32(view.extra, at + 2);
                    let bytes = atomic_bytes(ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 atomic_rmw width",
                    })?;
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    // Arithmetic wraps modulo two. Signed true is -1, so signed
                    // minimum selects true and signed maximum selects false.
                    let kind = if bits == 1 {
                        match kind {
                            AtomicRmw::Add | AtomicRmw::Sub | AtomicRmw::Xor => AtomicRmw::Xor,
                            AtomicRmw::Min | AtomicRmw::Umax | AtomicRmw::Or => AtomicRmw::Or,
                            AtomicRmw::Max | AtomicRmw::Umin | AtomicRmw::And => AtomicRmw::And,
                            AtomicRmw::Nand | AtomicRmw::Xchg => kind,
                        }
                    } else {
                        kind
                    };
                    match kind {
                        AtomicRmw::Add | AtomicRmw::Sub | AtomicRmw::Xchg => {
                            let rp = ctx.load_gpr(&mut code.0, ptr_v, R11)?;
                            let rv = ctx.load_gpr(&mut code.0, val_v, R10)?;
                            // rd may reuse the address register at its last use.
                            copy_gpr(&mut code.0, true, R10, rv);
                            if kind == AtomicRmw::Xchg {
                                if bits == 1 {
                                    X64EmitCtx::narrow_x64(&mut code.0, R10, 1);
                                }
                                x64::xchg_mem(&mut code.0, bytes, rp, R10);
                            } else {
                                if kind == AtomicRmw::Sub {
                                    x64::neg_r(&mut code.0, bytes == 8, R10);
                                }
                                x64::lock_xadd(&mut code.0, bytes, rp, R10);
                            }
                            copy_gpr(&mut code.0, true, rd, R10);
                            if bits < 64 {
                                X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                            }
                        }
                        AtomicRmw::And
                        | AtomicRmw::Nand
                        | AtomicRmw::Or
                        | AtomicRmw::Xor
                        | AtomicRmw::Max
                        | AtomicRmw::Min
                        | AtomicRmw::Umax
                        | AtomicRmw::Umin => {
                            // General `lock cmpxchg` CAS loop across 8/16/32/64-bit widths!
                            // Fixed register roles inside loop: `R11` = ptr, `RCX` = operand, `RAX` = old, `R10` = new.
                            let save_rax = rd != RAX;
                            let save_rcx = rd != RCX;
                            if save_rax {
                                x64::push_r64(&mut (&mut code.0, alloc), RAX);
                            }
                            if save_rcx {
                                x64::push_r64(&mut (&mut code.0, alloc), RCX);
                            }
                            let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rcx { 8i32 } else { 0i32 });
                            let rp_tmp = ctx.load_gpr_adjusted(&mut code.0, ptr_v, R11, sp_adj)?;
                            copy_gpr(&mut code.0, true, R11, rp_tmp);
                            let rv_tmp = ctx.load_gpr_adjusted(&mut code.0, val_v, RCX, sp_adj)?;
                            copy_gpr(&mut code.0, true, RCX, rv_tmp);
                            let signed = matches!(kind, AtomicRmw::Min | AtomicRmw::Max);
                            let unsigned = matches!(kind, AtomicRmw::Umin | AtomicRmw::Umax);
                            if signed {
                                match bytes {
                                    1 => x64::movsx_b(&mut code.0, RCX, RCX),
                                    2 => x64::movsx_w(&mut code.0, RCX, RCX),
                                    4 => x64::movsxd(&mut code.0, RCX, RCX),
                                    _ => {}
                                }
                            } else if unsigned && bits < 64 {
                                X64EmitCtx::narrow_x64(&mut code.0, RCX, bits);
                            }
                            x64::load_disp(&mut (&mut code.0, alloc), bytes, RAX, R11, 0);
                            let loop_head = code.len();
                            if signed {
                                match bytes {
                                    1 => x64::movsx_b(&mut code.0, R10, RAX),
                                    2 => x64::movsx_w(&mut code.0, R10, RAX),
                                    4 => x64::movsxd(&mut code.0, R10, RAX),
                                    _ => x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX),
                                }
                            } else {
                                x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX);
                                if unsigned && bits < 64 {
                                    X64EmitCtx::narrow_x64(&mut code.0, R10, bits);
                                }
                            }
                            if signed || unsigned {
                                let max = matches!(kind, AtomicRmw::Max | AtomicRmw::Umax);
                                let cc = match (signed, max) {
                                    (true, true) => Cc::L,
                                    (true, false) => Cc::G,
                                    (false, true) => Cc::B,
                                    (false, false) => Cc::A,
                                };
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x39, R10, RCX);
                                x64::cmovcc(&mut code.0, true, cc, R10, RCX);
                            } else {
                                let opcode = if kind == AtomicRmw::Or { 0x09 } else if kind == AtomicRmw::Xor { 0x31 } else { 0x21 };
                                x64::alu_rr(&mut (&mut code.0, alloc), true, opcode, R10, RCX);
                                if kind == AtomicRmw::Nand {
                                    x64::not_r(&mut code.0, true, R10);
                                }
                            }
                            if bits == 1 {
                                X64EmitCtx::narrow_x64(&mut code.0, R10, 1);
                            }
                            x64::lock_cmpxchg(&mut code.0, bytes, R11, R10);
                            let retry_disp = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                            patch_rel32(code.as_mut_slice(), retry_disp, loop_head)?;
                            if bits < 64 {
                                X64EmitCtx::narrow_x64(&mut code.0, RAX, bits);
                            }
                            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX);
                            if save_rcx {
                                x64::pop_r64(&mut (&mut code.0, alloc), RCX);
                            }
                            if save_rax {
                                x64::pop_r64(&mut (&mut code.0, alloc), RAX);
                            }
                            copy_gpr(&mut code.0, true, rd, R10);
                        }
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Cmpxchg => {
                    let at = to_idx(at_u32(view.data, inst));
                    let ptr_v = at_u32(view.extra, at);
                    let exp_v = at_u32(view.extra, at + 1);
                    let new_v = at_u32(view.extra, at + 2);
                    let exp_ty = ty_at(view.tys, to_idx(exp_v));
                    let bytes = atomic_bytes(exp_ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 cmpxchg width",
                    })?;
                    let vbits = exp_ty.bits(64);
                    let dst_loc = at_loc(loc_of, inst);
                    let save_rax = !matches!(dst_loc, X64Loc::GprPair(RAX, _) | X64Loc::GprPair(_, RAX));
                    if save_rax {
                        x64::push_r64(&mut (&mut code.0, alloc), RAX);
                    }
                    let sp_adj = if save_rax { 8i32 } else { 0i32 };
                    let mut rp = ctx.load_gpr_adjusted(&mut code.0, ptr_v, R11, sp_adj)?;
                    if rp == RAX {
                        x64::mov_rr(&mut (&mut code.0, alloc), true, R11, RAX);
                        rp = R11;
                    }
                    let mut rn = ctx.load_gpr_adjusted(&mut code.0, new_v, R10, sp_adj)?;
                    if rn == RAX {
                        x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX);
                        rn = R10;
                    }
                    let re = ctx.load_gpr_adjusted(&mut code.0, exp_v, RAX, sp_adj)?;
                    copy_gpr(&mut code.0, true, RAX, re);
                    if vbits == 1 {
                        // Retry a byte mismatch only when the logical bit still
                        // matches. AL carries the observed byte, including padding.
                        copy_gpr(&mut code.0, true, R11, rp);
                        copy_gpr(&mut code.0, false, R10, rn);
                        X64EmitCtx::narrow_x64(&mut code.0, R10, 1);
                        X64EmitCtx::narrow_x64(&mut code.0, RAX, 1);
                        x64::push_r64(&mut (&mut code.0, alloc), RCX);
                        let retry = code.len();
                        x64::mov_rr(&mut (&mut code.0, alloc), false, RCX, RAX);
                        x64::lock_cmpxchg(&mut code.0, bytes, R11, R10);
                        let success = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                        x64::alu_rr(&mut (&mut code.0, alloc), false, 0x31, RCX, RAX);
                        x64::test_ri(&mut code.0, false, RCX, 1);
                        let padding = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                        patch_rel32(code.as_mut_slice(), padding, retry)?;
                        let done = code.len();
                        patch_rel32(code.as_mut_slice(), success, done)?;
                        x64::pop_r64(&mut (&mut code.0, alloc), RCX); // preserves ZF
                    } else {
                        x64::lock_cmpxchg(&mut code.0, bytes, rp, rn);
                    }
                    x64::setcc_zext(&mut code.0, Cc::E, R11); // R11 = ok (i1)
                    if vbits < 64 {
                        X64EmitCtx::narrow_x64(&mut code.0, RAX, vbits);
                    }
                    x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX); // R10 = old
                    if save_rax {
                        x64::pop_r64(&mut (&mut code.0, alloc), RAX);
                    }
                    store_x64_flag_pair(ctx, &mut code.0, inst, "unexpected x64 cmpxchg dst loc")?;
                }
                Op::Project => {
                    let at = to_idx(at_u32(view.data, inst));
                    let src_v = to_idx(at_u32(view.extra, at));
                    let field_idx = at_u32(view.extra, at + 1);
                    let src_loc = at_loc(loc_of, src_v);
                    if let Some(double) = fp_ty {
                        let (vd, sp) = ctx.dst_xmm(inst)?;
                        match src_loc {
                            X64Loc::XmmPair(lo, hi) => {
                                let sr = if field_idx == 0 { lo } else { hi };
                                copy_fp(&mut code.0, double, vd, sr);
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                let slot = if field_idx == 0 { s0 } else { s1 };
                                x64::load_fp_disp(&mut code.0, double, vd, frame_reg, spill_off(spill_base, slot));
                            }
                            X64Loc::None | X64Loc::Gpr(_) | X64Loc::Xmm(_) | X64Loc::GprSpill(_)
                            | X64Loc::XmmSpill(_) | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_)
                            | X64Loc::Vec512Spill(_) | X64Loc::GprPair(..) | X64Loc::AsmSpill(_)
                            | X64Loc::WideOvfSpill(_) => {
                                return Err(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "unexpected x64 fp project source",
                                });
                            }
                        }
                        ctx.store_fp_spill(&mut code.0, double, vd, sp);
                    } else {
                        let (rd, sp) = ctx.dst_gpr(inst)?;
                        match src_loc {
                            X64Loc::GprPair(lo, hi) => {
                                let sr = if field_idx == 0 { lo } else { hi };
                                copy_gpr(&mut code.0, true, rd, sr);
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                let slot = if field_idx == 0 { s0 } else { s1 };
                                x64::load_disp(&mut (&mut code.0, alloc), 8, rd, frame_reg, spill_off(spill_base, slot));
                            }
                            X64Loc::WideOvfSpill(base_slot) => {
                                x64::load_disp(&mut (&mut code.0, alloc), 8, rd, frame_reg, spill_off(spill_base, base_slot + 2));
                            }
                            X64Loc::None | X64Loc::Gpr(_) | X64Loc::Xmm(_) | X64Loc::GprSpill(_)
                            | X64Loc::XmmSpill(_) | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_)
                            | X64Loc::Vec512Spill(_) | X64Loc::XmmPair(..) | X64Loc::AsmSpill(_) => {
                                return Err(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "unexpected x64 gpr project source",
                                });
                            }
                        }
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                    }
                }
                Op::Fence => {
                    if !Flags(at_u8(view.flags, inst)).contains(Flags::SINGLE_THREAD)
                        && Flags(at_u8(view.flags, inst)).ordering() == Some(Ordering::SeqCst)
                    {
                        x64::mfence(&mut code.0);
                    }
                }
                Op::DataAddr | Op::FuncAddr => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let mut rows = scratch_vec(cap::Vec::new());
                    let first_target = out.targets.len();
                    emit_symbol_addr(&mut code.0, out, &view, names, inst, rd, &mut rows.0)?;
                    index_x64_outsides(&mut ctx.c_routines, out, first_target);
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::TlsAddr => {
                    // System V AMD64 ELF indexed thread-local fast path + slow-path getter (`blaze-code/src/tls.rs`):
                    //   rdi = &DESC (GotPc32), r10 = DESC.root (signed offset from %fs:0),
                    //   rdx = fs:[0] + r10 (root_at), r11 = *root_at (table), rsi = INDEX (GotPc32),
                    //   fast hit: rax = table.slots[index] (`[r11 + rsi*8 + 32]`),
                    //   slow miss: call TlsGetter(rdi=desc, rsi=index, rdx=root_at) -> rax!
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rec = view.reference(RefId(at_u32(view.data, inst)));
                    let desc_t = resolve_x64_outside(names, Outside::TlsDesc, Space::Static, true, out, inst)?;
                    let idx_t = resolve_x64_outside(names, Outside::Tls(rec.place), Space::Tls, false, out, inst)?;
                    let getter_t = resolve_x64_outside(names, Outside::TlsGetter, Space::Func, true, out, inst)?;
                    let d_desc = u32_of(x64::mov_rip_got(&mut code.0, RDI));
                    out.relocs.push(Reloc { at: d_desc, in_relro: false, kind: RelocKind::GotPc32, target: desc_t, addend: -4 });
                    x64::load_disp(&mut (&mut code.0, alloc), 8, R10, RDI, blaze_code::tls::DESC_ROOT);
                    // Sign-extend bit 62 over the `ROOT_OWN` flag bit (bit 63).
                    x64::shift_ri(&mut code.0, true, 4, R10, 1);
                    x64::shift_ri(&mut code.0, true, 7, R10, 1);
                    x64::mov_fs_zero(&mut (&mut code.0, alloc), RDX);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, RDX, R10);
                    x64::load_disp(&mut (&mut code.0, alloc), 8, R11, RDX, 0);
                    let d_idx = u32_of(x64::mov_rip_got(&mut code.0, RSI));
                    out.relocs.push(Reloc { at: d_idx, in_relro: false, kind: RelocKind::GotPc32, target: idx_t, addend: -4 });
                    x64::test_rr(&mut (&mut code.0, alloc), true, R11, R11);
                    let no_table = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                    x64::load_disp(&mut (&mut code.0, alloc), 8, R10, R11, blaze_code::tls::TABLE_LEN);
                    x64::alu_rr(&mut (&mut code.0, alloc), true, 0x39, RSI, R10);
                    let too_short = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ae);
                    x64::load_sib_disp(&mut code.0, 8, RAX, R11, RSI, 3, blaze_code::tls::TABLE_SLOTS);
                    x64::test_rr(&mut (&mut code.0, alloc), true, RAX, RAX);
                    let found = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                    patch_here(code.as_mut_slice(), no_table)?;
                    patch_here(code.as_mut_slice(), too_short)?;
                    ctx.emit_relocated_call(&mut code.0, out, getter_t, ctx.record_continue);
                    patch_here(code.as_mut_slice(), found)?;
                    copy_gpr(&mut code.0, true, rd, RAX);
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Neg | Op::Not => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rs = ctx.load_gpr(&mut code.0, at_u32(view.data, inst), R10)?;
                    let w64 = bits != 32;
                    copy_gpr(&mut code.0, w64, rd, rs);
                    if op == Op::Neg {
                        x64::neg_r(&mut code.0, w64, rd);
                    } else {
                        x64::not_r(&mut code.0, w64, rd);
                    }
                    if bits < 32 {
                        X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let w64 = bits != 32;
                    if let (Op::Add, X64Fusion::LeaAddScale { a, b, scale_log2, .. }) =
                        (op, at_fusion(fusion, inst))
                    {
                        let ra = ctx.load_gpr(&mut code.0, a, R10)?;
                        let rb = ctx.load_gpr(&mut code.0, b, R11)?;
                        x64::lea_sib(&mut code.0, w64, rd, ra, rb, scale_log2, 0);
                    } else {
                        let encoding = if op == Op::Add {
                            X64IntBin::Group1(0)
                        } else if op == Op::Sub {
                            X64IntBin::Group1(5)
                        } else if op == Op::Mul {
                            X64IntBin::Mul
                        } else if op == Op::And {
                            X64IntBin::Group1(4)
                        } else if op == Op::Or {
                            X64IntBin::Group1(1)
                        } else {
                            X64IntBin::Group1(6)
                        };
                        let (lhs, rhs) = ctx.binary_args(inst);
                        let imm32 = |v: u32| at_opt(const_u64, to_idx(v)).and_then(|c| i32::try_from(c.cast_signed()).ok());
                        // Prefer the right constant when both operands fit.
                        let pair = imm32(rhs).map(|c| (lhs, c)).or_else(|| {
                            if op == Op::Sub { None } else { imm32(lhs).map(|c| (rhs, c)) }
                        });
                        if let Some((value, imm)) = pair {
                            let src = ctx.load_gpr(&mut code.0, value, R10)?;
                            encoding.emit_imm(&mut code.0, w64, rd, src, imm);
                        } else {
                            let rl = ctx.load_gpr(&mut code.0, lhs, R10)?;
                            let rr = ctx.load_gpr(&mut code.0, rhs, R11)?;
                            encoding.emit_regs(&mut code.0, w64, rd, rl, rr);
                        }
                        if bits < 32 && matches!(op, Op::Add | Op::Sub | Op::Mul) {
                            X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                        }
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr => {
                    let (lhs, rhs) = ctx.binary_args(inst);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let w64 = bits != 32;
                    let ext = if op == Op::Rotl {
                        0
                    } else if op == Op::Rotr {
                        1
                    } else if op == Op::Shl {
                        4
                    } else if op == Op::Lshr {
                        5
                    } else {
                        7
                    };
                    let rl = ctx.load_gpr(&mut code.0, lhs, R10)?;
                    if bits < 32 {
                        // LIR: the amount is taken modulo the width. The value is widened to 64
                        // bits (sign-extended for `ashr`, replicated every `bits` for a rotate)
                        // so a 64-bit shift by `amount < bits` gives the narrow result.
                        X64EmitCtx::extend_x64(&mut code.0, R10, rl, bits, op == Op::Ashr);
                        if matches!(op, Op::Rotl | Op::Rotr) {
                            x64::mov_imm64(&mut code.0, R11, u64::MAX / (u64::MAX >> (64 - bits)));
                            x64::imul_rr(&mut code.0, true, R10, R11);
                        }
                        if let Some(k) = at_opt(const_u64, to_idx(rhs)) {
                            let sh = u8_of(k % u64::from(bits));
                            if sh > 0 {
                                x64::shift_ri(&mut code.0, true, ext, R10, sh);
                            }
                        } else {
                            let rr = ctx.load_gpr(&mut code.0, rhs, R11)?;
                            x64::push_r64(&mut (&mut code.0, alloc), RCX);
                            x64::mov_rr(&mut (&mut code.0, alloc), true, RCX, rr);
                            x64::alu_ri(&mut (&mut code.0, alloc), false, 4, RCX, i32_of(bits) - 1);
                            x64::shift_cl(&mut code.0, true, ext, R10);
                            x64::pop_r64(&mut (&mut code.0, alloc), RCX);
                        }
                        x64::mov_rr(&mut (&mut code.0, alloc), true, rd, R10);
                    } else if let Some(k) = at_opt(const_u64, to_idx(rhs)) {
                        let sh = u8_of(k & u64::from(bits - 1));
                        copy_gpr(&mut code.0, w64, rd, rl);
                        if sh > 0 {
                            x64::shift_ri(&mut code.0, w64, ext, rd, sh);
                        }
                    } else if has_bmi2 && matches!(op, Op::Shl | Op::Lshr | Op::Ashr) && (bits == 64 || bits == 32) {
                        // BMI2 3-operand variable shift (`shlx`/`shrx`/`sarx`) — ZERO `rcx` clobber!
                        let rr = ctx.load_gpr(&mut code.0, rhs, R11)?;
                        let shift = if op == Op::Shl {
                            x64::Bmi2Shift::Shl
                        } else if op == Op::Ashr {
                            x64::Bmi2Shift::Ashr
                        } else {
                            x64::Bmi2Shift::Lshr
                        };
                        x64::bmi2_shiftx(&mut code.0, w64, shift, rd, rl, rr);
                    } else {
                        // Variable shift uses `CL`: save `RCX` into `R11` if needed.
                        let rr = ctx.load_gpr(&mut code.0, rhs, R11)?;
                        let save_rcx = rr != RCX && rd != RCX;
                        if save_rcx {
                            x64::push_r64(&mut (&mut code.0, alloc), RCX);
                        }
                        if rd == RCX {
                            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, rl);
                            x64::mov_rr(&mut (&mut code.0, alloc), true, RCX, rr);
                            x64::shift_cl(&mut code.0, w64, ext, R10);
                            x64::mov_rr(&mut (&mut code.0, alloc), true, rd, R10);
                        } else {
                            copy_gpr(&mut code.0, w64, rd, rl);
                            copy_gpr(&mut code.0, true, RCX, rr);
                            x64::shift_cl(&mut code.0, w64, ext, rd);
                        }
                        if save_rcx {
                            x64::pop_r64(&mut (&mut code.0, alloc), RCX);
                        }
                    }
                    if bits < 32 {
                        X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem | Op::Umulhi | Op::Smulhi => {
                    let (ra_v, rb_v) = ctx.binary_args(inst);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    if bits < 64 && matches!(op, Op::Umulhi | Op::Smulhi) {
                        // The entire narrow product fits in one register. RDX would
                        // contain bits 64..127, not the high half at this width.
                        let signed = op == Op::Smulhi;
                        let ra = ctx.load_gpr(&mut code.0, ra_v, R10)?;
                        let rb = ctx.load_gpr(&mut code.0, rb_v, R11)?;
                        X64EmitCtx::extend_x64(&mut code.0, R10, ra, bits, signed);
                        X64EmitCtx::extend_x64(&mut code.0, R11, rb, bits, signed);
                        x64::imul_rr(&mut code.0, true, R10, R11);
                        x64::shift_ri(&mut code.0, true, 5, R10, u8_of(bits));
                        X64EmitCtx::narrow_x64(&mut code.0, R10, bits);
                        copy_gpr(&mut code.0, true, rd, R10);
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                        return Ok((code, true));
                    }
                    let plan = if op == Op::Udiv && bits == 64 {
                        at_opt(const_u64, to_idx(rb_v)).and_then(compute_magic_udiv64)
                    } else {
                        None
                    };
                    // MULX only needs RDX. Baseline MUL/DIV/IDIV also clobber RAX.
                    let use_mulx = has_bmi2 && bits == 64 && (op == Op::Umulhi || plan.is_some());
                    let save_rax = !use_mulx && rd != RAX;
                    let save_rdx = rd != RDX;
                    if save_rax {
                        x64::push_r64(&mut (&mut code.0, alloc), RAX);
                    }
                    if save_rdx {
                        x64::push_r64(&mut (&mut code.0, alloc), RDX);
                    }
                    // Note: stack pointer shifted by `(save_rax + save_rdx) * 8`!
                    let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rdx { 8i32 } else { 0i32 });
                    let mut ra = ctx.load_gpr_adjusted(&mut code.0, ra_v, R10, sp_adj)?;
                    if let Some(magic_plan) = plan {
                        if use_mulx && ra == RDX {
                            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
                            ra = R10;
                        }
                        match magic_plan {
                            MagicUdiv64::CompareGe(d) => {
                                x64::mov_imm64(&mut code.0, R11, d);
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x39, ra, R11);
                                x64::setcc_zext(&mut code.0, Cc::Ae, R10);
                            }
                            MagicUdiv64::MulShift { magic, shift } => {
                                if use_mulx {
                                    x64::mov_imm64(&mut code.0, RDX, magic);
                                    x64::bmi2_mulx(&mut code.0, R10, R11, ra); // R10 = umulh(magic, ra)
                                    if shift > 0 {
                                        x64::shift_ri(&mut code.0, true, 5, R10, u8_of(shift));
                                    }
                                } else {
                                    x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, ra);
                                    x64::mov_imm64(&mut code.0, R11, magic);
                                    x64::mul_r64(&mut code.0, R11); // RDX = umulh(ra, magic)
                                    if shift > 0 {
                                        x64::shift_ri(&mut code.0, true, 5, RDX, u8_of(shift));
                                    }
                                    x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
                                }
                            }
                            MagicUdiv64::MulAddShift { magic, post_shift } => {
                                if !use_mulx || ra != R10 {
                                    x64::mov_rr(&mut (&mut code.0, alloc), true, R10, ra);
                                }
                                if use_mulx {
                                    x64::mov_imm64(&mut code.0, RDX, magic);
                                    x64::bmi2_mulx(&mut code.0, RDX, R11, R10); // RDX = q
                                } else {
                                    x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, ra);
                                    x64::mov_imm64(&mut code.0, R11, magic);
                                    x64::mul_r64(&mut code.0, R11); // RDX = q
                                }
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x29, R10, RDX); // R10 = ra - q
                                x64::shift_ri(&mut code.0, true, 5, R10, 1); // >> 1
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, R10, RDX); // + q
                                if post_shift > 0 {
                                    x64::shift_ri(&mut code.0, true, 5, R10, u8_of(post_shift));
                                }
                            }
                        }
                    } else if use_mulx {
                        let rb = ctx.load_gpr_adjusted(&mut code.0, rb_v, R11, sp_adj)?;
                        if ra == RDX {
                            x64::bmi2_mulx(&mut code.0, R10, R11, rb);
                        } else if rb == RDX {
                            x64::bmi2_mulx(&mut code.0, R10, R11, ra);
                        } else {
                            x64::mov_rr(&mut (&mut code.0, alloc), true, RDX, ra);
                            x64::bmi2_mulx(&mut code.0, R10, R11, rb);
                        }
                    } else {
                        let rb = ctx.load_gpr_adjusted(&mut code.0, rb_v, R11, sp_adj)?;
                        x64::mov_rr(&mut (&mut code.0, alloc), true, R11, rb);
                        x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, ra);
                        if op == Op::Umulhi {
                            x64::mul_r64(&mut code.0, R11);
                            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
                        } else if op == Op::Smulhi {
                            x64::imul_1op_r64(&mut code.0, R11);
                            x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RDX);
                        } else {
                            emit_scalar_div(&mut code.0, out, op, bits)?;
                        }
                    }
                    if save_rdx {
                        x64::pop_r64(&mut (&mut code.0, alloc), RDX);
                    }
                    if save_rax {
                        x64::pop_r64(&mut (&mut code.0, alloc), RAX);
                    }
                    copy_gpr(&mut code.0, true, rd, R10);
                    if bits < 64 {
                        X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rl = ctx.load_gpr(&mut code.0, at_u32(view.extra, at), R10)?;
                    let rr = ctx.load_gpr(&mut code.0, at_u32(view.extra, at + 1), R11)?;
                    // Signed i1 orders 1 (-1) before 0.
                    let cc = if op == Op::Umin || (bits == 1 && op == Op::Smax) {
                        Cc::A
                    } else if op == Op::Umax || (bits == 1 && op == Op::Smin) {
                        Cc::B
                    } else if op == Op::Smin {
                        Cc::G
                    } else {
                        Cc::L
                    };
                    // Narrow inputs are zero-extended. Compare at their actual sign bit.
                    x64::alu_rr_sized(&mut code.0, x64_alu_width(bits, inst)?, x64::SizedAlu::Cmp, rl, rr);
                    let w64 = bits != 32;
                    if rd == rr {
                        x64::cmovcc(&mut code.0, w64, cc.invert(), rd, rl);
                    } else {
                        copy_gpr(&mut code.0, w64, rd, rl);
                        x64::cmovcc(&mut code.0, w64, cc, rd, rr);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::UaddOverflow
                | Op::SaddOverflow
                | Op::UsubOverflow
                | Op::SsubOverflow
                | Op::UmulOverflow
                | Op::SmulOverflow => {
                    let (lhs_v, rhs_v) = ctx.binary_args(inst);
                    let op_bits = ty_at(view.tys, to_idx(lhs_v)).bits(64);
                    let width = x64_alu_width(op_bits, inst)?;
                    let dst_loc = at_loc(loc_of, inst);
                    if matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow) {
                        let is_sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
                        let is_signed = matches!(op, Op::SaddOverflow | Op::SsubOverflow);
                        let ra = ctx.load_gpr(&mut code.0, lhs_v, R10)?;
                        let rb = ctx.load_gpr(&mut code.0, rhs_v, R11)?;
                        copy_gpr(&mut code.0, true, R10, ra);
                        let alu = if is_sub { x64::SizedAlu::Sub } else { x64::SizedAlu::Add };
                        x64::alu_rr_sized(&mut code.0, width, alu, R10, rb);
                        x64::setcc_zext(&mut code.0, if is_signed { Cc::O } else { Cc::B }, R11);
                        if op_bits < 32 {
                            X64EmitCtx::narrow_x64(&mut code.0, R10, op_bits);
                        }
                    } else if op == Op::UmulOverflow && op_bits == 64 {
                        let save_rax = !matches!(dst_loc, X64Loc::GprPair(a, b) if a == RAX || b == RAX);
                        let save_rdx = !matches!(dst_loc, X64Loc::GprPair(a, b) if a == RDX || b == RDX);
                        if save_rax {
                            x64::push_r64(&mut (&mut code.0, alloc), RAX);
                        }
                        if save_rdx {
                            x64::push_r64(&mut (&mut code.0, alloc), RDX);
                        }
                        let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rdx { 8i32 } else { 0i32 });
                        let ra = ctx.load_gpr_adjusted(&mut code.0, lhs_v, R10, sp_adj)?;
                        let rb = ctx.load_gpr_adjusted(&mut code.0, rhs_v, R11, sp_adj)?;
                        x64::mov_rr(&mut (&mut code.0, alloc), true, R11, rb);
                        x64::mov_rr(&mut (&mut code.0, alloc), true, RAX, ra);
                        x64::mul_r64(&mut code.0, R11); // RDX:RAX = RAX * R11; CF=OF=(RDX!=0)
                        x64::setcc_zext(&mut code.0, Cc::B, R11);
                        x64::mov_rr(&mut (&mut code.0, alloc), true, R10, RAX);
                        if save_rdx {
                            x64::pop_r64(&mut (&mut code.0, alloc), RDX);
                        }
                        if save_rax {
                            x64::pop_r64(&mut (&mut code.0, alloc), RAX);
                        }
                    } else {
                        let ra = ctx.load_gpr(&mut code.0, lhs_v, R10)?;
                        let rb = ctx.load_gpr(&mut code.0, rhs_v, R11)?;
                        let signed = op == Op::SmulOverflow;
                        if matches!(op_bits, 8 | 16) {
                            X64EmitCtx::extend_x64(&mut code.0, R10, ra, op_bits, signed);
                            X64EmitCtx::extend_x64(&mut code.0, R11, rb, op_bits, signed);
                            x64::imul_rr(&mut code.0, false, R10, R11);
                            if signed {
                                X64EmitCtx::extend_x64(&mut code.0, R11, R10, op_bits, true);
                                x64::alu_rr(&mut (&mut code.0, alloc), false, 0x39, R10, R11);
                                x64::setcc_zext(&mut code.0, Cc::Ne, R11);
                            } else {
                                x64::alu_ri(&mut (&mut code.0, alloc), false, 7, R10, if op_bits == 8 { 0xff } else { 0xffff });
                                x64::setcc_zext(&mut code.0, Cc::A, R11);
                            }
                            X64EmitCtx::narrow_x64(&mut code.0, R10, op_bits);
                        } else if !signed {
                            // 32-bit unsigned overflow iff the upper product half is nonzero.
                            x64::mov_rr(&mut (&mut code.0, alloc), false, R10, ra);
                            x64::mov_rr(&mut (&mut code.0, alloc), false, R11, rb);
                            x64::imul_rr(&mut code.0, true, R10, R11);
                            x64::mov_rr(&mut (&mut code.0, alloc), true, R11, R10);
                            x64::shift_ri(&mut code.0, true, 5, R11, 32);
                            x64::test_rr(&mut (&mut code.0, alloc), false, R11, R11);
                            x64::setcc_zext(&mut code.0, Cc::Ne, R11);
                            x64::mov_rr(&mut (&mut code.0, alloc), false, R10, R10);
                        } else if matches!(op_bits, 32 | 64) {
                            let w64 = op_bits == 64;
                            copy_gpr(&mut code.0, w64, R10, ra);
                            x64::imul_rr(&mut code.0, w64, R10, rb);
                            x64::setcc_zext(&mut code.0, Cc::O, R11);
                        }
                    }
                    store_x64_flag_pair(ctx, &mut code.0, inst, "unexpected x64 overflow dst loc")?;
                }
                Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat => {
                    let (lhs_v, rhs_v) = ctx.binary_args(inst);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let width = x64_alu_width(bits, inst)?;
                    let ra = ctx.load_gpr(&mut code.0, lhs_v, R10)?;
                    let rb = ctx.load_gpr(&mut code.0, rhs_v, R11)?;
                    copy_gpr(&mut code.0, true, rd, ra);
                    if op == Op::UaddSat {
                        let max_u = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
                        x64::alu_rr_sized(&mut code.0, width, x64::SizedAlu::Add, rd, rb);
                        x64::mov_imm64(&mut code.0, R11, max_u); // non-zero imm -> `mov`, preserves CF!
                        x64::cmovcc(&mut code.0, true, Cc::B, rd, R11);
                    } else if op == Op::UsubSat {
                        x64::alu_rr_sized(&mut code.0, width, x64::SizedAlu::Sub, rd, rb);
                        x64::sbb_rr(&mut code.0, R11, R11); // CF=1 => -1, CF=0 => 0
                        x64::not_r(&mut code.0, true, R11); // CF=1 => 0, CF=0 => -1
                        x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, rd, R11);
                    } else if matches!(op, Op::SaddSat | Op::SsubSat) {
                        let min_s = 1u64 << (bits - 1);
                        let max_s = min_s - 1;
                        let alu = if op == Op::SsubSat { x64::SizedAlu::Sub } else { x64::SizedAlu::Add };
                        x64::alu_rr_sized(&mut code.0, width, alu, rd, rb);
                        let skip_ovf = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::No);
                        // Overflow: wrapped sign (SF) is opposite true sign -> SF=1 => max_s, SF=0 => min_s!
                        x64::mov_imm64(&mut code.0, rd, min_s);
                        x64::mov_imm64(&mut code.0, R11, max_s);
                        x64::cmovcc(&mut code.0, true, Cc::S, rd, R11);
                        patch_here(code.as_mut_slice(), skip_ovf)?;
                    }
                    if bits < 64 {
                        X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rs = ctx.load_gpr(&mut code.0, at_u32(view.data, inst), R10)?;
                    let w64 = bits != 32;
                    if matches!(op, Op::Clz | Op::Ctz | Op::Popcnt) {
                        emit_scalar_count(&mut code.0, op, bits, rd, rs, ctx.has_avx2 && ctx.has_fma);
                    } else if op == Op::Bswap {
                        copy_gpr(&mut code.0, w64, rd, rs);
                        if bits == 64 || bits == 32 {
                            x64::bswap(&mut code.0, bits == 64, rd);
                        } else if bits == 16 {
                            x64::bswap(&mut code.0, false, rd);
                            x64::shift_ri(&mut code.0, false, 5, rd, 16);
                        }
                    } else if op == Op::Bitrev && bits == 1 {
                        copy_gpr(&mut code.0, false, rd, rs);
                    } else if op == Op::Bitrev {
                        copy_gpr(&mut code.0, bits == 64, rd, rs);
                        if bits == 64 {
                            let save_rax = rd == R10;
                            let mreg = if save_rax {
                                x64::push_r64(&mut (&mut code.0, alloc), RAX);
                                RAX
                            } else {
                                R10
                            };
                            for (mask, sh) in [
                                (0x5555_5555_5555_5555u64, 1u8),
                                (0x3333_3333_3333_3333u64, 2u8),
                                (0x0f0f_0f0f_0f0f_0f0fu64, 4u8),
                            ] {
                                x64::mov_imm64(&mut code.0, mreg, mask);
                                x64::mov_rr(&mut (&mut code.0, alloc), true, R11, rd);
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, rd, mreg);
                                x64::shift_ri(&mut code.0, true, 4, rd, sh);
                                x64::shift_ri(&mut code.0, true, 5, R11, sh);
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x21, R11, mreg);
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, rd, R11);
                            }
                            if save_rax {
                                x64::pop_r64(&mut (&mut code.0, alloc), RAX);
                            }
                            x64::bswap(&mut code.0, true, rd);
                        } else {
                            for (mask, sh) in [(0x5555_5555i32, 1u8), (0x3333_3333i32, 2u8), (0x0f0f_0f0fi32, 4u8)] {
                                x64::mov_rr(&mut (&mut code.0, alloc), false, R11, rd);
                                x64::alu_ri(&mut (&mut code.0, alloc), false, 4, rd, mask);
                                x64::shift_ri(&mut code.0, false, 4, rd, sh);
                                x64::shift_ri(&mut code.0, false, 5, R11, sh);
                                x64::alu_ri(&mut (&mut code.0, alloc), false, 4, R11, mask);
                                x64::alu_rr(&mut (&mut code.0, alloc), false, 0x09, rd, R11);
                            }
                            match bits {
                                8 => x64::movzx_b(&mut code.0, rd, rd),
                                16 => {
                                    x64::mov_rr(&mut (&mut code.0, alloc), false, R11, rd);
                                    x64::shift_ri(&mut code.0, false, 5, R11, 8);
                                    x64::shift_ri(&mut code.0, false, 4, rd, 8);
                                    x64::alu_rr(&mut (&mut code.0, alloc), false, 0x09, rd, R11);
                                    x64::movzx_w(&mut code.0, rd, rd);
                                }
                                _ => x64::bswap(&mut code.0, false, rd),
                            }
                        }
                    } else {
                        return Err(TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "unsupported x64 bitop",
                        });
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
                | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
                | Op::Cancelled | Op::GpuDiscard | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
                | Op::Asm | Op::Frem | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
                | Op::GpuBarrier | Op::Vconst | Op::Icmp | Op::Fcmp | Op::Select | Op::Zext | Op::Sext
                | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp
                | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum
                | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor
                | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Splat
                | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul
                | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
                | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
                | Op::ReduceFmax | Op::Bitmask | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
                | Op::AddrSpaceCast | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample
                | Op::RayQuery => return Ok((code, false)),
            }
        }
    }
    Ok((code, true))
}

/// BMI2 alone does not include the x86-64-v3 count instructions. Both
/// selectors reserve R10 and R11, and may supply R10 as source or destination.
pub(crate) fn emit_scalar_count(
    code: &mut cap::Vec<u8>, op: Op, bits: u32, rd: XReg, rs: XReg, v3: bool,
) using alloc: Alloc<'_> {
    let wide = bits == 64;
    let src = if bits < 32 {
        X64EmitCtx::extend_x64(code, R10, rs, bits, false);
        R10
    } else {
        rs
    };
    if v3 {
        if op == Op::Popcnt {
            x64::popcnt(code, wide, rd, src);
        } else if op == Op::Clz {
            x64::lzcnt(code, wide, rd, src);
            if bits < 32 {
                x64::alu_ri(&mut (&mut *code, alloc), false, 5, rd, i32_of(32 - bits));
            }
        } else {
            if bits < 32 {
                x64::alu_ri(&mut (&mut *code, alloc), false, 1, src, 1i32 << bits);
            }
            x64::tzcnt(code, wide, rd, src);
        }
    } else if op == Op::Clz {
        // BSR leaves its destination undefined for zero. Substitute -1
        // while ZF is live, then compute width - 1 - index.
        x64::mov_imm64(code, R11, u64::MAX);
        x64::bsr(code, wide, rd, src);
        x64::cmovcc(code, false, Cc::E, rd, R11);
        x64::neg_r(code, false, rd);
        x64::alu_ri(&mut (&mut *code, alloc), false, 0, rd, i32_of(bits) - 1);
    } else if op == Op::Ctz {
        x64::mov_imm64(code, R11, u64::from(bits));
        x64::bsf(code, wide, rd, src);
        x64::cmovcc(code, false, Cc::E, rd, R11);
    } else {
        // Sum adjacent bit fields into per-byte counts, then horizontally
        // sum the bytes with a multiply. Cost is independent of input bits.
        copy_gpr(code, wide, rd, src);
        let mask_reg = if rd == R10 { RAX } else { R10 };
        if wide && mask_reg == RAX {
            x64::push_r64(&mut (&mut *code, alloc), RAX);
        }
        for (shift, mask) in [(1u8, 0x5555_5555i32), (2, 0x3333_3333), (4, 0x0f0f_0f0f)] {
            x64::mov_rr(&mut (&mut *code, alloc), wide, R11, rd);
            x64::shift_ri(code, wide, 5, R11, shift);
            if shift == 4 {
                x64::alu_rr(&mut (&mut *code, alloc), wide, 0x01, rd, R11);
            }
            if wide {
                x64::mov_imm64(code, mask_reg, u64::from(mask.cast_unsigned()) * 0x1_0000_0001);
            }
            for reg in [R11, rd] {
                if (reg == rd && shift == 1) || (reg == R11 && shift == 4) {
                    continue;
                }
                if wide {
                    x64::alu_rr(&mut (&mut *code, alloc), true, 0x21, reg, mask_reg);
                } else {
                    x64::alu_ri(&mut (&mut *code, alloc), false, 4, reg, mask);
                }
            }
            if shift != 4 {
                x64::alu_rr(&mut (&mut *code, alloc), wide, if shift == 1 { 0x29 } else { 0x01 }, rd, R11);
            }
        }
        if wide {
            if mask_reg == RAX {
                x64::pop_r64(&mut (&mut *code, alloc), RAX);
            }
            x64::mov_imm64(code, R11, 0x0101_0101_0101_0101);
            x64::imul_rr(code, true, rd, R11);
        } else {
            x64::imul_rri(code, false, rd, rd, 0x0101_0101);
        }
        x64::shift_ri(code, wide, 5, rd, if wide { 56 } else { 24 });
    }
}

/// Shared scalar division contract: RAX holds the dividend, R11 the divisor.
/// Produce the result in R10 and record each explicit arithmetic trap at its UD2.
pub(crate) fn emit_scalar_div<'a>(
    code: &mut cap::Vec<u8>,
    out: &mut Emitted<'a>,
    op: Op,
    bits: u32,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let signed = matches!(op, Op::Sdiv | Op::Srem);
    if bits < 64 {
        for reg in [RAX, R11] {
            X64EmitCtx::extend_x64(code, reg, reg, bits, signed);
        }
    }
    x64::test_rr(&mut (&mut *code, alloc), true, R11, R11);
    x64::jcc_rel8(code, Cc::Ne, 2);
    emit_x64_intrinsic_trap(code, out, None)?;
    if op == Op::Sdiv {
        x64::alu_ri(&mut (&mut *code, alloc), true, 7, R11, -1);
        let skip_ovf = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::Ne);
        x64::mov_imm64(code, RDX, u64::MAX << (bits - 1));
        x64::alu_rr(&mut (&mut *code, alloc), true, 0x39, RAX, RDX);
        x64::jcc_rel8(code, Cc::Ne, 2);
        emit_x64_intrinsic_trap(code, out, None)?;
        patch_here(code, skip_ovf)?;
    } else if op == Op::Srem && bits == 64 {
        // MIN % -1 is zero, but IDIV would fault computing its quotient.
        x64::mov_imm64(code, RDX, 0);
        x64::alu_ri(&mut (&mut *code, alloc), true, 7, R11, -1);
        x64::cmovcc(code, true, Cc::E, RAX, RDX);
    }
    if signed {
        x64::cqo(code);
        x64::idiv_r64(code, R11);
    } else {
        x64::mov_imm64(code, RDX, 0);
        x64::div_r64(code, R11);
    }
    let quotient = matches!(op, Op::Udiv | Op::Sdiv);
    x64::mov_rr(&mut (&mut *code, alloc), true, R10, if quotient { RAX } else { RDX });
    Ok(())
}

/// Materialize an IEEE predicate, including unordered NaN comparisons.
/// The result is a zero-extended boolean. R11 is reserved for parity.
pub(crate) fn emit_scalar_fcmp(
    code: &mut cap::Vec<u8>, double: bool, cond: FloatCond, rd: XReg, a: XReg, b: XReg,
) using alloc: Alloc<'_> {
    // UCOMIS sets ZF=PF=CF on unordered inputs. Swap operands to
    // implement ordered less-than and unordered greater-than directly.
    let comparison = match cond {
        FloatCond::False | FloatCond::True => None,
        FloatCond::Ogt => Some((a, b, Cc::A)),
        FloatCond::Oge => Some((a, b, Cc::Ae)),
        FloatCond::Olt => Some((b, a, Cc::A)),
        FloatCond::Ole => Some((b, a, Cc::Ae)),
        FloatCond::Oeq | FloatCond::Ueq => Some((a, b, Cc::E)),
        FloatCond::One | FloatCond::Une => Some((a, b, Cc::Ne)),
        FloatCond::Ord => Some((a, b, Cc::Np)),
        FloatCond::Uno => Some((a, b, Cc::P)),
        FloatCond::Ult => Some((a, b, Cc::B)),
        FloatCond::Ule => Some((a, b, Cc::Be)),
        FloatCond::Ugt => Some((b, a, Cc::B)),
        FloatCond::Uge => Some((b, a, Cc::Be)),
    };
    if let Some((left, right, cc)) = comparison {
        x64::ucomis(code, double, left, right);
        x64::setcc_zext(code, cc, rd);
        if cond == FloatCond::Oeq {
            x64::setcc_zext(code, Cc::Np, R11);
            x64::alu_rr(&mut (&mut *code, alloc), false, 0x21, rd, R11);
        } else if cond == FloatCond::Une {
            x64::setcc_zext(code, Cc::P, R11);
            x64::alu_rr(&mut (&mut *code, alloc), false, 0x09, rd, R11);
        }
    } else {
        x64::mov_imm64(code, rd, u64::from(cond == FloatCond::True));
    }
}

// SSE writes its left operand. Save a distinct right operand before overwriting its register.
fn emit_scalar_fp_bin(code: &mut cap::Vec<u8>, double: bool, opcode: u8, vd: XReg, va: XReg, vb: XReg) using alloc: Alloc<'_> {
    let rhs = if vd == vb && vd != va {
        x64::movfp_rr(code, double, XMM15, vb);
        XMM15
    } else {
        vb
    };
    copy_fp(code, double, vd, va);
    x64::fp_bin(code, double, opcode, vd, rhs);
}

/// SSE min/max takes the right operand on ties and unordered comparisons.
/// The streaming and optimizing selectors share the exceptional cases.
pub(crate) fn emit_scalar_minmax(
    code: &mut cap::Vec<u8>, op: Op, double: bool, vd: XReg, va: XReg, vb: XReg,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let min = matches!(op, Op::FminNum | Op::Fminimum);
    let opcode = if min { 0x5d } else { 0x5f };
    x64::ucomis(code, double, va, vb);
    let unordered = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::P);
    let equal = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::E);
    emit_scalar_fp_bin(code, double, opcode, vd, va, vb);
    let done = x64::jmp_rel32(&mut (&mut *code, alloc));
    patch_here(code, equal)?;
    // Equal numbers differ only in the sign of zero. OR picks -0, AND picks +0.
    let rhs = sse_rhs(code, vd, va, vb);
    x64::fp_bitwise(code, double, if min { 0x56 } else { 0x54 }, vd, rhs);
    let tie_done = x64::jmp_rel32(&mut (&mut *code, alloc));
    patch_here(code, unordered)?;
    if matches!(op, Op::FminNum | Op::FmaxNum) {
        x64::ucomis(code, double, vb, vb);
        let right_nan = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::P);
        copy_fp(code, double, vd, vb);
        let right_number = x64::jmp_rel32(&mut (&mut *code, alloc));
        patch_here(code, right_nan)?;
        copy_fp(code, double, vd, va);
        x64::ucomis(code, double, vd, vd);
        let number = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::Np);
        // Two NaNs: a plain move could return a signaling NaN unchanged.
        x64::fp_bin(code, double, 0x58, vd, vd);
        patch_here(code, number)?;
        patch_here(code, right_number)?;
    } else {
        emit_scalar_fp_bin(code, double, 0x58, vd, va, vb);
    }
    patch_here(code, tie_done)?;
    patch_here(code, done)?;
    Ok(())
}

pub(crate) fn patch_here(code: &mut [u8], disp_at: usize) -> Result<(), TierError> {
    let target = code.len();
    patch_rel32(code, disp_at, target)
}

/// Scratch holds the original magnitude through the exceptional-value
/// branch and the signed integral part. Both registers may be spill scratch.
pub(crate) fn emit_scalar_round(
    code: &mut cap::Vec<u8>, op: Op, double: bool, has_sse41: bool,
    vd: XReg, vs: XReg, scratch: [XReg; 2],
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let [input, integral] = scratch;
    if has_sse41 && op != Op::Fround {
        let mode = if op == Op::Nearest {
            0x08
        } else if op == Op::Floor {
            0x09
        } else if op == Op::Ceil {
            0x0a
        } else {
            0x0b
        };
        x64::rounds(&mut (&mut *code, alloc), double, vd, vs, mode);
        return Ok(());
    }

    // Both thresholds are powers of two, so the high word suffices even for
    // f64. Comparing the magnitude as unsigned bits also catches NaNs and Inf.
    let compare_magnitude = |code: &mut cap::Vec<u8>, f64_high: i32, f32_bits: i32| {
        x64::mov_xmm_to_gpr(code, double, R11, input);
        if double {
            x64::shift_ri(code, true, 5, R11, 32);
        }
        x64::alu_ri(&mut (&mut *code, alloc), false, 4, R11, 0x7fff_ffff);
        x64::alu_ri(&mut (&mut *code, alloc), false, 7, R11, if double { f64_high } else { f32_bits });
    };
    copy_fp(code, double, input, vs);
    compare_magnitude(code, 0x4330_0000, 0x4b00_0000); // 2^52 or 2^23
    let unchanged = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::Ae);
    let sign = if double { 1u64 << 63 } else { 1u64 << 31 };
    let one = if double { 0x3ff0_0000_0000_0000u64 } else { 0x3f80_0000u64 };
    x64::mov_xmm_to_gpr(code, double, R10, input);
    x64::mov_imm64(code, R11, sign);
    x64::alu_rr(&mut (&mut *code, alloc), double, 0x21, R10, R11);
    if has_sse41 {
        // ROUNDSS/ROUNDSD have no ties-away mode. Truncate and adjust below.
        x64::rounds(&mut (&mut *code, alloc), double, integral, input, 0x0b);
    } else {
        x64::cvtts2si(code, double, double, R11, input);
        x64::cvtsi2s(code, double, double, integral, R11);
        // Integer conversion loses the sign of zero.
        x64::mov_xmm_to_gpr(code, double, R11, integral);
        x64::alu_rr(&mut (&mut *code, alloc), double, 0x09, R11, R10);
        x64::mov_gpr_to_xmm(code, double, integral, R11);
    }
    if matches!(op, Op::Fround | Op::Nearest) {
        // x - trunc(x) is exact by Sterbenz's lemma (or trunc(x) is zero).
        // Adding 0.5 to x first would misround the predecessor of 0.5.
        x64::fp_bin(code, double, 0x5c, input, integral);
        compare_magnitude(code, 0x3fe0_0000, 0x3f00_0000);
        let skip = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::B);
        // SSE2 CVTS2SI obeys MXCSR. For ties-to-even, use the parity
        // of the truncated integer instead, independent of that mode.
        let even = if op == Op::Nearest {
            let above = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::A);
            let low_nonzero = if double {
                // The high word matched 0.5. Any low bit makes it larger.
                x64::mov_xmm_to_gpr(code, false, R11, input);
                x64::test_rr(&mut (&mut *code, alloc), false, R11, R11);
                Some(x64::jcc_rel32(&mut (&mut *code, alloc), Cc::Ne))
            } else {
                None
            };
            x64::cvtts2si(code, double, double, R11, integral);
            x64::test_ri(code, false, R11, 1);
            let even = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::E);
            patch_here(code, above)?;
            if let Some(disp) = low_nonzero {
                patch_here(code, disp)?;
            }
            Some(even)
        } else {
            None
        };
        x64::mov_imm64(code, R11, one);
        x64::alu_rr(&mut (&mut *code, alloc), double, 0x09, R11, R10);
        x64::mov_gpr_to_xmm(code, double, input, R11);
        x64::fp_bin(code, double, 0x58, integral, input);
        patch_here(code, skip)?;
        if let Some(disp) = even {
            patch_here(code, disp)?;
        }
    } else if matches!(op, Op::Floor | Op::Ceil) {
        let (lhs, rhs, opcode) = if op == Op::Floor {
            (integral, input, 0x5c)
        } else {
            (input, integral, 0x58)
        };
        x64::ucomis(code, double, lhs, rhs);
        let skip = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::Be);
        x64::mov_imm64(code, R10, one);
        x64::mov_gpr_to_xmm(code, double, input, R10);
        x64::fp_bin(code, double, opcode, integral, input);
        patch_here(code, skip)?;
    }
    copy_fp(code, double, input, integral);
    patch_here(code, unchanged)?;
    copy_fp(code, double, vd, input);
    Ok(())
}

/// Scalar and vector lanes share the same extension and rounding rules.
/// R10 may hold the input. R10 and R11 are scratch.
pub(crate) fn emit_int_to_fp(
    code: &mut cap::Vec<u8>, double: bool, signed: bool, src_bits: u32, vd: XReg, rs: XReg,
) -> Result<(), TierError> using alloc: Alloc<'_> {
    if signed {
        let input = if src_bits < 32 {
            X64EmitCtx::extend_x64(code, R10, rs, src_bits, true);
            R10
        } else {
            rs
        };
        x64::cvtsi2s(code, double, src_bits == 64, vd, input);
    } else if src_bits <= 32 {
        // MOV r32, r32 must run even for rs == R10 to discard dirty frame bits.
        x64::mov_rr(&mut (&mut *code, alloc), false, R10, rs);
        if src_bits < 32 {
            X64EmitCtx::narrow_x64(code, R10, src_bits);
        }
        x64::cvtsi2s(code, double, true, vd, R10);
    } else {
        // Exact 64-bit unsigned -> float handling high bit (sticky LSB prevents double-rounding):
        x64::test_rr(&mut (&mut *code, alloc), true, rs, rs);
        let to_hi = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::S);
        x64::cvtsi2s(code, double, true, vd, rs);
        let to_done = x64::jmp_rel32(&mut (&mut *code, alloc));
        patch_here(code, to_hi)?;
        copy_gpr(code, true, R10, rs);
        x64::mov_rr(&mut (&mut *code, alloc), true, R11, R10);
        x64::shift_ri(code, true, 5, R10, 1); // x >> 1
        x64::alu_ri(&mut (&mut *code, alloc), false, 4, R11, 1);  // x & 1 (sticky)
        x64::alu_rr(&mut (&mut *code, alloc), true, 0x09, R10, R11);
        x64::cvtsi2s(code, double, true, vd, R10);
        x64::fp_bin(code, double, 0x58, vd, vd); // * 2.0
        patch_here(code, to_done)?;
    }
    Ok(())
}

/// R11 holds constants. The first XMM scratch may alias a dead input.
pub(crate) fn emit_fp_to_integer(
    code: &mut cap::Vec<u8>, double: bool, signed: bool, bits: u32, rd: XReg, vs: XReg,
    in_range: bool, scratch: [XReg; 2],
) -> Result<(), TierError> using alloc: Alloc<'_> {
    let [work, limit_reg] = scratch;
    let load_limit = |code: &mut cap::Vec<u8>, exponent: u32| {
        let limit = if double {
            u64::from(1023 + exponent) << 52
        } else {
            u64::from(127 + exponent) << 23
        };
        x64::mov_imm64(code, R11, limit);
        x64::mov_gpr_to_xmm(code, double, limit_reg, R11);
    };
    let high_done = if !signed && bits == 64 {
        // Split before CVTT so valid u64 inputs never trigger invalid conversion.
        // Subtraction is exact in [2^63, 2^64). Restore bit 63 after truncation.
        load_limit(code, 63);
        x64::ucomis(code, double, vs, limit_reg);
        let low = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::B);
        copy_fp(code, double, work, vs);
        x64::fp_bin(code, double, 0x5c, work, limit_reg);
        x64::cvtts2si(code, double, true, rd, work);
        x64::mov_imm64(code, R11, 1u64 << 63);
        x64::alu_rr(&mut (&mut *code, alloc), true, 0x09, rd, R11);
        if !in_range {
            x64::mov_imm64(code, R11, u64::MAX);
            x64::ucomis(code, double, work, limit_reg);
            x64::cmovcc(code, true, Cc::Ae, rd, R11);
        }
        let done = x64::jmp_rel32(&mut (&mut *code, alloc));
        patch_here(code, low)?;
        Some(done)
    } else {
        None
    };
    x64::cvtts2si(code, double, true, rd, vs);
    if !in_range {
        // CVTT returns i64::MIN on overflow of either sign. Clamp negative
        // overflow here and fix positive overflow with the upper bound below.
        if signed && bits < 64 {
            x64::mov_imm64(code, R11, u64::MAX << (bits - 1));
            x64::alu_rr(&mut (&mut *code, alloc), true, 0x39, rd, R11);
            x64::cmovcc(code, true, Cc::L, rd, R11);
        }
        x64::mov_imm64(code, R11, 0);
        if signed {
            x64::ucomis(code, double, vs, vs);
        } else {
            x64::mov_gpr_to_xmm(code, double, limit_reg, R11);
            x64::ucomis(code, double, vs, limit_reg);
        }
        // Unordered sets PF and CF. Unsigned destinations also clamp x <= 0.
        x64::cmovcc(code, true, if signed { Cc::P } else { Cc::Be }, rd, R11);
    }
    if let Some(done) = high_done {
        patch_here(code, done)?;
    } else if !in_range {
        let exponent = if signed { bits - 1 } else { bits };
        load_limit(code, exponent);
        x64::mov_imm64(code, R11, (1u64 << exponent) - 1);
        x64::ucomis(code, double, vs, limit_reg);
        x64::cmovcc(code, true, Cc::Ae, rd, R11);
    }
    X64EmitCtx::narrow_x64(code, rd, bits);
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "FP, call, and control-flow opcode emission in Phase 4")]
fn emit_x64_fp_call_ctrl_inst<'a>(
    ctx: &mut X64EmitCtx<'_, 'a>,
    mut code: ScratchVecGuard<'a, u8>,
    out: &mut Emitted<'a>,
    patches: &mut cap::Vec<Rel32Patch>,
    jt_patches: &mut cap::Vec<JumpTablePatch>,
    guard_patches: &mut cap::Vec<usize>,
    moves: &mut cap::Vec<(X64Loc, X64Loc)>,
    const_writes: &mut cap::Vec<(X64Loc, u64)>,
    remat: &mut cap::Vec<(XReg, u32)>,
    win64_byval_reg_leas: &mut cap::Vec<(XReg, i32)>,
    inst: usize,
    op: Op,
    fp_ty: Option<bool>,
    bits: u32,
    next_block: Option<usize>,
) -> Result<(ScratchVecGuard<'a, u8>, usize), TierError> using alloc: Alloc<'a> {
    let view = ctx.view;
    let ty = ty_at(view.tys, inst);
    let names = ctx.names;
    let call_mode = ctx.call_mode;
    let has_sse41 = ctx.has_sse41;
    let move_width = ctx.move_width;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let tail_calls = ctx.tail_calls;
    let const_u64 = ctx.const_u64;
    let fusion = ctx.fusion;
    let loc_of = ctx.loc_of;
    let loc = at_loc(loc_of, inst);
    let jump_unless_next = |buf: &mut cap::Vec<u8>, pending: &mut cap::Vec<Rel32Patch>, target_block: u32| {
        if next_block != Some(to_idx(target_block)) {
            pending.push(Rel32Patch { disp_at: x64::jmp_rel32(&mut (&mut *buf, alloc)), target_block });
        }
    };
    let require_fp = |what: &'static str| {
        fp_ty.ok_or(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what })
    };
    {
        {
            match op {
                Op::Icmp => {
                    let at = to_idx(at_u32(view.data, inst));
                    let cond = IntCond::from_word(at_u32(view.extra, at)).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "invalid x86-64 icmp cond",
                    })?;
                    let (a, bv) = (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    ctx.emit_cmp_x64(&mut code.0, cond, a, bv, ty_at(view.tys, to_idx(a)))?;
                    x64::setcc_zext(&mut code.0, cc_of(cond), rd);
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Fcmp => {
                    let at = to_idx(at_u32(view.data, inst));
                    let cond = FloatCond::from_word(at_u32(view.extra, at)).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "invalid x86-64 fcmp cond",
                    })?;
                    let (a, bv) = (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                    let double = is_fp_ty(ty_at(view.tys, to_idx(a))).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x86-64 fcmp",
                    })?;
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let va = ctx.load_xmm(&mut code.0, a, double, XMM14)?;
                    let vb = ctx.load_xmm(&mut code.0, bv, double, XMM15)?;
                    emit_scalar_fcmp(&mut code.0, double, cond, rd, va, vb);
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Select => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (t, f) = (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                    if let Some(double) = fp_ty {
                        let (vd, sp) = ctx.dst_xmm(inst)?;
                        let rc = ctx.load_gpr(&mut code.0, at_u32(view.extra, at), R10)?;
                        x64::test_rr(&mut (&mut code.0, alloc), false, rc, rc);
                        let vt = ctx.load_xmm(&mut code.0, t, double, XMM14)?;
                        let vf = ctx.load_xmm(&mut code.0, f, double, XMM15)?;
                        let to_false = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                        copy_fp(&mut code.0, double, vd, vt);
                        let to_done = x64::jmp_rel32(&mut (&mut code.0, alloc));
                        patch_here(code.as_mut_slice(), to_false)?;
                        copy_fp(&mut code.0, double, vd, vf);
                        patch_here(code.as_mut_slice(), to_done)?;
                        ctx.store_fp_spill(&mut code.0, double, vd, sp);
                    } else {
                        let (rd, sp) = ctx.dst_gpr(inst)?;
                        let cc = if let X64Fusion::CmpSelect { cond, a, b: bv, op_ty } = at_fusion(fusion, inst) {
                            ctx.emit_cmp_x64(&mut code.0, cond, a, bv, op_ty)?;
                            cc_of(cond)
                        } else {
                            let rc = ctx.load_gpr(&mut code.0, at_u32(view.extra, at), R10)?;
                            x64::test_rr(&mut (&mut code.0, alloc), false, rc, rc);
                            Cc::Ne
                        };
                        let rt = ctx.load_gpr(&mut code.0, t, R10)?;
                        let rf = ctx.load_gpr(&mut code.0, f, R11)?;
                        // `rd = if cc { rt } else { rf }` -> `mov rd, rf; cmovcc rd, rt`!
                        if rd == rt && rd != rf {
                            x64::cmovcc(&mut code.0, true, cc.invert(), rd, rf);
                        } else {
                            copy_gpr(&mut code.0, true, rd, rf);
                            x64::cmovcc(&mut code.0, true, cc, rd, rt);
                        }
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                    }
                }
                Op::Zext | Op::Trunc | Op::Sext => {
                    let src_v = at_u32(view.data, inst);
                    let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
                    if op == Op::Sext {
                        if src_bits == 32 {
                            x64::movsxd(&mut code.0, rd, rs);
                        } else if src_bits != 64 {
                            X64EmitCtx::extend_x64(&mut code.0, rd, rs, src_bits, true);
                        } else if rd != rs {
                            x64::mov_rr(&mut (&mut code.0, alloc), true, rd, rs);
                        }
                        if bits < 64 {
                            X64EmitCtx::narrow_x64(&mut code.0, rd, bits);
                        }
                    } else {
                        copy_gpr(&mut code.0, true, rd, rs);
                        X64EmitCtx::narrow_x64(&mut code.0, rd, bits.min(src_bits));
                    }
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Fpext | Op::Fptrunc => {
                    let double = op == Op::Fpext;
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let vs = ctx.load_xmm(&mut code.0, at_u32(view.data, inst), !double, XMM14)?;
                    if double {
                        x64::cvtss2sd(&mut code.0, vd, vs);
                    } else {
                        x64::cvtsd2ss(&mut code.0, vd, vs);
                    }
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::SitoFp | Op::UitoFp => {
                    let signed = op == Op::SitoFp;
                    let double = require_fp(if signed { "non-fp x64 sitofp" } else { "non-fp x64 uitofp" })?;
                    let src_v = at_u32(view.data, inst);
                    let src_ty = ty_at(view.tys, to_idx(src_v));
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    if is_i128_ty(src_ty) {
                        ctx.emit_i128_args(&mut code.0, moves, &[(src_v, RDI, RSI)])?;
                        let name = crate::lower_shared::i128_to_fp_name(signed, double);
                        ctx.emit_runtime_call(&mut code.0, out, name, ctx.record_continue);
                        copy_fp(&mut code.0, double, vd, 0);
                    } else {
                        let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
                        emit_int_to_fp(&mut code.0, double, signed, src_ty.bits(64), vd, rs)?;
                    }
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::FptoSi | Op::FptoUi => {
                    let src_v = at_u32(view.data, inst);
                    let double = is_fp_ty(ty_at(view.tys, to_idx(src_v))).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 fp-to-integer",
                    })?;
                    let (rd, sp) = ctx.dst_gpr(inst)?;
                    let vs = ctx.load_xmm(&mut code.0, src_v, double, XMM14)?;
                    let in_range = Flags(at_u8(view.flags, inst)).contains(Flags::IN_RANGE);
                    emit_fp_to_integer(
                        &mut code.0, double, op == Op::FptoSi, bits, rd, vs, in_range, [XMM14, XMM15],
                    )?;
                    ctx.store_gpr_spill(&mut code.0, rd, sp);
                }
                Op::Fneg | Op::Fabs | Op::Sqrt => {
                    let double = require_fp("non-fp x64 unary fp op")?;
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let vs = ctx.load_xmm(&mut code.0, at_u32(view.data, inst), double, XMM14)?;
                    if op == Op::Sqrt {
                        x64::sqrts(&mut code.0, double, vd, vs);
                    } else {
                        let sign = if double { 1u64 << 63 } else { 1u64 << 31 };
                        // XOR the sign bit to negate, AND the magnitude mask for abs.
                        let (mask, opcode) = if op == Op::Fneg { (sign, 0x57) } else { (sign - 1, 0x54) };
                        x64::mov_imm64(&mut code.0, R10, mask);
                        x64::mov_gpr_to_xmm(&mut code.0, double, XMM15, R10);
                        copy_fp(&mut code.0, double, vd, vs);
                        x64::fp_bitwise(&mut code.0, double, opcode, vd, XMM15);
                    }
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround => {
                    let double = require_fp("non-fp x64 round op")?;
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let vs = ctx.load_xmm(&mut code.0, at_u32(view.data, inst), double, XMM14)?;
                    emit_scalar_round(&mut code.0, op, double, has_sse41, vd, vs, [XMM14, XMM15])?;
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::Fcopysign => {
                    let double = require_fp("non-fp x64 fcopysign")?;
                    let at = to_idx(at_u32(view.data, inst));
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let vmag = ctx.load_xmm(&mut code.0, at_u32(view.extra, at), double, XMM14)?;
                    let vsgn = ctx.load_xmm(&mut code.0, at_u32(view.extra, at + 1), double, XMM15)?;
                    x64::mov_xmm_to_gpr(&mut code.0, double, R10, vmag);
                    x64::mov_xmm_to_gpr(&mut code.0, double, R11, vsgn);
                    let top_shift = if double { 63u8 } else { 31u8 };
                    x64::shift_ri(&mut code.0, double, 4, R10, 1);         // clear sign bit
                    x64::shift_ri(&mut code.0, double, 5, R10, 1);
                    x64::shift_ri(&mut code.0, double, 5, R11, top_shift); // isolate sign bit
                    x64::shift_ri(&mut code.0, double, 4, R11, top_shift);
                    x64::alu_rr(&mut (&mut code.0, alloc), double, 0x09, R10, R11);      // combine mag | sign
                    x64::mov_gpr_to_xmm(&mut code.0, double, vd, R10);
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum => {
                    let double = require_fp("non-fp x64 fmin/fmax")?;
                    let at = to_idx(at_u32(view.data, inst));
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let va = ctx.load_xmm(&mut code.0, at_u32(view.extra, at), double, XMM14)?;
                    let vb = ctx.load_xmm(&mut code.0, at_u32(view.extra, at + 1), double, XMM15)?;
                    emit_scalar_minmax(&mut code.0, op, double, vd, va, vb)?;
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Fma | Op::Fmuladd => {
                    let double = require_fp("non-fp x86-64 fp op")?;
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    let at = to_idx(at_u32(view.data, inst));
                    let fma_ops = ctx.fma_operands(op, inst, at);
                    if let Some((a_v, b_v, c_v)) = fma_ops {
                        let loc_a = at_loc(loc_of, to_idx(a_v));
                        let loc_b = at_loc(loc_of, to_idx(b_v));
                        let loc_c = at_loc(loc_of, to_idx(c_v));
                        let need_memory_operand = sp.is_some()
                            && !matches!(loc_a, X64Loc::Xmm(_)) && !matches!(loc_c, X64Loc::Xmm(_));
                        if let (X64Loc::XmmSpill(sb), true) = (loc_b, need_memory_operand) {
                            let vc = ctx.load_xmm(&mut code.0, c_v, double, XMM14)?;
                            copy_fp(&mut code.0, double, vd, vc);
                            let va = ctx.load_xmm(&mut code.0, a_v, double, XMM15)?;
                            x64::fma3_vfmadd231_mem(&mut code.0, double, false, vd, va, frame_reg, spill_off(spill_base, sb));
                        } else {
                            let va = ctx.load_xmm(&mut code.0, a_v, double, XMM14)?;
                            let vb = ctx.load_xmm(&mut code.0, b_v, double, XMM15)?;
                            let vc = if let X64Loc::Xmm(r) = loc_c {
                                r
                            } else {
                                let dst_c = if vd != va && vd != vb { vd } else if va != XMM14 && vb != XMM14 { XMM14 } else { XMM15 };
                                ctx.load_xmm(&mut code.0, c_v, double, dst_c)?
                            };
                            if vd == vc {
                                x64::fma3_vfmadd231(&mut code.0, double, false, vd, va, vb);
                            } else if vd == va {
                                x64::fma3_vfmadd213(&mut code.0, double, false, vd, vb, vc);
                            } else if vd == vb {
                                x64::fma3_vfmadd213(&mut code.0, double, false, vd, va, vc);
                            } else {
                                x64::movfp_rr(&mut code.0, double, vd, vc);
                                x64::fma3_vfmadd231(&mut code.0, double, false, vd, va, vb);
                            }
                        }
                    } else if op == Op::Fmuladd {
                        let va = ctx.load_xmm(&mut code.0, at_u32(view.extra, at), double, XMM14)?;
                        let vb = ctx.load_xmm(&mut code.0, at_u32(view.extra, at + 1), double, XMM15)?;
                        copy_fp(&mut code.0, double, XMM14, va);
                        x64::fp_bin(&mut code.0, double, 0x59, XMM14, vb);
                        let vc = ctx.load_xmm(&mut code.0, at_u32(view.extra, at + 2), double, XMM15)?;
                        x64::fp_bin(&mut code.0, double, 0x58, XMM14, vc);
                        copy_fp(&mut code.0, double, vd, XMM14);
                    } else {
                        let va = ctx.load_xmm(&mut code.0, at_u32(view.extra, at), double, XMM14)?;
                        let vb = ctx.load_xmm(&mut code.0, at_u32(view.extra, at + 1), double, XMM15)?;
                        let opc = x64_fp_bin_opcode(op, inst)?;
                        emit_scalar_fp_bin(&mut code.0, double, opc, vd, va, vb);
                    }
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::Frem => {
                    let double = require_fp("non-fp x86-64 frem")?;
                    let (a_v, b_v) = ctx.binary_args(inst);
                    let (vd, sp) = ctx.dst_xmm(inst)?;
                    moves.clear();
                    moves.push((X64Loc::Xmm(0), at_loc(loc_of, to_idx(a_v))));
                    moves.push((X64Loc::Xmm(1), at_loc(loc_of, to_idx(b_v))));
                    emit_x64_copies(&mut code.0, moves, frame_reg, spill_base, move_width)?;
                    let name = if double { "fmod" } else { "fmodf" };
                    ctx.emit_runtime_call(&mut code.0, out, name, ctx.record_continue);
                    copy_fp(&mut code.0, double, vd, 0);
                    ctx.store_fp_spill(&mut code.0, double, vd, sp);
                }
                Op::Bitcast => {
                    let src_v = at_u32(view.data, inst);
                    let src_fp = is_fp_ty(ty_at(view.tys, to_idx(src_v)));
                    match (src_fp, fp_ty) {
                        (Some(d), None) => {
                            let (rd, sp) = ctx.dst_gpr(inst)?;
                            let vs = ctx.load_xmm(&mut code.0, src_v, d, XMM14)?;
                            x64::mov_xmm_to_gpr(&mut code.0, d, rd, vs);
                            ctx.store_gpr_spill(&mut code.0, rd, sp);
                        }
                        (None, Some(d)) => {
                            let (vd, sp) = ctx.dst_xmm(inst)?;
                            let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
                            x64::mov_gpr_to_xmm(&mut code.0, d, vd, rs);
                            ctx.store_fp_spill(&mut code.0, d, vd, sp);
                        }
                        (Some(d), Some(_)) => {
                            let (vd, sp) = ctx.dst_xmm(inst)?;
                            let vs = ctx.load_xmm(&mut code.0, src_v, d, XMM14)?;
                            copy_fp(&mut code.0, d, vd, vs);
                            ctx.store_fp_spill(&mut code.0, d, vd, sp);
                        }
                        (None, None) => {
                            let (rd, sp) = ctx.dst_gpr(inst)?;
                            let rs = ctx.load_gpr(&mut code.0, src_v, R10)?;
                            copy_gpr(&mut code.0, true, rd, rs);
                            ctx.store_gpr_spill(&mut code.0, rd, sp);
                        }
                    }
                }
                Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect | Op::Invoke | Op::InvokeIndirect => {
                    let at = to_idx(at_u32(view.data, inst));
                    let sig_id = SigId(at_u32(view.extra, at + 1));
                    let call_sig = view.sig(sig_id);
                    let call_abi = X64Abi::admitted_call(call_sig.conv, inst)?;
                    let is_invoke = matches!(op, Op::Invoke | Op::InvokeIndirect);
                    let args_at = if is_invoke { at + 5 } else { at + 3 };
                    let argc = to_idx(at_u32(view.extra, args_at - 1));
                    let is_direct = matches!(op, Op::Call | Op::TailCall | Op::Invoke);
                    let is_explicit_tail = matches!(op, Op::TailCall | Op::TailCallIndirect);
                    let is_tail = !is_invoke && (is_explicit_tail || at_bool(&tail_calls, inst));
                    if let (true, Some(disp)) = (is_tail, ctx.stack_guard_disp) {
                        // R11 also carries an indirect tail target after argument moves.
                        guard_patches.push(stack_protect::emit_x86_64_epilogue_check(&mut (&mut code.0, alloc), disp, LINUX_X86_64_CANARY_OFFSET));
                    }
                    let direct_target = if is_direct {
                        let rec = view.reference(RefId(at_u32(view.extra, at)));
                        let first_target = out.targets.len();
                        let target = resolve_x64_func(names, rec.place, out, inst)?;
                        index_x64_outsides(&mut ctx.c_routines, out, first_target);
                        Some(target)
                    } else {
                        None
                    };
                    moves.clear();
                    const_writes.clear();
                    remat.clear();
                    if !is_direct {
                        let cv = at_u32(view.extra, at);
                        let target = at_loc(loc_of, to_idx(cv));
                        if target == X64Loc::None {
                            remat.push((R11, cv));
                        } else {
                            moves.push((X64Loc::Gpr(R11), target));
                        }
                    }
                    let out_stack_base = call_abi.shadow_bytes();
                    // LIR integers are zero-extended internally. Delay signed extensions
                    // until all parallel copies have consumed the original registers.
                    let mut sext_bits = [0u32; 16];
                    let (mut gk, mut fk, mut sb) = (0usize, 0usize, 0u32);
                    let mut win64_byval_cur = 0u64;
                    win64_byval_reg_leas.clear();
                    // First pass: copy `byval` aggregates and store stacked outgoing args before register moves!
                    for k in 0..argc {
                        let av = at_u32(view.extra, args_at + k);
                        let avi = to_idx(av);
                        let arg_ty = ty_at(view.tys, avi);
                        let synth = ParamRec { facts: 0, ty: arg_ty.0, ext: 0, kind: 0 };
                        let param_rec = call_sig.params.get(k).unwrap_or(&synth);
                        let sext = Ext::from_byte(param_rec.ext) == Some(Ext::Sext) && arg_ty.bits(64) < 64;
                        match next_x64_arg(&view, call_abi, k, param_rec, &mut gk, &mut fk, &mut sb) {
                            X64ArgLoc::Gpr(reg) => {
                                if sext {
                                    set_at(&mut sext_bits, to_idx(reg), arg_ty.bits(64));
                                }
                                let dst = X64Loc::Gpr(reg);
                                let src = at_loc(loc_of, avi);
                                if src == X64Loc::None {
                                    remat.push((reg, av));
                                } else {
                                    moves.push((dst, src));
                                }
                            }
                            X64ArgLoc::GprPair(r_lo, r_hi) => {
                                if !queue_x64_pair(moves, X64Loc::GprPair(r_lo, r_hi), at_loc(loc_of, avi)) {
                                    return Err(TierError::Refused { tier: TIER, inst: Some(av), what: "expected x64 i128 argument pair" });
                                }
                            }
                            X64ArgLoc::Xmm(reg) => {
                                moves.push((X64Loc::Xmm(reg), at_loc(loc_of, avi)));
                            }
                            X64ArgLoc::Stack(stack_off) => {
                                let off = out_stack_base.wrapping_add(i32_of(stack_off));
                                if arg_ty == Ty::F128 {
                                    let reg = ctx.load_vec(&mut code.0, av, XMM14)?;
                                    x64::movdqu_store(&mut (&mut code.0, alloc), reg, RSP, off);
                                } else if let Some(double) = is_fp_ty(arg_ty) {
                                    let vx = ctx.load_xmm(&mut code.0, av, double, XMM14)?;
                                    x64::store_fp_disp(&mut code.0, double, vx, RSP, off);
                                } else {
                                    let rx = ctx.load_gpr(&mut code.0, av, R10)?;
                                    if sext {
                                        X64EmitCtx::extend_x64(&mut code.0, R10, rx, arg_ty.bits(64), true);
                                        x64::store_disp(&mut (&mut code.0, alloc), 8, R10, RSP, off);
                                    } else {
                                        x64::store_disp(&mut (&mut code.0, alloc), 8, rx, RSP, off);
                                    }
                                }
                            }
                            X64ArgLoc::StackPair(stack_off) => {
                                let off = out_stack_base.wrapping_add(i32_of(stack_off));
                                let r_lo = ctx.load_pair_half(&mut code.0, av, false, R10, 0)?;
                                x64::store_disp(&mut (&mut code.0, alloc), 8, r_lo, RSP, off);
                                let r_hi = ctx.load_pair_half(&mut code.0, av, true, R10, 0)?;
                                x64::store_disp(&mut (&mut code.0, alloc), 8, r_hi, RSP, off.wrapping_add(8));
                            }
                            X64ArgLoc::SysVByval { stack_off, size } => {
                                let off = out_stack_base.wrapping_add(i32_of(stack_off));
                                let src_r = ctx.load_gpr(&mut code.0, av, R11)?;
                                X64EmitCtx::emit_byval_copy(&mut code.0, off, src_r, size)?;
                            }
                            X64ArgLoc::Win64ByvalGpr { reg, size, align } => {
                                let a = (1u64 << align.min(12)).max(16);
                                win64_byval_cur = align_u64(win64_byval_cur, a).ok_or(FRAME_OVERFLOW)?;
                                let copy_off = ctx.win64_byval_base.wrapping_add(i32_of(win64_byval_cur));
                                win64_byval_cur = win64_byval_cur.saturating_add(u64::from(size));
                                let src_r = ctx.load_gpr(&mut code.0, av, R11)?;
                                X64EmitCtx::emit_byval_copy(&mut code.0, copy_off, src_r, size)?;
                                win64_byval_reg_leas.push((reg, copy_off));
                            }
                            X64ArgLoc::Win64ByvalStack { stack_off, size, align } => {
                                let a = (1u64 << align.min(12)).max(16);
                                win64_byval_cur = align_u64(win64_byval_cur, a).ok_or(FRAME_OVERFLOW)?;
                                let copy_off = ctx.win64_byval_base.wrapping_add(i32_of(win64_byval_cur));
                                win64_byval_cur = win64_byval_cur.saturating_add(u64::from(size));
                                let src_r = ctx.load_gpr(&mut code.0, av, R11)?;
                                X64EmitCtx::emit_byval_copy(&mut code.0, copy_off, src_r, size)?;
                                let ptr_off = out_stack_base.wrapping_add(i32_of(stack_off));
                                x64::lea_base_disp(&mut (&mut code.0, alloc), true, R10, RSP, copy_off);
                                x64::store_disp(&mut (&mut code.0, alloc), 8, R10, RSP, ptr_off);
                            }
                        }
                    }
                    emit_x64_copies(&mut code.0, moves, frame_reg, spill_base, move_width)?;
                    for &(reg, v) in remat.as_slice() {
                        ctx.remat_gpr(&mut code.0, v, reg)?;
                    }
                    for &(reg, copy_off) in win64_byval_reg_leas.as_slice() {
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, reg, RSP, copy_off);
                    }
                    for &reg in call_abi.spec().arg_gprs {
                        let width = at_u32(&sext_bits, to_idx(reg));
                        if width != 0 {
                            X64EmitCtx::extend_x64(&mut code.0, reg, reg, width, true);
                        }
                    }
                    if call_abi == X64Abi::SysV64
                        && view.sigs.get(sig_id.index()).is_some_and(|s| s.bits & blaze_lir::func::SigRec::VARIADIC != 0)
                    {
                        // System V: `al` is an upper bound of the vector registers used.
                        x64::mov_imm64(&mut code.0, RAX, u64::from(u32_of(fk)));
                    }
                    if is_tail {
                        ctx.emit_epilogue(&mut code.0);
                        if let Some(target) = direct_target {
                            match call_mode {
                                CallMode::DirectBl => {
                                    let disp_at = u32_of(x64::jmp_rel32(&mut (&mut code.0, alloc)));
                                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                                }
                                CallMode::GotSlot => {
                                    let disp_at = u32_of(x64::jmp_rip_got(&mut (&mut code.0, alloc)));
                                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                                }
                            }
                        } else {
                            x64::jmp_r64(&mut (&mut code.0, alloc), R11);
                        }
                        return Ok((code, if is_explicit_tail { 1 } else { 2 }));
                    }
                    let call_start = u32_of(code.len());
                    if let Some(target) = direct_target {
                        // The call site below owns both invoke and ordinary rows.
                        ctx.emit_relocated_call(&mut code.0, out, target, false);
                    } else {
                        x64::call_r64(&mut (&mut code.0, alloc), R11);
                    }
                    let call_len = u32_of(code.len()) - call_start;
                    if is_invoke {
                        // The row lands on the unwind block, by its number until the blocks'
                        // offsets are known (`emit_x64_body` step 6).
                        let unwind_b = at_u32(view.extra, at + 3);
                        let action = landing_action(view.block_kind(Block(unwind_b)))?;
                        out.unwind.push(blaze_code::unwind::Row { start: call_start, len: call_len, landing: unwind_b, action });
                    } else if ctx.record_continue {
                        // In a function with landing pads, the personality reads a call no row
                        // covers as "terminate": an ordinary call unwinds on.
                        out.unwind.push(blaze_code::unwind::Row {
                            start: call_start,
                            len: call_len,
                            landing: 0,
                            action: blaze_code::unwind::Action::Continue,
                        });
                    }
                    if loc != X64Loc::None && ty != Ty::NONE {
                        // Capture CF before narrowing the value (AND destroys CF).
                        // Reuse the existing scalar/pair parallel-copy machinery.
                        let carry = Conv::from_byte(call_sig.conv) == Some(Conv::BlazeResult);
                        let branch = matches!(at_fusion(fusion, inst), X64Fusion::CarryBr);
                        if carry && !branch {
                            let tag = if call_sig.rets.len() == 1 { RAX } else { RDX };
                            x64::setcc_zext(&mut code.0, Cc::B, tag);
                        }
                        if ty == Ty::F128 {
                            let (reg, spill) = ctx.dst_vec(inst)?;
                            copy_xmm(&mut code.0, reg, 0);
                            ctx.store_vec_spill(&mut code.0, reg, spill);
                        } else if is_i128_ty(ty) {
                            ctx.store_i128_result(&mut code.0, moves, loc)?;
                        } else if classify_x64_pair(&view, ty).is_some() {
                            let &[a, b] = view.members(ty) else {
                                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "invalid x86-64 return pair" });
                            };
                            let (t0, t1) = (Ty(a), Ty(b));
                            let fp0 = is_fp_ty(t0);
                            let fp1 = is_fp_ty(t1);
                            match loc {
                                X64Loc::GprPair(d0, d1) => {
                                    if branch {
                                        copy_gpr(&mut code.0, true, d0, RAX);
                                    } else {
                                        ctx.store_i128_result(&mut code.0, moves, loc)?;
                                    }
                                    if t0.bits(64) < 64 {
                                        X64EmitCtx::narrow_x64(&mut code.0, d0, t0.bits(64));
                                    }
                                    if !carry && t1.bits(64) < 64 {
                                        X64EmitCtx::narrow_x64(&mut code.0, d1, t1.bits(64));
                                    }
                                }
                                X64Loc::XmmPair(d0, d1) => {
                                    moves.clear();
                                    moves.push((X64Loc::Xmm(d0), X64Loc::Xmm(0)));
                                    moves.push((X64Loc::Xmm(d1), X64Loc::Xmm(1)));
                                    emit_x64_copies(&mut code.0, moves, frame_reg, spill_base, move_width)?;
                                }
                                X64Loc::PairSpill(s0, s1) => {
                                    let (mut gr, mut fr) = (0usize, 0usize);
                                    for (mty, mfp, slot) in [(t0, fp0, s0), (t1, fp1, s1)] {
                                        if branch && gr == 1 {
                                            break;
                                        }
                                        if let Some(d) = mfp {
                                            let sr = if fr == 0 { 0u8 } else { 1u8 };
                                            fr += 1;
                                            x64::store_fp_disp(&mut code.0, d, sr, frame_reg, spill_off(spill_base, slot));
                                        } else {
                                            let sr = if gr == 0 { RAX } else { RDX };
                                            gr += 1;
                                            if !(carry && sr == RDX) && mty.bits(64) < 64 {
                                                X64EmitCtx::narrow_x64(&mut code.0, sr, mty.bits(64));
                                            }
                                            x64::store_disp(&mut (&mut code.0, alloc), 8, sr, frame_reg, spill_off(spill_base, slot));
                                        }
                                    }
                                }
                                X64Loc::None | X64Loc::Gpr(_) | X64Loc::Xmm(_) | X64Loc::GprSpill(_) | X64Loc::XmmSpill(_)
                                | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_)
                                | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) => {}
                            }
                        } else if let Some(double) = fp_ty {
                            if let X64Loc::Xmm(d) = loc {
                                copy_fp(&mut code.0, double, d, 0);
                            } else if let X64Loc::XmmSpill(s) = loc {
                                x64::store_fp_disp(&mut code.0, double, 0, frame_reg, spill_off(spill_base, s));
                            }
                        } else {
                            if let X64Loc::Gpr(d) = loc {
                                copy_gpr(&mut code.0, true, d, RAX);
                                if !carry && bits < 64 {
                                    X64EmitCtx::narrow_x64(&mut code.0, d, bits);
                                }
                            } else if let X64Loc::GprSpill(s) = loc {
                                if !carry && bits < 64 {
                                    X64EmitCtx::narrow_x64(&mut code.0, RAX, bits);
                                }
                                x64::store_disp(&mut (&mut code.0, alloc), 8, RAX, frame_reg, spill_off(spill_base, s));
                            }
                        }
                    }
                    if is_invoke {
                        let normal = at_u32(view.extra, at + 2);
                        jump_unless_next(&mut code.0, patches, normal);
                    }
                }
                Op::Resume => {
                    // `_Unwind_Resume(exception)`: it does not return. Its call is a row of its
                    // own, as the unwinder looks the call up.
                    let exc = ctx.load_gpr(&mut code.0, at_u32(view.data, inst), R10)?;
                    let [first, ..] = ctx.func_abi.c_routine_arg_gprs();
                    copy_gpr(&mut code.0, true, first, exc);
                    ctx.emit_runtime_call(&mut code.0, out, "_Unwind_Resume", true);
                    x64::ud2(&mut (&mut code.0, alloc));
                }
                Op::Jump => {
                    let at = to_idx(at_u32(view.data, inst));
                    let tb = at_u32(view.extra, at);
                    let argc = to_idx(at_u32(view.extra, at + 1));
                    ctx.emit_edge_x64(&mut code.0, moves, const_writes, tb, at + 2, argc)?;
                    jump_unless_next(&mut code.0, patches, tb);
                }
                Op::Br => {
                    let at = to_idx(at_u32(view.data, inst));
                    let cv = at_u32(view.extra, at);
                    let then_b = at_u32(view.extra, at + 1);
                    let then_argc = to_idx(at_u32(view.extra, at + 2));
                    let else_at = at + 3 + then_argc;
                    let else_b = at_u32(view.extra, else_at);
                    let else_argc = to_idx(at_u32(view.extra, else_at + 1));
                    let cc = match at_fusion(fusion, inst) {
                        X64Fusion::CarryBr => Cc::B,
                        X64Fusion::CmpBr { cond, a, b: bv, op_ty } => {
                            ctx.emit_cmp_x64(&mut code.0, cond, a, bv, op_ty)?;
                            cc_of(cond)
                        }
                        X64Fusion::TestImmBr { val, mask_imm, w64, on_nonzero, .. } => {
                            let rv = ctx.load_gpr(&mut code.0, val, R10)?;
                            let imm = trunc_u32(at_opt(const_u64, to_idx(mask_imm)).ok_or(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "missing test imm32 mask",
                            })?);
                            x64::test_ri(&mut code.0, w64, rv, imm);
                            if on_nonzero { Cc::Ne } else { Cc::E }
                        }
                        X64Fusion::None | X64Fusion::Unreachable { .. } | X64Fusion::LeaAddScale { .. }
                        | X64Fusion::MemRspOff { .. } | X64Fusion::MemBaseOff { .. } | X64Fusion::MemSib { .. }
                        | X64Fusion::CmpSelect { .. } | X64Fusion::Fma { .. } => {
                            let rc = ctx.load_gpr(&mut code.0, cv, R10)?;
                            x64::test_rr(&mut (&mut code.0, alloc), false, rc, rc);
                            Cc::Ne
                        }
                    };
                    // Branch directly to a copy-free edge. Only the fallthrough executes copies.
                    // With two copy-free edges, keep the original condition for identical targets.
                    let then_falls_through = next_block == Some(to_idx(then_b)) && then_b != else_b;
                    if else_argc == 0 && (then_argc != 0 || then_falls_through) {
                        let disp_at = x64::jcc_rel32(&mut (&mut code.0, alloc), cc.invert());
                        patches.push(Rel32Patch { disp_at, target_block: else_b });
                        if then_argc != 0 {
                            ctx.emit_edge_x64(&mut code.0, moves, const_writes, then_b, at + 3, then_argc)?;
                        }
                        jump_unless_next(&mut code.0, patches, then_b);
                    } else if then_argc == 0 {
                        let disp_at = x64::jcc_rel32(&mut (&mut code.0, alloc), cc);
                        patches.push(Rel32Patch { disp_at, target_block: then_b });
                        if else_argc != 0 {
                            ctx.emit_edge_x64(&mut code.0, moves, const_writes, else_b, else_at + 2, else_argc)?;
                        }
                        jump_unless_next(&mut code.0, patches, else_b);
                    } else {
                        let skip_then = x64::jcc_rel32(&mut (&mut code.0, alloc), cc.invert());
                        ctx.emit_edge_x64(&mut code.0, moves, const_writes, then_b, at + 3, then_argc)?;
                        let jmp_t = x64::jmp_rel32(&mut (&mut code.0, alloc));
                        patches.push(Rel32Patch { disp_at: jmp_t, target_block: then_b });
                        let else_start = code.len();
                        patch_x64_delta(code.as_mut_slice(), skip_then, skip_then + 4, else_start)?;
                        ctx.emit_edge_x64(&mut code.0, moves, const_writes, else_b, else_at + 2, else_argc)?;
                        jump_unless_next(&mut code.0, patches, else_b);
                    }
                }
                Op::Switch => {
                    let at = to_idx(at_u32(view.data, inst));
                    let scrutinee = at_u32(view.extra, at);
                    let default_block = at_u32(view.extra, at + 1);
                    let default_argc = to_idx(at_u32(view.extra, at + 2));
                    let cases_at = at + 3 + default_argc;
                    let num_cases = to_idx(at_u32(view.extra, cases_at));
                    let scrut_ty = ty_at(view.tys, to_idx(scrutinee));
                    let scrut_bits = scrut_ty.bits(64);
                    let width_words = to_idx(scrut_ty.const_words());
                    let wide = is_i128_ty(scrut_ty);

                    let dense = if !wide {
                        dense_switch_plan(&view, inst)
                    } else {
                        None
                    };
                    if let Some((min_v, span)) = dense {
                        // Dense O(1) PIC jump table:
                        //   r10 = scrutinee - min_v
                        //   cmp r10, span - 1; ja default
                        //   lea r11, [rip + table]
                        //   movsxd r10, dword ptr [r11 + r10*4]
                        //   add r10, r11
                        //   jmp r10
                        let rscrut = ctx.load_gpr(&mut code.0, scrutinee, R10)?;
                        copy_gpr(&mut code.0, true, R10, rscrut);
                        if scrut_bits < 64 {
                            X64EmitCtx::narrow_x64(&mut code.0, R10, scrut_bits);
                        }
                        if min_v != 0 {
                            if let Ok(imm) = i32::try_from(min_v.cast_signed()) {
                                x64::alu_ri(&mut (&mut code.0, alloc), true, 5, R10, imm);
                            } else {
                                x64::mov_imm64(&mut code.0, R11, min_v);
                                x64::alu_rr(&mut (&mut code.0, alloc), true, 0x29, R10, R11);
                            }
                        }
                        x64::alu_ri(&mut (&mut code.0, alloc), true, 7, R10, i32_of(span - 1));
                        let ja_default = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::A);
                        let lea_disp = x64::lea_rip_rel(&mut code.0, R11);
                        x64::movsxd_sib(&mut code.0, R10, R11, R10, 2);
                        x64::alu_rr(&mut (&mut code.0, alloc), true, 0x01, R10, R11);
                        x64::jmp_r64(&mut (&mut code.0, alloc), R10);

                        let default_stub_off = if default_argc > 0 {
                            let stub = code.len();
                            patch_rel32(code.as_mut_slice(), ja_default, stub)?;
                            ctx.emit_edge_x64(&mut code.0, moves, const_writes, default_block, at + 3, default_argc)?;
                            let dj = x64::jmp_rel32(&mut (&mut code.0, alloc));
                            patches.push(Rel32Patch { disp_at: dj, target_block: default_block });
                            Some(stub)
                        } else {
                            patches.push(Rel32Patch { disp_at: ja_default, target_block: default_block });
                            None
                        };

                        let table_base = code.len();
                        patch_x64_delta(code.as_mut_slice(), lea_disp, lea_disp + 4, table_base)?;
                        let mut targets = scratch_vec(cap::Vec::from_elem(default_block, span));
                        let mut is_default_slot = scratch_vec(cap::Vec::new());
                        if default_stub_off.is_some() {
                            is_default_slot.0.resize(span, true);
                        }
                        jt_patches.reserve(span);
                        let mut pos = cases_at + 1;
                        for _ in 0..num_cases {
                            let mut case_val = 0u64;
                            for w in (0..width_words).rev() {
                                case_val = (case_val << 32) | u64::from(at_u32(view.extra, pos + w));
                            }
                            pos += width_words;
                            let case_block = at_u32(view.extra, pos);
                            let case_argc = to_idx(at_u32(view.extra, pos + 1));
                            pos += 2 + case_argc;
                            let slot = to_idx(case_val - min_v);
                            set_at(targets.as_mut_slice(), slot, case_block);
                            if default_stub_off.is_some() {
                                set_at(is_default_slot.as_mut_slice(), slot, false);
                            }
                        }
                        for slot in 0..span {
                            let entry_at = code.len();
                            code.0.extend_from_slice(&0i32.to_le_bytes());
                            // Inline stubs already have a final offset. Only block starts need fixups.
                            if let Some(stub) = default_stub_off.filter(|_| at_bool(is_default_slot.as_slice(), slot)) {
                                patch_x64_delta(code.as_mut_slice(), entry_at, table_base, stub)?;
                            } else {
                                jt_patches.push(JumpTablePatch {
                                    entry_at,
                                    table_base,
                                    target_block: at_u32(targets.as_slice(), slot),
                                });
                            }
                        }
                    } else {
                        // Sparse switch: linear compare-and-branch chain.
                        let w64 = wide || scrut_bits == 64;
                        let cmp_word = |buf: &mut cap::Vec<u8>, reg: XReg, value: u64| {
                            if value == 0 {
                                x64::test_rr(&mut (&mut *buf, alloc), w64, reg, reg);
                            } else if let Ok(imm) = i32::try_from(value.cast_signed()) {
                                x64::alu_ri(&mut (&mut *buf, alloc), w64, 7, reg, imm);
                            } else {
                                x64::mov_imm64(buf, R11, value);
                                x64::alu_rr(&mut (&mut *buf, alloc), w64, 0x39, reg, R11);
                            }
                        };
                        let mut pos = cases_at + 1;
                        for _ in 0..num_cases {
                            let mut case_val = 0u64;
                            for w in (0..width_words.min(2)).rev() {
                                case_val =
                                    (case_val << 32) | u64::from(at_u32(view.extra, pos + w));
                            }
                            let high = wide.then(|| {
                                u64::from(at_u32(view.extra, pos + 2))
                                    | (u64::from(at_u32(view.extra, pos + 3)) << 32)
                            });
                            pos += width_words;
                            let case_block = at_u32(view.extra, pos);
                            let case_argc = to_idx(at_u32(view.extra, pos + 1));
                            let case_args_start = pos + 2;
                            pos += 2 + case_argc;

                            let low_mismatch = if let Some(high) = high {
                                // Read one half at a time so R11 stays available for the case constant.
                                let lo = ctx.load_pair_half(&mut code.0, scrutinee, false, R10, 0)?;
                                cmp_word(&mut code.0, lo, case_val);
                                let skip = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                                let hi = ctx.load_pair_half(&mut code.0, scrutinee, true, R10, 0)?;
                                cmp_word(&mut code.0, hi, high);
                                Some(skip)
                            } else {
                                let rscrut = ctx.load_gpr(&mut code.0, scrutinee, R10)?;
                                cmp_word(&mut code.0, rscrut, case_val);
                                None
                            };
                            if case_argc == 0 {
                                let d = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::E);
                                patches.push(Rel32Patch { disp_at: d, target_block: case_block });
                            } else {
                                let skip = x64::jcc_rel32(&mut (&mut code.0, alloc), Cc::Ne);
                                ctx.emit_edge_x64(&mut code.0, moves, const_writes, case_block, case_args_start, case_argc)?;
                                let d = x64::jmp_rel32(&mut (&mut code.0, alloc));
                                patches.push(Rel32Patch { disp_at: d, target_block: case_block });
                                let next_case = code.len();
                                patch_x64_delta(code.as_mut_slice(), skip, skip + 4, next_case)?;
                            }
                            if let Some(skip) = low_mismatch {
                                let next_case = code.len();
                                patch_x64_delta(code.as_mut_slice(), skip, skip + 4, next_case)?;
                            }
                        }
                        ctx.emit_edge_x64(&mut code.0, moves, const_writes, default_block, at + 3, default_argc)?;
                        jump_unless_next(&mut code.0, patches, default_block);
                    }
                }
                Op::Return => {
                    let at = to_idx(at_u32(view.data, inst));
                    let retc = to_idx(at_u32(view.extra, at));
                    let sig = view.sig(SigId(view.head.sig));
                    let constant_tag = if ctx.entry_carry {
                        at_opt(const_u64, to_idx(at_u32(view.extra, at + retc)))
                    } else {
                        None
                    };
                    if retc == 0 {
                        // SysV64 and Win64 both require returning the hidden `sret` pointer in `RAX`!
                        if let Some(sp_inst) = ctx.sret_param {
                            let loc = at_loc(loc_of, sp_inst);
                            if let X64Loc::Gpr(s) = loc {
                                copy_gpr(&mut code.0, true, RAX, s);
                            } else if let X64Loc::GprSpill(s) = loc {
                                x64::load_disp(&mut (&mut code.0, alloc), 8, RAX, frame_reg, spill_off(spill_base, s));
                            }
                        }
                    } else if retc == 2 {
                        moves.clear();
                        remat.clear();
                        let (mut gr, mut fr) = (0usize, 0usize);
                        let register_count = if constant_tag.is_some() { 1 } else { 2 };
                        for ridx in 0..register_count {
                            let rv = at_u32(view.extra, at + 1 + ridx);
                            let rvi = to_idx(rv);
                            let rty = ty_at(view.tys, rvi);
                            let src = at_loc(loc_of, rvi);
                            if is_fp_ty(rty).is_some() {
                                let dst = X64Loc::Xmm(if fr == 0 { 0 } else { 1 });
                                fr += 1;
                                moves.push((dst, src));
                            } else {
                                let reg = if gr == 0 { RAX } else { RDX };
                                gr += 1;
                                if src == X64Loc::None {
                                    remat.push((reg, rv));
                                } else {
                                    moves.push((X64Loc::Gpr(reg), src));
                                }
                            }
                        }
                        emit_x64_copies(&mut code.0, moves, frame_reg, spill_base, move_width)?;
                        for &(reg, v) in remat.as_slice() {
                            ctx.remat_gpr(&mut code.0, v, reg)?;
                        }
                    } else if retc == 1 && constant_tag.is_none() {
                        let rv = at_u32(view.extra, at + 1);
                        let rvi = to_idx(rv);
                        let rty = ty_at(view.tys, rvi);
                        if rty == Ty::F128 {
                            let reg = ctx.load_vec(&mut code.0, rv, 0)?;
                            copy_xmm(&mut code.0, 0, reg);
                        } else if is_i128_ty(rty) {
                            moves.clear();
                            if !queue_x64_pair(moves, X64Loc::GprPair(RAX, RDX), at_loc(loc_of, rvi)) {
                                return Err(TierError::Refused { tier: TIER, inst: Some(rv), what: "expected x64 i128 return pair" });
                            }
                            emit_x64_copies(&mut code.0, moves, frame_reg, spill_base, move_width)?;
                        } else if let Some(double) = is_fp_ty(rty) {
                            let loc = at_loc(loc_of, rvi);
                            if let X64Loc::Xmm(s) = loc {
                                copy_fp(&mut code.0, double, 0, s);
                            } else if let X64Loc::XmmSpill(s) = loc {
                                x64::load_fp_disp(&mut code.0, double, 0, frame_reg, spill_off(spill_base, s));
                            }
                        } else {
                            match at_loc(loc_of, rvi) {
                                X64Loc::Gpr(s) => copy_gpr(&mut code.0, true, RAX, s),
                                X64Loc::GprSpill(s) => x64::load_disp(&mut (&mut code.0, alloc), 8, RAX, frame_reg, spill_off(spill_base, s)),
                                X64Loc::None => ctx.remat_gpr(&mut code.0, rv, RAX)?,
                                X64Loc::Xmm(_) | X64Loc::XmmSpill(_)
                                | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_)
                                | X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..)
                                | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) => {}
                            }
                        }
                    }
                    // Mixed returns count integer and SSE registers independently.
                    let mut reg = RAX;
                    for p in sig.rets {
                        let ty = Ty(p.ty);
                        if ty.is_int() {
                            if Ext::from_byte(p.ext) == Some(Ext::Sext) && ty.bits(64) < 64 {
                                X64EmitCtx::extend_x64(&mut code.0, reg, reg, ty.bits(64), true);
                            }
                            reg = RDX;
                        } else if ty.is_ptr() {
                            reg = RDX;
                        }
                    }
                    if let Some(disp) = ctx.stack_guard_disp {
                        guard_patches.push(stack_protect::emit_x86_64_epilogue_check(&mut (&mut code.0, alloc), disp, LINUX_X86_64_CANARY_OFFSET));
                    }
                    ctx.emit_epilogue(&mut code.0);
                    // Stack checks and ADD RSP overwrite CF. Publish it last,
                    // directly from the low bit for a dynamic i1.
                    if let Some(tag) = constant_tag {
                        code.0.push(if tag == 0 { 0xf8 } else { 0xf9 }); // clc / stc
                    } else if ctx.entry_carry {
                        let tag = if retc == 1 { RAX } else { RDX };
                        x64::shift_ri(&mut code.0, false, 5, tag, 1);
                    }
                    x64::ret(&mut (&mut code.0, alloc));
                }
                Op::TargetIntrinsic => {
                    let at = to_idx(at_u32(view.data, inst));
                    let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
                    if name == b"blaze.prefetch.r1" {
                        let ptr_v = at_u32(view.extra, at + 2);
                        let rptr = ctx.load_gpr(&mut code.0, ptr_v, R10)?;
                        x64::prefetcht0(&mut code.0, rptr, 0);
                    } else if name == b"blaze.va_start_sysv64" {
                        let va = ctx.va_start.as_ref().ok_or(TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "`blaze.va_start_sysv64` outside a SysV64 C-variadic definition",
                        })?;
                        let dst = ctx.load_gpr(&mut code.0, at_u32(view.extra, at + 2), R10)?;
                        // Little-endian adjacent u32 cursors form the first eightbyte.
                        x64::mov_imm64(&mut code.0, R11, u64::from(va.gp_offset) | (u64::from(va.fp_offset) << 32));
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R11, dst, 0);
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, R11, RBP, va.overflow_rbp);
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R11, dst, 8);
                        x64::lea_base_disp(&mut (&mut code.0, alloc), true, R11, RBP, va.save_rbp);
                        x64::store_disp(&mut (&mut code.0, alloc), 8, R11, dst, 16);
                    } else if name == b"llvm.x86.sse2.pause" {
                        code.0.extend_from_slice(&[0xF3, 0x90]);
                    } else if name == b"llvm.x86.xgetbv" {
                        let (rd, sp) = ctx.dst_gpr(inst)?;
                        let xcr_v = at_u32(view.extra, at + 2);
                        // XCR0 is feature detection. ECX=1 can observe the live
                        // XINUSE bitmap, including state modified by earlier code.
                        if at_opt(const_u64, to_idx(xcr_v)) != Some(0) {
                            ctx.asm_effects.read_xstate();
                        }
                        let rxcr = ctx.load_gpr(&mut code.0, xcr_v, R10)?;
                        copy_gpr(&mut code.0, false, R10, rxcr);
                        x64::push_r64(&mut (&mut code.0, alloc), RAX);
                        x64::push_r64(&mut (&mut code.0, alloc), RCX);
                        x64::push_r64(&mut (&mut code.0, alloc), RDX);
                        x64::mov_rr(&mut (&mut code.0, alloc), false, RCX, R10);
                        // `xgetbv`: reads XCR[ECX] into EDX:EAX.
                        code.0.extend_from_slice(&[0x0F, 0x01, 0xD0]);
                        x64::shift_ri(&mut code.0, true, 4, RDX, 32);
                        x64::mov_rr(&mut (&mut code.0, alloc), false, R10, RAX);
                        x64::alu_rr(&mut (&mut code.0, alloc), true, 0x09, R10, RDX);
                        x64::pop_r64(&mut (&mut code.0, alloc), RDX);
                        x64::pop_r64(&mut (&mut code.0, alloc), RCX);
                        x64::pop_r64(&mut (&mut code.0, alloc), RAX);
                        copy_gpr(&mut code.0, true, rd, R10);
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                    } else if let Some(width) = match name {
                        b"llvm.x86.sse42.crc32.32.8" => Some(x64::OperandWidth::B8),
                        b"llvm.x86.sse42.crc32.32.16" => Some(x64::OperandWidth::B16),
                        b"llvm.x86.sse42.crc32.32.32" => Some(x64::OperandWidth::B32),
                        b"llvm.x86.sse42.crc32.64.64" => Some(x64::OperandWidth::B64),
                        _ => None,
                    } {
                        let is64 = matches!(width, x64::OperandWidth::B64);
                        let (rd, sp) = ctx.dst_gpr(inst)?;
                        let crc_v = at_u32(view.extra, at + 2);
                        let data_v = at_u32(view.extra, at + 3);
                        let rcrc = ctx.load_gpr(&mut code.0, crc_v, R10)?;
                        let rdata = ctx.load_gpr(&mut code.0, data_v, R11)?;
                        copy_gpr(&mut code.0, is64, R10, rcrc);
                        x64::crc32_rr(&mut code.0, width, R10, rdata);
                        copy_gpr(&mut code.0, is64, rd, R10);
                        ctx.store_gpr_spill(&mut code.0, rd, sp);
                    } else {
                        return Err(TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "unsupported x86-64 target_intrinsic",
                        });
                    }
                }
                Op::Trap | Op::Unreachable => {
                    if let X64Fusion::Unreachable { ordinal } = at_fusion(fusion, inst) {
                        emit_x64_intrinsic_trap(&mut code.0, out, Some(ordinal))?;
                    } else {
                        x64::ud2(&mut (&mut code.0, alloc));
                    }
                }
                Op::AsmBr | Op::Suspend | Op::Cancelled | Op::GpuDiscard | Op::Asm | Op::TlsAddr | Op::Load | Op::Store
                | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore
                | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::MaskedLoad | Op::MaskedStore | Op::Gather
                | Op::Scatter | Op::GpuBarrier | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::DynAlloca
                | Op::StackRestore | Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide
                | Op::Vconst | Op::Null | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::And
                | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
                | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin
                | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
                | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt
                | Op::Bswap | Op::Bitrev | Op::Freeze
                | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr
                | Op::FuncAddr | Op::DataAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Splat
                | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul
                | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
                | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
                | Op::ReduceFmax | Op::Bitmask | Op::Project | Op::FrameAddress | Op::ReturnAddress
                | Op::StackPointer | Op::AddrSpaceCast | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv
                | Op::TexSample | Op::RayQuery | Op::StackSave => return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: op.name() }),
            }
        }
    }
    Ok((code, 1))
}

#[cfg(test)]
mod tests {
    use crate::opt::tests::{must_ok, must_ok_msg, must_some, must_some_msg};
    use blaze_code::record::Symbol;
    use blaze_lir::{
        AtomicRmw, Flags, Op, Ordering, Scalar, Ty,
        builder::{Builder, Facts, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, ParamKind, RefKind, SlotKind},
    };
    use blaze_own::{Alloc, cap};
    use blaze_tier::{Machine, Named, Names, Outside, RoutinePlaces};
    use crate::scratch_vec;

    use super::{CallMode, emit_opt_x64_with_stats};

    fn emit_opt_x64<'a>(
        view: blaze_lir::View<'_>,
        names: &dyn Names,
        call_mode: CallMode,
        features: u64,
        alloc: Alloc<'a>,
    ) -> Result<blaze_tier::Emitted<'a>, blaze_tier::TierError> {
        super::emit_opt_x64(view, names, call_mode, features, false, alloc)
    }

    struct OneCName(&'static str);

    impl Names for OneCName {
        fn name(&self, _of: Outside) -> Option<Named<'_>> {
            Some(Named::C(self.0))
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    pub(super) struct NoNames;

    impl Names for NoNames {
        fn name(&self, _of: Outside) -> Option<Named<'_>> {
            None
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn x64_support_covers_the_legal_opcode_vocabulary() {
        use blaze_lir::{ALL_OPS, LegalOp};
        for &op in ALL_OPS {
            let (support, effect) = super::x64_op_properties(op);
            let rejected = matches!(op.legal_op(), LegalOp::NonCpu(_) | LegalOp::AsmBr
                | LegalOp::Vconst | LegalOp::Swizzle | LegalOp::ReduceMul | LegalOp::ReduceFmul
                | LegalOp::ReduceFmin | LegalOp::ReduceFmax | LegalOp::FrameAddress
                | LegalOp::ReturnAddress | LegalOp::StackPointer);
            assert_eq!(support == super::X64Support::Unsupported, rejected, "{op:?}");
            if matches!(op.legal_op(), LegalOp::Conversion(_)) {
                assert!(!effect, "{op:?}");
            }
        }
    }

    #[test]
    fn packed_conversions_encode_mandatory_prefix_before_rex() {
        use super::X64VecConvKind as Kind;
        let alloc = test_alloc();
        with alloc = alloc {
            let mut code = scratch_vec(cap::Vec::new());
            for kind in [Kind::DqToPs, Kind::PsToDq, Kind::PsToPd, Kind::PdToPs, Kind::DqToPd] {
                super::emit_packed_conversion(&mut code.0, kind, super::XMM14, super::XMM15);
            }
            assert_eq!(code.as_slice(), &[
                0x45, 0x0f, 0x5b, 0xf7,
                0xf3, 0x45, 0x0f, 0x5b, 0xf7,
                0x45, 0x0f, 0x5a, 0xf7,
                0x66, 0x45, 0x0f, 0x5a, 0xf7,
                0xf3, 0x45, 0x0f, 0xe6, 0xf7,
            ]);
        }
    }

    #[test]
    fn spill_pool_uses_the_victim_definition_and_inclusive_ends() {
        let mut pool = super::SpillSlotPool::<1>::new(test_alloc());
        let mut count = 0u32;
        assert_eq!(pool.claim(&mut count, 0, 12), 0);
        assert_eq!(pool.claim(&mut count, 1, 8), 1);
        assert_eq!(pool.claim(&mut count, 2, 7), 2);
        assert_eq!(pool.claim(&mut count, 13, 20), 0);
        // At instruction 13 we evict a victim defined at 8. Slot 1 is
        // already free at 13, but was still live at the victim's definition.
        assert_eq!(pool.claim(&mut count, 8, 15), 2);
        assert_eq!(pool.claim(&mut count, 9, 16), 1);
        assert_eq!(pool.claim(&mut count, 21, 22), 0);
        assert_eq!(count, 3);
    }

    #[test]
    fn spill_pools_keep_vector_blocks_disjoint_from_reserved_ranges() {
        let alloc = test_alloc();
        let mut scalar = super::SpillSlotPool::<1>::new(alloc);
        let mut v128 = super::SpillSlotPool::<2>::new(alloc);
        let mut v256 = super::SpillSlotPool::<4>::new(alloc);
        let mut v512 = super::SpillSlotPool::<8>::new(alloc);
        let mut count = 0u32;
        assert_eq!(v128.claim(&mut count, 0, 4), 0);
        count += 3; // WideOvfSpill
        assert_eq!(v256.claim(&mut count, 1, 4), 5);
        count += 5; // asm outputs
        assert_eq!(v512.claim(&mut count, 2, 4), 14);
        assert_eq!(scalar.claim(&mut count, 3, 4), 22);
        assert_eq!(v128.claim(&mut count, 4, 6), 23);
        assert_eq!(v512.claim(&mut count, 5, 8), 14);
        assert_eq!(v256.claim(&mut count, 5, 8), 5);
        assert_eq!(v128.claim(&mut count, 5, 8), 0);
        assert_eq!(scalar.claim(&mut count, 5, 8), 22);
        assert_eq!(count, 25);
    }

    #[test]
    fn spill_pool_reuses_leftmost_slots_across_tree_boundaries() {
        let mut pool = super::SpillSlotPool::<1>::new(test_alloc());
        let mut count = 0u32;
        for i in 0..600usize {
            assert_eq!(pool.claim(&mut count, i, 800 + i % 2), super::u32_of(i));
        }
        for parity in 0..2usize {
            for i in (parity..600).step_by(2) {
                assert_eq!(pool.claim(&mut count, 801 + parity, 900), super::u32_of(i));
            }
        }
        assert_eq!(count, 600);
        assert_eq!(pool.trees.len(), 10);
    }

    #[test]
    fn runtime_calls_share_first_strong_target_across_producers() {
        use super::{index_x64_outsides, resolve_x64_c_routine};
        let alloc = test_alloc();
        let mut out = blaze_tier::Emitted::new_in(alloc);
        let mut targets = super::CRoutineTargets::new_in(alloc);
        out.weak_outside("memcpy");
        let original = out.outside("memmove");
        out.outside("memmove");
        index_x64_outsides(&mut targets, &out, 0);
        for _ in 0..512 {
            assert_eq!(resolve_x64_c_routine("memmove", &mut out, &mut targets), original);
            assert_eq!(resolve_x64_c_routine("memcpy", &mut out, &mut targets), 3);
            assert_eq!(resolve_x64_c_routine("__udivti3", &mut out, &mut targets), 4);
        }
        assert_eq!(targets.len(), 3);
        assert_eq!(out.targets.len(), 5);
        assert_eq!(out.targets[3].space, blaze_code::record::Space::Outside);
    }

    #[test]
    fn parallel_copy_drains_fanout_before_disjoint_cycles() {
        let alloc = test_alloc();
        with alloc = alloc {
            use super::X64Loc::GprSpill;
            let mut code = scratch_vec(cap::Vec::with_capacity(22));
            let mut moves = scratch_vec(cap::Vec::with_capacity(21));
            let mut values = [0u32; 22];
            for n in 0..20u32 {
                values[super::to_idx(n)] = n;
                let src = if n < 4 { n ^ 1 } else { 0 };
                moves.0.push((GprSpill(n), GprSpill(src)));
            }
            moves.0.push((GprSpill(21), GprSpill(21)));
            let slot = |loc: super::X64Loc| {
                if let GprSpill(s) = loc {
                    return s;
                }
                assert_eq!(loc, super::X64Loc::Gpr(super::R10));
                20u32
            };
            must_ok_msg(super::emit_parallel_x64(&mut code.0, &mut moves.0, |buffer, dst, src| {
                let (d, s) = (slot(dst), slot(src));
                buffer.push(super::u8_of(d));
                values[super::to_idx(d)] = values[super::to_idx(s)];
                Ok(())
            }), "scalar cycles");
            assert!(moves.is_empty());
            assert_eq!(code.len(), 22, "twenty moves and one save per cycle");
            assert_eq!(&values[..4], &[1, 0, 3, 2]);
            assert_eq!(&values[4..20], &[0; 16]);
        }
    }

    #[test]
    fn parallel_copy_validates_physical_spill_writers_before_eliding_identities() {
        let alloc = test_alloc();
        with alloc = alloc {
            use super::X64Loc::{GprSpill, VecSpill, XmmSpill};
            let mut code = scratch_vec(cap::Vec::new());
            let mut moves = scratch_vec(cap::Vec::with_capacity(3));
            moves.0.push((GprSpill(0), XmmSpill(0)));
            let gp = (GprSpill(1), GprSpill(2));
            let fp = (XmmSpill(1), XmmSpill(2));
            for [first, second] in [[gp, fp], [fp, gp]] {
                moves.0.push(first);
                moves.0.push(second);
                must_ok_msg(super::emit_parallel_x64(&mut code.0, &mut moves.0, |buf, dst, src| {
                    assert_eq!((dst, src), gp);
                    buf.push(1);
                    Ok(())
                }), "one physical copy");
            }
            assert_eq!(code.len(), 2);
            for dst in [XmmSpill(1), VecSpill(0)] {
                moves.0.clear();
                moves.0.push((GprSpill(1), GprSpill(3)));
                moves.0.push((dst, dst));
                let result = super::emit_x64_copies(&mut code.0, &mut moves.0, super::RBP, 0, super::VecW::W128);
                assert!(matches!(result, Err(super::TierError::Refused { .. })));
                assert_eq!(code.len(), 2);
            }
        }
    }

    #[test]
    fn parallel_copy_rejects_width_mismatch_before_cycle_save() {
        let alloc = test_alloc();
        with alloc = alloc {
            use super::X64Loc::{Vec256Spill, VecSpill};
            let mut moves = scratch_vec(cap::Vec::with_capacity(2));
            moves.0.push((VecSpill(0), Vec256Spill(2)));
            moves.0.push((VecSpill(2), VecSpill(0)));
            let mut code = scratch_vec(cap::Vec::new());
            let result = super::emit_x64_copies(&mut code.0, &mut moves.0, super::RBP, 0, super::VecW::W256);
            assert!(matches!(result, Err(super::TierError::Refused { .. })));
            assert!(code.is_empty());
        }
    }

    #[test]
    fn parallel_copy_swaps_gpr_and_xmm_spills() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut moves = scratch_vec(cap::Vec::with_capacity(2));
            moves.0.push((super::X64Loc::GprSpill(0), super::X64Loc::GprSpill(1)));
            moves.0.push((super::X64Loc::XmmSpill(1), super::X64Loc::XmmSpill(0)));
            let mut code = scratch_vec(cap::Vec::new());
            must_ok_msg(super::emit_x64_copies(&mut code.0, &mut moves.0, super::RBP, 0, super::VecW::W128), "scalar swap");
            let mut expected = scratch_vec(cap::Vec::<u8>::new());
            super::x64::load_disp(&mut (&mut expected.0, alloc), 8, super::R10, super::RBP, 8);
            super::x64::load_fp_disp(&mut expected.0, true, super::XMM15, super::RBP, 0);
            super::x64::store_fp_disp(&mut expected.0, true, super::XMM15, super::RBP, 8);
            super::x64::store_disp(&mut (&mut expected.0, alloc), 8, super::R10, super::RBP, 0);
            assert_eq!(code.as_slice(), expected.as_slice());
        }
    }

    #[test]
    fn parallel_copy_preserves_both_halves_of_vector_source() {
        let alloc = test_alloc();
        with alloc = alloc {
            for half in 0..2u32 {
                let mut moves = scratch_vec(cap::Vec::with_capacity(2));
                moves.0.push((super::X64Loc::GprSpill(half), super::X64Loc::GprSpill(2 + half)));
                moves.0.push((super::X64Loc::VecSpill(2), super::X64Loc::VecSpill(0)));
                let mut code = scratch_vec(cap::Vec::new());
                must_ok_msg(super::emit_x64_copies(&mut code.0, &mut moves.0, super::RBP, 0, super::VecW::W128), "vector cycle");
                let mut expected = scratch_vec(cap::Vec::<u8>::new());
                let off = super::i32_of(half) * 8;
                super::x64::movdqu_load(&mut (&mut expected.0, alloc), super::XMM14, super::RBP, 0);
                super::x64::load_disp(&mut (&mut expected.0, alloc), 8, super::R11, super::RBP, 16 + off);
                super::x64::store_disp(&mut (&mut expected.0, alloc), 8, super::R11, super::RBP, off);
                super::x64::movdqu_store(&mut (&mut expected.0, alloc), super::XMM14, super::RBP, 16);
                assert_eq!(code.as_slice(), expected.as_slice());
            }
        }
    }

    #[test]
    fn parallel_copy_drains_two_readers_before_vector_store() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut moves = scratch_vec(cap::Vec::with_capacity(3));
            moves.0.push((super::X64Loc::VecSpill(0), super::X64Loc::VecSpill(2)));
            moves.0.push((super::X64Loc::GprSpill(2), super::X64Loc::GprSpill(0)));
            moves.0.push((super::X64Loc::GprSpill(3), super::X64Loc::GprSpill(1)));
            let mut code = scratch_vec(cap::Vec::new());
            must_ok_msg(super::emit_x64_copies(&mut code.0, &mut moves.0, super::RBP, 0, super::VecW::W128), "two readers");
            let mut expected = scratch_vec(cap::Vec::<u8>::new());
            super::x64::movdqu_load(&mut (&mut expected.0, alloc), super::XMM14, super::RBP, 16);
            super::x64::load_disp(&mut (&mut expected.0, alloc), 8, super::R11, super::RBP, 8);
            super::x64::store_disp(&mut (&mut expected.0, alloc), 8, super::R11, super::RBP, 24);
            super::x64::load_disp(&mut (&mut expected.0, alloc), 8, super::R11, super::RBP, 0);
            super::x64::store_disp(&mut (&mut expected.0, alloc), 8, super::R11, super::RBP, 16);
            super::x64::movdqu_store(&mut (&mut expected.0, alloc), super::XMM14, super::RBP, 0);
            assert_eq!(code.as_slice(), expected.as_slice());
        }
    }

    #[test]
    fn parallel_copy_refuses_before_overwriting_a_live_save() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut moves = scratch_vec(cap::Vec::with_capacity(3));
            for (dst, src) in [(0u32, 3u32), (2, 5), (4, 1)] {
                moves.0.push((super::X64Loc::VecSpill(dst), super::X64Loc::VecSpill(src)));
            }
            let mut code = scratch_vec(cap::Vec::new());
            let result = super::emit_x64_copies(&mut code.0, &mut moves.0, super::RBP, 0, super::VecW::W128);
            assert!(matches!(result, Err(super::TierError::Refused { .. })));
            let mut expected = scratch_vec(cap::Vec::<u8>::new());
            super::x64::movdqu_load(&mut (&mut expected.0, alloc), super::XMM14, super::RBP, 24);
            assert_eq!(code.as_slice(), expected.as_slice());
        }
    }

    fn has_vex3(code: &[u8], map: u8, w: bool, l256: bool, opc: u8) -> bool {
        code.windows(5).any(|win| {
            win[0] == 0xc4
                && (win[1] & 0x1f) == map
                && ((win[2] >> 7) != 0) == w
                && (((win[2] >> 2) & 1) != 0) == l256
                && win[3] == opc
        })
    }

    #[test]
    fn fma_fusion_requires_contract_on_both_add_and_mul() {
        let alloc = test_alloc();
        let vty = must_some_msg(Ty::vector(Scalar::F32, 4), "v4f32");
        for (add_flags, mul_flags, fused) in [
            (Flags::REASSOC, Flags::CONTRACT, false),
            (Flags::CONTRACT, Flags::REASSOC, false),
            (Flags::CONTRACT, Flags::NONE, false),
            (Flags::NONE, Flags::CONTRACT, false),
            (Flags::CONTRACT, Flags::CONTRACT, true),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let x = b.load(vty, Flags::NONE, p, 0, MemAttrs::aligned(4));
            let y = b.load(vty, Flags::NONE, p, 16, MemAttrs::aligned(4));
            let z = b.load(vty, Flags::NONE, p, 32, MemAttrs::aligned(4));
            let product = b.binary(Op::Fmul, mul_flags, x, y);
            let sum = b.binary(Op::Fadd, add_flags, product, z);
            b.store(Flags::NONE, sum, p, 0, MemAttrs::aligned(4));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "vector multiply and add LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(
                func.view(),
                &NoNames,
                CallMode::DirectBl,
                Machine::AVX2 | Machine::FMA,
                alloc,
            ), "vector multiply and add emit");
            let code = emitted.code.as_slice();
            // Register allocation can select either vfmadd213ps or vfmadd231ps.
            let fma = has_vex3(code, 2, false, false, 0xa8) || has_vex3(code, 2, false, false, 0xb8);
            assert_eq!(fma, fused, "add={add_flags:?} mul={mul_flags:?} code={code:02x?}");
            assert_eq!(has_vex3(code, 1, false, false, 0x59), !fused, "vmulps");
            assert_eq!(has_vex3(code, 1, false, false, 0x58), !fused, "vaddps");
        }
    }

    #[test]
    fn emits_fma3_for_vector_fma_and_mul_add_for_fmuladd_without_fma() {
        let alloc = test_alloc();
        for (elem, lanes, double, l256) in [
            (Scalar::F32, 4u32, false, false),
            (Scalar::F64, 2, true, false),
            (Scalar::F32, 8, false, true),
            (Scalar::F64, 4, true, true),
        ] {
            let vty = must_some_msg(Ty::vector(elem, lanes), "valid vector fp type");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pc = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let a = b.load(vty, Flags::NONE, pa, 0, MemAttrs::aligned(4));
            let bv = b.load(vty, Flags::NONE, pb, 0, MemAttrs::aligned(4));
            let c = b.load(vty, Flags::NONE, pc, 0, MemAttrs::aligned(4));
            let res = b.ternary(Op::Fma, Flags::NONE, a, bv, c);
            b.store(Flags::NONE, res, pout, 0, MemAttrs::aligned(4));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "vector Fma LIR builds");

            let emitted = must_ok_msg(emit_opt_x64(
                func.view(),
                &NoNames,
                CallMode::DirectBl,
                Machine::AVX2 | Machine::FMA,
                alloc,
            ), "x86-64 FMA3 emits");
            assert!(
                has_vex3(&emitted.code, 2, double, l256, 0xb8),
                "expected VEX 0F38 0xB8 (vfmadd231) for elem={elem:?} lanes={lanes}, got {:02x?}",
                emitted.code.as_slice()
            );

            // Strict `Op::Fma` without `Machine::FMA` must refuse (single-rounding semantics).
            assert!(
                emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc).is_err(),
                "Op::Fma without Machine::FMA must be refused"
            );
        }

        // `Op::Fmuladd` without `Machine::FMA` lowers to `vmulps` (0x59) + `vaddps` (0x58).
        let v4f32 = must_some_msg(Ty::vector(Scalar::F32, 4), "v4f32");
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let pc = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let a = b.load(v4f32, Flags::NONE, pa, 0, MemAttrs::aligned(4));
        let bv = b.load(v4f32, Flags::NONE, pb, 0, MemAttrs::aligned(4));
        let c = b.load(v4f32, Flags::NONE, pc, 0, MemAttrs::aligned(4));
        let res = b.ternary(Op::Fmuladd, Flags::NONE, a, bv, c);
        b.store(Flags::NONE, res, pout, 0, MemAttrs::aligned(4));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "vector Fmuladd LIR builds");

        let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "Op::Fmuladd without Machine::FMA lowers to vmulps + vaddps");
        assert!(has_vex3(&emitted.code, 1, false, false, 0x59), "expected vmulps");
        assert!(has_vex3(&emitted.code, 1, false, false, 0x58), "expected vaddps");
        assert!(!has_vex3(&emitted.code, 2, false, false, 0xb8), "must not emit FMA3 without Machine::FMA");
    }

    #[test]
    fn emits_x86_xgetbv_target_intrinsic() {
        let alloc = test_alloc();
        for selector in [Some(0), Some(1), None] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let input = b.param(Ty::I32);
            let xcr = match selector {
                Some(index) => b.iconst(Ty::I32, index),
                None => input,
            };
            let intr_id = b.intrinsic("llvm.x86.xgetbv", sig);
            let val = b.target_intrinsic(intr_id, &[xcr]);
            b.ret(&[val]);
            let func = must_ok_msg(b.finish_checked(), "xgetbv LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "llvm.x86.xgetbv emits on x86-64");
            assert!(emitted.code.windows(3).any(|w| w == [0x0F, 0x01, 0xD0]));
            let marked = emitted.targets.iter().any(|target| {
                target.space == blaze_code::record::Space::WeakOutside
                    && target.symbol == Symbol::of_name("__blaze_x86_64_xgetbv")
            });
            assert_eq!(marked, selector != Some(0));
        }
    }

    #[test]
    fn emits_x86_sse42_crc32_and_avx2_pshufb_target_intrinsics() {
        let alloc = test_alloc();
        for (name, crc_ty, data_ty, opc) in [
            ("llvm.x86.sse42.crc32.32.8", Ty::I32, Ty::I8, 0xf0u8),
            ("llvm.x86.sse42.crc32.32.16", Ty::I32, Ty::I16, 0xf1u8),
            ("llvm.x86.sse42.crc32.32.32", Ty::I32, Ty::I32, 0xf1u8),
            ("llvm.x86.sse42.crc32.64.64", Ty::I64, Ty::I64, 0xf1u8),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(crc_ty), Param::of(data_ty)], &[Param::of(crc_ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(crc_ty);
            let d = b.param(data_ty);
            let intr_id = b.intrinsic(name, sig);
            let val = b.target_intrinsic(intr_id, &[a, d]);
            b.ret(&[val]);
            let func = must_ok_msg(b.finish_checked(), "crc32 LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .unwrap_or_else(|e| panic!("{name} emits on x86-64: {e}"));
            assert!(
                emitted.code.windows(3).any(|w| w == [0x0f, 0x38, opc]),
                "{name}: expected crc32 opcode 0F 38 {opc:02x} in {:02x?}",
                emitted.code.as_slice()
            );
        }

        // `llvm.x86.avx2.pshuf.b` emits `vpshufb ymm` (VEX.256.66.0F38 00) + `vzeroupper`.
        let v32 = must_some_msg(Ty::vector(Scalar::I8, 32), "v32i8");
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pm = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let va = b.load(v32, Flags::NONE, pa, 0, MemAttrs::aligned(0));
        let vm = b.load(v32, Flags::NONE, pm, 0, MemAttrs::aligned(0));
        let isig = b.sig(Conv::C, Variadic::No, &[Param::of(v32), Param::of(v32)], &[Param::of(v32)]);
        let iid = b.intrinsic("llvm.x86.avx2.pshuf.b", isig);
        let vr = b.target_intrinsic(iid, &[va, vm]);
        b.store(Flags::NONE, vr, pout, 0, MemAttrs::aligned(0));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "avx2 pshufb LIR builds");
        let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "llvm.x86.avx2.pshuf.b emits with AVX2");
        assert!(has_vex3(&emitted.code, 2, false, true, 0x00), "expected vpshufb ymm in {:02x?}", emitted.code.as_slice());
        assert!(emitted.code.windows(2).any(|w| w == [0xc5, 0xf8]), "expected vzeroupper in {:02x?}", emitted.code.as_slice());
    }

    #[test]
    fn emits_vector_shifts_not_and_neg_sse2_and_avx2() {
        let alloc = test_alloc();
        // Verify all 3 vector shifts on baseline SSE2 (0) and AVX2 across i8/i16/i32/i64 lanes.
        for (scalar, lanes, avx2_only) in [
            (Scalar::I8, 16u32, false),
            (Scalar::I16, 8, false),
            (Scalar::I32, 4, false),
            (Scalar::I64, 2, false),
            (Scalar::I32, 8, true),
            (Scalar::I64, 4, true),
        ] {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "vec ty");
            for (op, avx2_opc) in [(Op::Shl, 0x47u8), (Op::Lshr, 0x45), (Op::Ashr, 0x46)] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                    &[],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let pa = b.param(Ty::PTR);
                let pb = b.param(Ty::PTR);
                let pout = b.param(Ty::PTR);
                let va = b.load(vty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
                let vb = b.load(vty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
                let shifted = b.binary(op, Flags::NONE, va, vb);
                let flipped = b.unary(Op::Not, Flags::NONE, shifted);
                let negated = b.unary(Op::Neg, Flags::NONE, flipped);
                b.store(Flags::NONE, negated, pout, 0, MemAttrs::aligned(0));
                b.ret(&[]);
                let func = must_ok_msg(b.finish_checked(), "vec shift LIR builds");

                if !avx2_only {
                    let sse2 = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "baseline SSE2 vector shift/not/neg emits");
                    assert!(!sse2.code.is_empty());
                }
                let avx2 = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "AVX2 vector shift/not/neg emits");
                let l256 = lanes * scalar.bits(64) == 256;
                if scalar == Scalar::I32 || (scalar == Scalar::I64 && op != Op::Ashr) {
                    assert!(
                        has_vex3(&avx2.code, 2, scalar == Scalar::I64, l256, avx2_opc),
                        "expected AVX2 variable shift opcode {avx2_opc:#x} for {scalar:?}x{lanes} {op:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn emits_vpmin_and_vpmax_for_i32_vectors_128_and_256() {
        let alloc = test_alloc();
        for (lanes, l256) in [(4u32, false), (8, true)] {
            let vty = must_some_msg(Ty::vector(Scalar::I32, lanes), "vNi32");
            for (op, expected_opc) in [
                (Op::Smin, 0x39u8),
                (Op::Smax, 0x3d),
                (Op::Umin, 0x3b),
                (Op::Umax, 0x3f),
            ] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                    &[],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let pa = b.param(Ty::PTR);
                let pb = b.param(Ty::PTR);
                let pout = b.param(Ty::PTR);
                let a = b.load(vty, Flags::NONE, pa, 0, MemAttrs::aligned(4));
                let bv = b.load(vty, Flags::NONE, pb, 0, MemAttrs::aligned(4));
                let r = b.binary(op, Flags::NONE, a, bv);
                b.store(Flags::NONE, r, pout, 0, MemAttrs::aligned(4));
                b.ret(&[]);
                let func = must_ok_msg(b.finish_checked(), "vector min/max LIR builds");

                let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "vector min/max emits");
                assert!(
                    has_vex3(&emitted.code, 2, false, l256, expected_opc),
                    "expected 0F38 {expected_opc:#04x} for {op:?} lanes={lanes}, got {:02x?}",
                    emitted.code.as_slice()
                );
            }
        }
    }

    #[test]
    fn emits_prefetcht0_for_blaze_prefetch_r1() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(Ty::PTR);
        let pf_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        let pf_id = b.intrinsic("blaze.prefetch.r1", pf_sig);
        b.target_intrinsic(pf_id, &[p]);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "prefetch LIR builds");

        let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "blaze.prefetch.r1 emits on baseline x86-64");
        assert!(
            emitted.code.windows(2).any(|w| w == [0x0f, 0x18]),
            "expected PREFETCHT0 (0F 18), got {:02x?}",
            emitted.code.as_slice()
        );
        assert_eq!(emitted.code.as_slice(), &[0x0f, 0x18, 0x0f, 0xc3]);
    }

    #[test]
    fn emits_vpshufb_for_blaze_neon_tbl16() {
        let alloc = test_alloc();
        let v16i8 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptbl = b.param(Ty::PTR);
        let pidx = b.param(Ty::PTR);
        let pout = b.param(Ty::PTR);
        let tbl = b.load(v16i8, Flags::NONE, ptbl, 0, MemAttrs::aligned(4));
        let idx = b.load(v16i8, Flags::NONE, pidx, 0, MemAttrs::aligned(4));
        let tbl_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(v16i8), Param::of(v16i8)],
            &[Param::of(v16i8)],
        );
        let tbl_id = b.intrinsic("blaze.neon.tbl16", tbl_sig);
        let res = b.target_intrinsic(tbl_id, &[tbl, idx]);
        b.store(Flags::NONE, res, pout, 0, MemAttrs::aligned(4));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "tbl16 LIR builds");

        let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "blaze.neon.tbl16 emits with AVX2");
        assert!(
            has_vex3(&emitted.code, 1, false, false, 0xdc),
            "expected vpaddusb index clamp for NEON tbl16 parity"
        );
        assert!(
            has_vex3(&emitted.code, 2, false, false, 0x00),
            "expected vpshufb (0F38 00), got {:02x?}",
            emitted.code.as_slice()
        );
    }

    #[test]
    fn emits_exact_widening_dotprod_for_blaze_neon_sdot_and_udot() {
        let alloc = test_alloc();
        let v16i8 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
        let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
        for (name, ext_opc) in [("blaze.neon.sdot", 0x20u8), ("blaze.neon.udot", 0x30u8)] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pacc = b.param(Ty::PTR);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let acc = b.load(v4i32, Flags::NONE, pacc, 0, MemAttrs::aligned(4));
            let a = b.load(v16i8, Flags::NONE, pa, 0, MemAttrs::aligned(4));
            let bv = b.load(v16i8, Flags::NONE, pb, 0, MemAttrs::aligned(4));
            let dot_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(v4i32), Param::of(v16i8), Param::of(v16i8)],
                &[Param::of(v4i32)],
            );
            let dot_id = b.intrinsic(name, dot_sig);
            let res = b.target_intrinsic(dot_id, &[acc, a, bv]);
            b.store(Flags::NONE, res, pout, 0, MemAttrs::aligned(4));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "sdot/udot LIR builds");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "blaze.neon.sdot/udot emits with AVX2");
            assert!(has_vex3(&emitted.code, 2, false, true, ext_opc), "expected vpmov[sz]xbw ymm for {name}");
            assert!(has_vex3(&emitted.code, 1, false, true, 0xf5), "expected vpmaddwd ymm for {name}");
            assert!(has_vex3(&emitted.code, 3, false, true, 0x39), "expected vextracti128 for {name}");
            assert!(has_vex3(&emitted.code, 2, false, false, 0x02), "expected vphaddd for {name}");
            assert!(has_vex3(&emitted.code, 1, false, false, 0xfe), "expected vpaddd for {name}");
            assert!(
                emitted.code.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]),
                "expected vzeroupper in epilogue for {name}"
            );
        }
    }

    #[test]
    fn emits_sse2_extract_for_float_and_int_vectors() {
        let alloc = test_alloc();

        // Baseline SSE2 (`features = 0`): `<4 x f32>`, `<2 x f64>`, `<4 x i32>`, `<2 x i64>`,
        // `<8 x i16>`, and `<16 x i8>` must all compile cleanly without SSE4.1 or AVX2!
        let cases: &[(Scalar, u32, Ty, &[u32], bool)] = &[
            (Scalar::F32, 4, Ty::F32, &[0, 1, 2, 3], true),
            (Scalar::F64, 2, Ty::F64, &[0, 1], true),
            (Scalar::I32, 4, Ty::I32, &[0, 1, 2, 3], false),
            (Scalar::I64, 2, Ty::I64, &[0, 1], false),
            (Scalar::I16, 8, Ty::I16, &[0, 1, 5, 7], false),
            (Scalar::I8, 16, Ty::I8, &[0, 1, 3, 7, 15], false),
        ];

        for &(scalar, lanes, ret_ty, test_lanes, is_fp) in cases {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "vector ty");
            for &lane in test_lanes {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(ret_ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let p = b.param(Ty::PTR);
                let v = b.load(vty, Flags::NONE, p, 0, MemAttrs::aligned(0));
                let elem = b.extract(v, lane);
                b.ret(&[elem]);
                let func = must_ok_msg(b.finish_checked(), "extract LIR builds");

                let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "baseline SSE2 Op::Extract must emit cleanly");
                assert!(emitted.relocs.is_empty(), "extract must emit zero relocs");
                assert_eq!(emitted.code.last().copied(), Some(0xc3), "extract fn must end in ret");
                if !is_fp {
                    assert!(
                        emitted.code.windows(2).any(|w| w == [0x0f, 0x7e]),
                        "int extract ({scalar:?}x{lanes} lane={lane}) expected movd/movq (0F 7E), got {:02x?}",
                        emitted.code.as_slice()
                    );
                }
                let needs_pshufd = match (scalar, lane) {
                    (Scalar::F32 | Scalar::I32, l) => l > 0,
                    (Scalar::F64 | Scalar::I64, l) => l > 0,
                    (Scalar::I16, l) => l / 2 > 0,
                    (Scalar::I8, l) => l / 4 > 0,
                    (Scalar::None | Scalar::I1 | Scalar::I128 | Scalar::F16 | Scalar::F128
                    | Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas, _) => false,
                };
                if needs_pshufd {
                    assert!(
                        emitted.code.windows(2).any(|w| w == [0x0f, 0x70]),
                        "extract ({scalar:?}x{lanes} lane={lane}) expected pshufd (0F 70), got {:02x?}",
                        emitted.code.as_slice()
                    );
                }
            }
        }

        // AVX2 256-bit upper-half extract (`<8 x f32>` lane 5, `<4 x f64>` lane 3) uses `vextracti128` + `pshufd`.
        for (scalar, lanes, ret_ty, lane) in [
            (Scalar::F32, 8u32, Ty::F32, 5u32),
            (Scalar::F64, 4, Ty::F64, 3),
        ] {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "avx2 vec ty");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(ret_ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v = b.load(vty, Flags::NONE, p, 0, MemAttrs::aligned(0));
            let elem = b.extract(v, lane);
            b.ret(&[elem]);
            let func = must_ok_msg(b.finish_checked(), "avx2 extract LIR builds");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "AVX2 256-bit Op::Extract must emit cleanly");
            assert!(
                has_vex3(&emitted.code, 3, false, true, 0x39),
                "expected vextracti128 for upper-half AVX2 extract ({scalar:?}x{lanes} lane={lane})"
            );
            assert!(
                emitted.code.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]),
                "expected vzeroupper in epilogue for AVX2 extract"
            );
        }
    }

    #[test]
    fn emits_inline_small_const_memmove_on_x86_64() {
        let alloc = test_alloc();
        for &n in &[0usize, 1, 2, 3, 4, 7, 8, 13, 16, 24, 31, 32] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(Ty::PTR);
            let len_c = b.iconst(Ty::I64, u128::from(super::u32_of(n)));
            b.bulk(Op::Memmove, Flags::NONE, dst, src, len_c, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "x64 small memmove LIR builds");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "x64 small const memmove must emit cleanly");
            assert!(emitted.relocs.is_empty(), "n={n}: inline x64 memmove must have zero relocs");
            assert_eq!(emitted.code.last().copied(), Some(0xc3), "n={n}: inline x64 memmove must end in ret");
        }

        // Non-inline size (`64 > 32`) lowers to an external C `memmove` call!
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let dst = b.param(Ty::PTR);
        let src = b.param(Ty::PTR);
        let len_c = b.iconst(Ty::I64, 64);
        b.bulk(Op::Memmove, Flags::NONE, dst, src, len_c, MemAttrs::aligned(0));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "x64 large memmove LIR builds");
        let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "x64 large memmove lowers to external memmove call");
        assert_eq!(emitted.relocs.len(), 1, "large memmove should emit 1 call reloc");
        assert_eq!(emitted.targets[0].symbol, Symbol::of_name("memmove"));
    }

    #[test]
    fn emits_explicit_div_rem_zero_and_min_neg1_traps_in_out_traps() {
        let alloc = test_alloc();
        for (op, ty, expected_traps) in [
            (Op::Udiv, Ty::I64, 1usize),
            (Op::Urem, Ty::I32, 1),
            (Op::Sdiv, Ty::I64, 2),
            // MIN % -1 is zero. Only division by zero traps for remainder.
            (Op::Srem, Ty::I64, 1),
            (Op::Srem, Ty::I32, 1),
            (Op::Sdiv, Ty::I8, 2),
            (Op::Srem, Ty::I16, 1),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(ty);
            let d = b.param(ty);
            let r = b.binary(op, Flags::NONE, a, d);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "div/rem LIR builds");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "div/rem emits cleanly");
            assert_eq!(
                emitted.traps.len(),
                expected_traps,
                "{op:?} ({ty:?}) expected {expected_traps} trap rows, got {}",
                emitted.traps.len()
            );
            for trap in emitted.traps.iter() {
                let off = must_ok_msg(usize::try_from(trap.at), "trap offset fits usize");
                assert_eq!(
                    emitted.code.get(off..off + 2),
                    Some(&[0x0f, 0x0b][..]),
                    "{op:?} trap row at {off} must point directly at ud2 (0F 0B)"
                );
            }
        }
    }

    fn has_sse_op(code: &[u8], prefix: u8, opc: u8) -> bool {
        let mut i = 0usize;
        while i + 2 < code.len() {
            if code[i] == prefix && code[i + 1] == 0x0f && code[i + 2] == opc {
                return true;
            }
            if i + 3 < code.len()
                && code[i] == prefix
                && (0x40..=0x4f).contains(&code[i + 1])
                && code[i + 2] == 0x0f
                && code[i + 3] == opc
            {
                return true;
            }
            i += 1;
        }
        false
    }

    #[test]
    fn count_instructions_require_the_full_x64_level() {
        let alloc = test_alloc();
        for (op, opcode) in [(Op::Clz, 0xbd), (Op::Ctz, 0xbc), (Op::Popcnt, 0xb8)] {
            for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let r = b.unary(op, Flags::NONE, x);
                b.ret(&[r]);
                let func = must_ok_msg(b.finish_checked(), "bit count LIR builds");

                for features in [0, Machine::BMI2, Machine::X64_LEVEL] {
                    let out = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, features, alloc), "bit count emits");
                    // i128 zero scans test each half explicitly and use BSF/BSR.
                    let native = features == Machine::X64_LEVEL && (ty != Ty::I128 || op == Op::Popcnt);
                    assert_eq!(has_sse_op(&out.code, 0xf3, opcode), native, "{op:?} {ty:?} {features}");
                    if !native && op != Op::Popcnt {
                        assert!(out.code.windows(2).any(|w| w == [0x0f, opcode]));
                    }
                }
            }
        }
    }

    #[test]
    fn blaze_result_returns_constant_carry_without_a_tag_move() {
        let alloc = test_alloc();
        for (tag, opcode) in [(0, 0xf8), (1, 0xf9)] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::BlazeResult, Variadic::No, &[], &[Param::of(Ty::I1)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let err = b.iconst(Ty::I1, tag);
            b.ret(&[err]);
            let f = must_ok(b.finish_checked());
            let out = must_ok(emit_opt_x64(f.view(), &NoNames, CallMode::DirectBl, 0, alloc));
            assert!(out.code.ends_with(&[opcode, 0xc3]));
        }
    }

    #[test]
    fn blaze_result_captures_carry_at_call_and_restores_it_after_teardown() {
        let alloc = test_alloc();
        let pair = [Param::of(Ty::I8), Param::of(Ty::I1)];
        let unit = [Param::of(Ty::I1)];
        let forward = |rets: &[Param], bytes: u64| {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let mut slot = Param::of(Ty::PTR);
            slot.facts.deref = bytes;
            let sig = b.sig(Conv::BlazeResult, Variadic::No, &[slot], rets);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let cold = b.param(Ty::PTR);
            let result = b.call(Flags::NONE, callee, sig, &[cold]);
            if rets.len() == 2 {
                let value = b.project(result, 0);
                let err = b.project(result, 1);
                b.ret(&[value, err]);
            } else {
                // Force a real call even with implicit tail transfers enabled.
                let inverted = b.unary(Op::Not, Flags::NONE, result);
                b.ret(&[inverted]);
            }
            let f = must_ok(b.finish_checked());
            must_ok(emit_opt_x64(f.view(), &OneCName("fallible"), CallMode::DirectBl, 0, alloc))
        };
        for (rets, setc, shr) in [(pair.as_slice(), 0xc2, 0xea), (unit.as_slice(), 0xc0, 0xe8)] {
            let out = forward(rets, 65536);
            assert_eq!(out.code.as_slice(), forward(rets, 8).code.as_slice());
            let call = must_some(out.relocs.first());
            let end = must_ok(usize::try_from(call.at)) + 4;
            assert!(must_some(out.code.get(end..)).starts_with(&[0x0f, 0x92, setc]));
            assert!(out.code.ends_with(&[0xd1, shr, 0xc3]));
        }
    }

    fn assert_carry_branch(code: &[u8]) {
        // These fixtures end in two contiguous blocks. The signed rel32
        // counts from the end of the Jcc to the start of the second block.
        let (jcc, blocks) = must_some(code.split_at_checked(6));
        let (opcode, disp) = must_some(jcc.split_at_checked(2));
        let delta = i32::from_le_bytes(must_ok(disp.try_into()));
        let (fallthrough, taken) = must_some(blocks.split_at_checked(must_ok(usize::try_from(delta))));
        let (error, success) = if opcode == [0x0f, 0x82] {
            (taken, fallthrough) // JB
        } else {
            assert_eq!(opcode, [0x0f, 0x83]); // JAE
            (fallthrough, taken)
        };
        assert_eq!(error, [0x0f, 0x0b], "CF=1 must reach UD2");
        assert!(success.ends_with(&[0xc3]), "CF=0 must reach RET");
    }

    #[test]
    fn blaze_result_preserves_carry_across_a_live_value_projection() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let word = Param::of(Ty::I64);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[word]);
        let target = b.sig(Conv::BlazeResult, Variadic::No, &[], &[word, Param::of(Ty::I1)]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        let ok = b.create_block(BlockKind::Normal);
        let cold = b.create_block(BlockKind::Cold);
        b.begin(entry);
        let result = b.call(Flags::NONE, callee, target, &[]);
        let flag = b.project(result, 1);
        let value = b.project(result, 0);
        b.br(Flags::NONE, flag, (cold, &[]), (ok, &[]));
        b.begin(ok);
        b.ret(&[value]);
        b.begin(cold);
        b.unreachable();
        let f = must_ok(b.finish_checked());
        let out = must_ok(emit_opt_x64(f.view(), &OneCName("fallible"), CallMode::DirectBl, 0, alloc));
        let end = must_ok(usize::try_from(must_some(out.relocs.first()).at)) + 4;
        let code = must_some(out.code.get(end..));
        let branch = must_some(code.windows(2).position(|op| op == [0x0f, 0x82] || op == [0x0f, 0x83]));
        assert_carry_branch(must_some(code.get(branch..)));
        assert!(!code.windows(2).any(|op| op == [0x0f, 0x92]));
    }

    #[test]
    fn blaze_result_single_use_branch_reads_cf_directly() {
        let alloc = test_alloc();
        let pair = [Param::of(Ty::I8), Param::of(Ty::I1)];
        let unit = [Param::of(Ty::I1)];
        for rets in [unit.as_slice(), pair.as_slice()] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            let target = b.sig(Conv::BlazeResult, Variadic::No, &[], rets);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let ok = b.create_block(BlockKind::Normal);
            let cold = b.create_block(BlockKind::Cold);
            b.begin(entry);
            let result = b.call(Flags::NONE, callee, target, &[]);
            let err = if rets.len() == 1 { result } else { b.project(result, 1) };
            b.br(Flags::NONE, err, (cold, &[]), (ok, &[]));
            b.begin(ok);
            b.ret(&[]);
            b.begin(cold);
            b.unreachable();
            let f = must_ok(b.finish_checked());
            let out = must_ok(emit_opt_x64(f.view(), &OneCName("fallible"), CallMode::DirectBl, 0, alloc));
            let call = must_some(out.relocs.first());
            let end = must_ok(usize::try_from(call.at)) + 4;
            let code = must_some(out.code.get(end..));
            assert_carry_branch(code);
        }
    }

    #[test]
    fn enforces_arch_aware_tail_call_limits_sysv64_6_gpr_vs_win64_4_slots() {
        let alloc = test_alloc();
        let build_tail_candidate = |conv: Conv, n_args: usize| with alloc = alloc {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let mut params = scratch_vec(cap::Vec::with_capacity(n_args));
            for _ in 0..n_args {
                params.0.push(Param::of(Ty::I64));
            }
            let sig = b.sig(conv, Variadic::No, params.as_slice(), &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut args = scratch_vec(cap::Vec::with_capacity(n_args));
            for _ in 0..n_args {
                args.0.push(b.param(Ty::I64));
            }
            let res = b.call(Flags::NONE, callee, sig, args.as_slice());
            b.ret(&[res]);
            must_ok_msg(b.finish_checked(), "tail candidate LIR builds")
        };

        // SysV64: 6 GPRs -> tail-calls (`jmp rel32` 0xE9); 7 GPRs -> normal `call rel32` (0xE8)!
        let sysv6 = build_tail_candidate(Conv::SysV64, 6);
        let e6 = must_ok_msg(emit_opt_x64(sysv6.view(), &OneCName("callee6"), CallMode::DirectBl, 0, alloc), "SysV64 6-arg TCO emits");
        assert_eq!(e6.relocs.len(), 1);
        let op6 = e6.code[must_ok_msg(usize::try_from(e6.relocs[0].at), "at") - 1];
        assert_eq!(op6, 0xe9, "SysV64 6 GPR args must tail-call via jmp rel32 (0xE9)");

        let sysv7 = build_tail_candidate(Conv::SysV64, 7);
        let e7 = must_ok_msg(emit_opt_x64(sysv7.view(), &OneCName("callee7"), CallMode::DirectBl, 0, alloc), "SysV64 7-arg non-TCO emits");
        assert_eq!(e7.relocs.len(), 1);
        let op7 = e7.code[must_ok_msg(usize::try_from(e7.relocs[0].at), "at") - 1];
        assert_eq!(op7, 0xe8, "SysV64 7 GPR args MUST NOT tail-call (must emit call rel32 0xE8)");

        // Win64: 4 positional args -> tail-calls (`0xE9`); 5 positional args -> normal `call rel32` (`0xE8`)!
        let win4 = build_tail_candidate(Conv::Win64, 4);
        let ew4 = must_ok_msg(emit_opt_x64(win4.view(), &OneCName("win4"), CallMode::DirectBl, 0, alloc), "Win64 4-arg TCO emits");
        assert_eq!(ew4.relocs.len(), 1);
        let opw4 = ew4.code[must_ok_msg(usize::try_from(ew4.relocs[0].at), "at") - 1];
        assert_eq!(opw4, 0xe9, "Win64 4 positional args must tail-call via jmp rel32 (0xE9)");

        let win5 = build_tail_candidate(Conv::Win64, 5);
        let ew5 = must_ok_msg(emit_opt_x64(win5.view(), &OneCName("win5"), CallMode::DirectBl, 0, alloc), "Win64 5-arg non-TCO emits");
        assert_eq!(ew5.relocs.len(), 1);
        let opw5 = ew5.code[must_ok_msg(usize::try_from(ew5.relocs[0].at), "at") - 1];
        assert_eq!(opw5, 0xe8, "Win64 5 positional args MUST NOT tail-call (must emit call rel32 0xE8)");
    }

    #[test]
    fn emits_all_six_fp_int_conversions_and_core_fp_ops() {
        let alloc = test_alloc();

        // 1. All 6 conversions: Fpext, Fptrunc, SitoFp, UitoFp (32 + 64), FptoSi, FptoUi (saturating + IN_RANGE).
        let conv_cases: &[(Op, Ty, Ty, Flags, u8, u8)] = &[
            (Op::Fpext, Ty::F32, Ty::F64, Flags::NONE, 0xf3, 0x5a),
            (Op::Fptrunc, Ty::F64, Ty::F32, Flags::NONE, 0xf2, 0x5a),
            (Op::SitoFp, Ty::I64, Ty::F64, Flags::NONE, 0xf2, 0x2a),
            (Op::SitoFp, Ty::I8, Ty::F32, Flags::NONE, 0xf3, 0x2a),
            (Op::UitoFp, Ty::I64, Ty::F64, Flags::NONE, 0xf2, 0x58), // high-bit `addsd`
            (Op::UitoFp, Ty::I32, Ty::F32, Flags::NONE, 0xf3, 0x2a),
            (Op::FptoSi, Ty::F64, Ty::I64, Flags::NONE, 0xf2, 0x2c),
            (Op::FptoSi, Ty::F32, Ty::I16, Flags::IN_RANGE, 0xf3, 0x2c),
            (Op::FptoUi, Ty::F64, Ty::I64, Flags::NONE, 0xf2, 0x2c),
            (Op::FptoUi, Ty::F32, Ty::I8, Flags::NONE, 0xf3, 0x2c),
        ];
        for &(op, src_ty, dst_ty, flags, prefix, opc) in conv_cases {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(src_ty)], &[Param::of(dst_ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(src_ty);
            let r = b.convert(op, flags, dst_ty, x);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "conv LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "conversion emits on baseline x86-64");
            assert!(
                has_sse_op(&emitted.code, prefix, opc),
                "{op:?} ({src_ty:?} -> {dst_ty:?}) missing expected SSE op {prefix:02x} [REX] 0f {opc:02x}"
            );
        }

        // 2. Unary FP operations with and without SSE4.1.
        for op in [Op::Fneg, Op::Fabs, Op::Sqrt, Op::Floor, Op::Ceil, Op::Ftrunc, Op::Nearest, Op::Fround] {
            for ty in [Ty::F32, Ty::F64] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let r = b.unary(op, Flags::NONE, x);
                b.ret(&[r]);
                let func = must_ok_msg(b.finish_checked(), "unary fp LIR builds");

                let base = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "baseline unary FP emits");
                assert_eq!(base.code.last().copied(), Some(0xc3));
                if matches!(op, Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround) {
                    assert!(
                        !base.code.windows(3).any(|w| w == [0x0f, 0x3a, 0x0a] || w == [0x0f, 0x3a, 0x0b]),
                        "baseline SSE2 {op:?} must not emit SSE4.1 roundss/roundsd"
                    );
                    let sse41 = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc), "SSE4.1 round emits");
                    let expect_opc = if ty == Ty::F64 { 0x0bu8 } else { 0x0au8 };
                    assert!(
                        sse41.code.windows(3).any(|w| w == [0x0f, 0x3a, expect_opc]),
                        "SSE4.1 {op:?} ({ty:?}) must emit roundss/roundsd"
                    );
                }
            }
        }

        // 3. Binary FP ops: Fcopysign, FminNum, FmaxNum.
        for (op, expected_opc) in [(Op::Fcopysign, None), (Op::FminNum, Some(0x5du8)), (Op::FmaxNum, Some(0x5fu8))] {
            for ty in [Ty::F32, Ty::F64] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let y = b.param(ty);
                let r = b.binary(op, Flags::NONE, x, y);
                b.ret(&[r]);
                let func = must_ok_msg(b.finish_checked(), "binary fp LIR builds");
                let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "binary FP emits");
                if let Some(opc) = expected_opc {
                    assert!(
                        emitted.code.windows(2).any(|w| w == [0x0f, opc]),
                        "{op:?} ({ty:?}) expected 0F {opc:02x}"
                    );
                    assert!(
                        emitted.code.windows(2).any(|w| w == [0x0f, 0x2e]),
                        "{op:?} ({ty:?}) must check NaN via ucomis"
                    );
                }
            }
        }
    }

    #[test]
    fn emits_overflow_project_saturating_bitrev_and_dense_sparse_switch() {
        let alloc = test_alloc();

        // 1. All 6 overflow ops + Op::Project(0/1) across 8/16/32/64-bit!
        for op in [
            Op::UaddOverflow,
            Op::SaddOverflow,
            Op::UsubOverflow,
            Op::SsubOverflow,
            Op::UmulOverflow,
            Op::SmulOverflow,
        ] {
            for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(ty), Param::of(ty)],
                    &[Param::of(ty), Param::of(Ty::I1)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let y = b.param(ty);
                let pair = b.overflow(op, x, y);
                let val = b.project(pair, 0);
                let ovf = b.project(pair, 1);
                b.ret(&[val, ovf]);
                let func = must_ok_msg(b.finish_checked(), "overflow LIR builds");
                let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "overflow + project emits");
                assert_eq!(emitted.code.last().copied(), Some(0xc3));
            }
        }

        // 2. Saturating arithmetic + Bitrev across 8/16/32/64-bit!
        for op in [Op::UaddSat, Op::SaddSat, Op::UsubSat, Op::SsubSat] {
            for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty), Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let y = b.param(ty);
                let r = b.binary(op, Flags::NONE, x, y);
                b.ret(&[r]);
                let func = must_ok_msg(b.finish_checked(), "sat LIR builds");
                let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "sat op emits");
                assert_eq!(emitted.code.last().copied(), Some(0xc3));
            }
        }
        for ty in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let r = b.unary(Op::Bitrev, Flags::NONE, x);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "bitrev LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "bitrev emits");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }

        // 3. Dense Op::Switch -> PIC jump table (`lea rip` + `movsxd r10, [r11 + r10*4]` + `jmp r10`).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let b0 = b.create_block(BlockKind::Normal);
            let b1 = b.create_block(BlockKind::Normal);
            let b2 = b.create_block(BlockKind::Normal);
            let b3 = b.create_block(BlockKind::Normal);
            let bd = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            b.switch(
                x,
                (bd, &[]),
                &[
                    (10, (b0, &[])),
                    (11, (b1, &[])),
                    (12, (b2, &[])),
                    (13, (b3, &[])),
                ],
            );
            for (blk, val) in [(b0, 1u128), (b1, 2), (b2, 3), (b3, 4), (bd, 99)] {
                b.begin(blk);
                let c = b.iconst(Ty::I64, val);
                b.ret(&[c]);
            }
            let func = must_ok_msg(b.finish_checked(), "dense switch LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "dense switch emits");
            assert!(
                emitted.code.windows(4).any(|w| w == [0x4f, 0x63, 0x14, 0x93]),
                "dense switch must emit movsxd r10, [r11 + r10*4] (4F 63 14 93)"
            );
            assert!(
                emitted.code.windows(3).any(|w| w == [0x41, 0xff, 0xe2]),
                "dense switch must emit jmp r10 (41 FF E2)"
            );
        }

        // 4. Sparse Op::Switch -> compare chain (no jump table).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let b0 = b.create_block(BlockKind::Normal);
            let b1 = b.create_block(BlockKind::Normal);
            let bd = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            b.switch(x, (bd, &[]), &[(1, (b0, &[])), (1_000_000, (b1, &[]))]);
            for (blk, val) in [(b0, 7u128), (b1, 8), (bd, 0)] {
                b.begin(blk);
                let c = b.iconst(Ty::I64, val);
                b.ret(&[c]);
            }
            let func = must_ok_msg(b.finish_checked(), "sparse switch LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "sparse switch emits");
            assert!(
                !emitted.code.windows(4).any(|w| w == [0x4f, 0x63, 0x14, 0x93]),
                "sparse switch must use compare chain, not jump table"
            );
        }
    }

    #[test]
    fn emits_cmpxchg_and_all_11_atomic_rmw_ops_across_all_widths() {
        let alloc = test_alloc();
        for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            // Op::Cmpxchg returning `{old, ok}` projected via Op::Project!
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(ty), Param::of(ty)],
                &[Param::of(ty), Param::of(Ty::I1)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let exp = b.param(ty);
            let newv = b.param(ty);
            let fl = Flags::NONE.with_ordering(Ordering::AcqRel).with_failure(Ordering::Acquire);
            let pair = b.cmpxchg(fl, ptr, exp, newv, MemAttrs::aligned(0));
            let old = b.project(pair, 0);
            let ok = b.project(pair, 1);
            b.ret(&[old, ok]);
            let func = must_ok_msg(b.finish_checked(), "cmpxchg LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "cmpxchg emits cleanly");
            let cmpxchg_opc = if ty == Ty::I8 { 0xb0u8 } else { 0xb1u8 };
            assert!(
                emitted.code.windows(2).any(|w| w == [0x0f, cmpxchg_opc]) && emitted.code.contains(&0xf0),
                "cmpxchg ({ty:?}) must emit lock cmpxchg (F0 ... 0F {cmpxchg_opc:02x})"
            );

            // ALL 11 AtomicRmw ops across 8/16/32/64-bit!
            for rmw in AtomicRmw::ALL {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ptr = b.param(Ty::PTR);
                let val = b.param(ty);
                let r = b.atomic_rmw(rmw, Flags::NONE.with_ordering(Ordering::SeqCst), ptr, val, MemAttrs::aligned(0));
                b.ret(&[r]);
                let func = must_ok_msg(b.finish_checked(), "atomic_rmw LIR builds");
                let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "atomic_rmw emits cleanly");
                if rmw != AtomicRmw::Xchg {
                    assert!(
                        emitted.code.contains(&0xf0),
                        "AtomicRmw::{rmw:?} ({ty:?}) must emit LOCK prefix (0xF0)"
                    );
                }
                assert_eq!(emitted.code.last().copied(), Some(0xc3));
            }
        }
    }

    #[test]
    fn emits_inline_and_external_memcpy_memset_memcmp() {
        let alloc = test_alloc();

        // Inline small constant memcpy (24B) + memset (32B) + memcmp (4B): zero relocs!
        for (op, n) in [(Op::Memcpy, 24u128), (Op::Memset, 32u128)] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let p1_ty = if op == Op::Memset { Ty::I8 } else { Ty::PTR };
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(p1_ty)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(p1_ty);
            let len = b.iconst(Ty::I64, n);
            b.bulk(op, Flags::NONE, dst, src, len, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "inline bulk LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "inline bulk emits");
            assert!(emitted.relocs.is_empty(), "inline {op:?} ({n}B) must have zero relocs");
        }

        // Dynamic memcpy / memset / memcmp emit external C calls!
        for (op, sym_name) in [(Op::Memcpy, "memcpy"), (Op::Memset, "memset")] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let p1_ty = if op == Op::Memset { Ty::I8 } else { Ty::PTR };
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(p1_ty), Param::of(Ty::I64)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(p1_ty);
            let len = b.param(Ty::I64);
            b.bulk(op, Flags::NONE, dst, src, len, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "dynamic bulk LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "dynamic bulk emits external call");
            assert_eq!(emitted.relocs.len(), 1);
            assert_eq!(emitted.targets[0].symbol, Symbol::of_name(sym_name));
        }

        // Inline memcmp (8B) vs dynamic memcmp:
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let len = b.iconst(Ty::I64, 8);
            let r = b.memcmp(pa, pb, len, MemAttrs::aligned(0));
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "inline memcmp LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "inline 8B memcmp emits");
            assert!(emitted.relocs.is_empty(), "inline 8B memcmp must have zero relocs");
        }
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let r = b.memcmp(pa, pb, len, MemAttrs::aligned(0));
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "dynamic memcmp LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "dynamic memcmp emits");
            assert_eq!(emitted.relocs.len(), 1);
            assert_eq!(emitted.targets[0].symbol, Symbol::of_name("memcmp"));
        }
    }

    #[test]
    fn guarded_leaf_keeps_probes_and_variadic_saves_at_entry() {
        let alloc = test_alloc();
        for (conv, variadic, size, wrapped) in [
            (Conv::SysV64, Variadic::No, 8, true),
            (Conv::Win64, Variadic::No, 8, true),
            (Conv::Win64, Variadic::No, 8192, false),
            (Conv::SysV64, Variadic::Yes, 8192, false),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(conv, variadic, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(size, 3, SlotKind::Temp);
            let [entry, slow, early] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let guard = b.icmp(blaze_lir::IntCond::Eq, n, zero);
            b.br(Flags::NONE, guard, (early, &[]), (slow, &[]));
            b.begin(early);
            b.ret(&[n]);
            b.begin(slow);
            let addr = b.slot_addr(slot);
            b.store(Flags::NONE, n, addr, 0, MemAttrs::aligned(3));
            let result = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
            b.ret(&[result]);
            let func = must_ok_msg(b.finish_checked(), "guarded leaf");
            let out = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "guarded leaf emits");
            let prologue = must_some(out.code.windows(4).position(|w| w == [0x55, 0x48, 0x89, 0xe5]));
            assert_eq!(out.unwind_frame.is_none(), wrapped);
            assert_eq!(prologue != 0, wrapped);
            if wrapped {
                assert_eq!(out.code[prologue - 1], 0xc3);
            } else {
                // sub rsp,4096 followed by mov r11,[rsp]
                assert!(out.code.windows(11).any(|w| w == [0x48, 0x81, 0xec, 0, 0x10, 0, 0, 0x4c, 0x8b, 0x1c, 0x24]));
            }
            if matches!(variadic, Variadic::Yes) {
                let test = must_some(out.code.windows(4).position(|w| w == [0x84, 0xc0, 0x0f, 0x84]));
                let next = test + 8;
                let skip = u32::from_le_bytes(must_ok(out.code[test + 4..next].try_into()));
                let saves = &out.code[next..next + must_ok(usize::try_from(skip))];
                assert_eq!(saves.windows(3).filter(|w| *w == [0xf3, 0x0f, 0x7f]).count(), 8);
            }
        }
    }

    #[test]
    fn signed_byte_arguments_and_mixed_returns_are_extended_at_abi_boundaries() {
        let alloc = test_alloc();
        let byte = Param { ext: blaze_lir::func::Ext::Sext, ..Param::of(Ty::I8) };
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[byte, Param::of(Ty::F64)], &[Param::of(Ty::F64), byte]);
        let target = b.sig(Conv::SysV64, Variadic::No, &[byte; 7], &[]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let value = b.param(Ty::I8);
        let fp = b.param(Ty::F64);
        let _ = b.call(Flags::NONE, callee, target, &[value; 7]);
        b.ret(&[fp, value]);
        let func = must_ok_msg(b.finish_checked(), "signed byte ABI");
        let out = must_ok_msg(emit_opt_x64(func.view(), &OneCName("bytes"), CallMode::DirectBl, 0, alloc), "signed byte call");
        // Six MOVSX register arguments, one stack argument and one integer result.
        assert_eq!(out.code.windows(2).filter(|w| *w == [0x0f, 0xbe]).count(), 8);
        assert!(out.code.windows(4).any(|w| w == [0x48, 0x0f, 0xbe, 0xc0]));
    }

    #[test]
    fn win64_asm_call_keeps_home_space_below_xmm_saves() {
        use blaze_lir::builder::{AsmOperand, AsmPiece, RegKind};
        use blaze_lir::func::AsmOperandKind;

        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::Win64, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        let sym = AsmOperand { kind: AsmOperandKind::Sym, reg: "", reg_kind: RegKind::Class, aux: callee.0 };
        let id = b.asm_block(
            &[AsmPiece::Text("call "), AsmPiece::Operand { index: 0, modifier: None }],
            &[sym], 0, "",
        );
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.asm(id, Ty::NONE, &[]);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "Win64 inline assembly");
        let out = must_ok_msg(emit_opt_x64(func.view(), &OneCName("callee"), CallMode::DirectBl, 0, alloc), "inline call emits");
        // movdqu [rsp+32], xmm6 and its matching reload leave [rsp, rsp+32) free.
        for opcode in [0x7f, 0x6f] {
            assert!(out.code.windows(6).any(|w| w == [0xf3, 0x0f, opcode, 0x74, 0x24, 0x20]));
        }
        // Two GPR pushes below RBP, ten XMM slots and the home area.
        assert_eq!(out.frame, 16 + 160 + 32);
        assert_eq!(out.unwind_frame, Some(blaze_code::unwind::Frame { x_pairs: 0, d_pairs: 0b111 }));
        // add rsp, 192; pop rsi; pop rdi; pop rbp; ret
        assert!(out.code.ends_with(&[0x48, 0x81, 0xc4, 0xc0, 0, 0, 0, 0x5e, 0x5f, 0x5d, 0xc3]));
    }

    #[test]
    fn win64_to_sysv_preserves_the_extra_nonvolatile_registers() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::Win64, Variadic::No, &[], &[]);
        let target = b.sig(Conv::SysV64, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _ = b.call(Flags::NONE, callee, target, &[]);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "mixed ABI");
        let out = must_ok_msg(emit_opt_x64(func.view(), &OneCName("sysv"), CallMode::DirectBl, 0, alloc), "mixed ABI emits");
        assert!(out.code.starts_with(&[0x55, 0x48, 0x89, 0xe5, 0x57, 0x56]));
        assert!(out.code.ends_with(&[0x5e, 0x5f, 0x5d, 0xc3]));
        assert_eq!(out.code.windows(2).filter(|w| *w == [0x0f, 0x7f]).count(), 10);
        assert_eq!(out.code.windows(2).filter(|w| *w == [0x0f, 0x6f]).count(), 10);
    }

    #[test]
    fn emits_sysv64_stacked_args_fp_pair_return_and_sret() {
        let alloc = test_alloc();

        // 1. Conv::SysV64 with 8 GPR args (>6 stacked incoming at [rbp + 16] and [rbp + 24]).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64); 8], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p0 = b.param(Ty::I64);
            let _p1 = b.param(Ty::I64);
            let _p2 = b.param(Ty::I64);
            let _p3 = b.param(Ty::I64);
            let _p4 = b.param(Ty::I64);
            let _p5 = b.param(Ty::I64);
            let p6 = b.param(Ty::I64);
            let p7 = b.param(Ty::I64);
            let s1 = b.binary(Op::Add, Flags::NONE, p0, p6);
            let s2 = b.binary(Op::Add, Flags::NONE, s1, p7);
            b.ret(&[s2]);
            let func = must_ok_msg(b.finish_checked(), "SysV64 8-GPR LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "SysV64 >6 GPR stacked args must emit");
            // Frame established (`push rbp; mov rbp, rsp` = 55 48 89 E5) and loads at [rbp+16] (0x10) & [rbp+24] (0x18).
            assert!(emitted.code.starts_with(&[0x55, 0x48, 0x89, 0xe5]), "expected rbp frame for stacked args");
            let has_rbp_16 = emitted.code.windows(4).any(|w| w[1] == 0x8b && (w[2] & 0xc7) == 0x45 && w[3] == 0x10);
            let has_rbp_24 = emitted.code.windows(4).any(|w| w[1] == 0x8b && (w[2] & 0xc7) == 0x45 && w[3] == 0x18);
            assert!(has_rbp_16 && has_rbp_24, "expected [rbp+16] and [rbp+24] loads for 7th & 8th GPR args");
        }

        // 2. Conv::SysV64 2-value FP return `(f64, f64)` in `xmm0`/`xmm1` and mixed `(i64, f64)` in `rax`/`xmm0`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::F64), Param::of(Ty::F64)],
                &[Param::of(Ty::F64), Param::of(Ty::F64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::F64);
            let bv = b.param(Ty::F64);
            // Swap (a, b) -> return (b, a) in (xmm0, xmm1) via parallel XMM cycle-break!
            b.ret(&[bv, a]);
            let func = must_ok_msg(b.finish_checked(), "SysV64 FP pair return LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "SysV64 2-value FP return emits");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
            // Must use XMM moves (66 ... 0F 6F), NOT GPR moves!
            assert!(emitted.code.windows(2).any(|w| w == [0x0f, 0x6f]), "expected XMM swap moves for (f64, f64) return");
        }

        // 3. Conv::SysV64 `sret` returned in `rax`!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sret_p = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };
            let sig = b.sig(Conv::SysV64, Variadic::No, &[sret_p, Param::of(Ty::I64)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let out_ptr = b.param(Ty::PTR);
            let v = b.param(Ty::I64);
            b.store(Flags::NONE, v, out_ptr, 0, MemAttrs::aligned(3));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "SysV64 sret LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "SysV64 sret emits");
            // `mov rax, rdi` (`48 89 F8`) returns sret pointer in RAX!
            assert!(
                emitted.code.windows(3).any(|w| w == [0x48, 0x89, 0xf8]),
                "SysV64 sret must return pointer in RAX (mov rax, rdi = 48 89 F8), got {:02x?}",
                emitted.code.as_slice()
            );
        }
    }

    #[test]
    fn emits_win64_positional_args_shadow_space_sret_and_callee_saved_rdi_rsi_xmm6() {
        let alloc = test_alloc();

        // 1. Positional args `(i64, f64, i64, f64, i64)` -> `rcx, xmm1, r8, xmm3, [rbp+48]`,
        //    plus outgoing Win64 call with mandatory 32-byte shadow space and `xmm6` + `rdi`/`rsi` live across call!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let callee_sig = b.sig(
                Conv::Win64,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::F64), Param::of(Ty::I64), Param::of(Ty::F64), Param::of(Ty::I64)],
                &[Param::of(Ty::F64)],
            );
            b.set_signature(callee_sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p0 = b.param(Ty::I64); // rcx
            let p1 = b.param(Ty::F64); // xmm1 (live across call -> allocated to Win64 callee-saved xmm6!)
            let p2 = b.param(Ty::I64); // r8   (live across call -> callee-saved GPR!)
            let p3 = b.param(Ty::F64); // xmm3 (live across call -> callee-saved xmm7!)
            let p4 = b.param(Ty::I64); // [rbp + 48] (above 32B shadow space!)
            let c = b.call(Flags::NONE, callee, callee_sig, &[p0, p1, p2, p3, p4]);
            let s1 = b.binary(Op::Fadd, Flags::NONE, c, p1);
            let s2 = b.binary(Op::Fadd, Flags::NONE, s1, p3);
            let i_sum = b.binary(Op::Add, Flags::NONE, p0, p2);
            let i_sum2 = b.binary(Op::Add, Flags::NONE, i_sum, p4);
            let f_sum = b.convert(Op::SitoFp, Flags::NONE, Ty::F64, i_sum2);
            let out_f = b.binary(Op::Fadd, Flags::NONE, s2, f_sum);
            b.ret(&[out_f]);
            let func = must_ok_msg(b.finish_checked(), "Win64 full ABI LIR builds");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &OneCName("win64_callee"), CallMode::DirectBl, 0, alloc), "Win64 full ABI emits cleanly");

            // Frame established (`push rbp; mov rbp, rsp`), incoming 5th arg loaded from `[rbp + 48]` (`0x30`)!
            assert!(emitted.code.starts_with(&[0x55, 0x48, 0x89, 0xe5]), "Win64 must establish rbp frame");
            let has_rbp_48 = emitted.code.windows(4).any(|w| w[1] == 0x8b && (w[2] & 0xc7) == 0x45 && w[3] == 0x30);
            assert!(has_rbp_48, "Win64 5th arg must load from [rbp + 48] (0x30)");
            // Outgoing 5th arg stored at `[rsp + 32]` (`0x20`) above 32-byte home/shadow space!
            let has_rsp_32_store = emitted
                .code
                .windows(5)
                .any(|w| w[1] == 0x89 && (w[2] & 0xc7) == 0x44 && w[3] == 0x24 && w[4] == 0x20);
            assert!(has_rsp_32_store, "Win64 outgoing 5th arg must store at [rsp + 32] (above 32B shadow space)");
            // Win64 callee-saved GPRs `rdi` (`push rdi` = 0x57, `pop rdi` = 0x5f) / `rsi` (`0x56`/`0x5e`) saved if used,
            // and callee-saved `xmm6` (`movdqu` store `F3 0F 7F` + load `F3 0F 6F`) saved/restored in prologue/epilogue!
            let has_xmm_save = emitted.code.windows(3).any(|w| w == [0xf3, 0x0f, 0x7f]);
            let has_xmm_restore = emitted.code.windows(3).any(|w| w == [0xf3, 0x0f, 0x6f]);
            assert!(has_xmm_save && has_xmm_restore, "Win64 must save/restore touched callee-saved xmm6..xmm15");
            // `rdi` (0x57/0x5f) or `rsi` (0x56/0x5e) preserved when live GPRs across call exceed rbx!
            let saves_rdi = emitted.code.contains(&0x57) && emitted.code.contains(&0x5f);
            let saves_rsi = emitted.code.contains(&0x56) && emitted.code.contains(&0x5e);
            assert!(saves_rdi && saves_rsi, "Win64 with 3 live GPRs across call must push/pop rdi and rsi");
            // Outgoing positional arg 1 (`f64`) -> `xmm1`, arg 3 (`f64`) -> `xmm3`, arg 2 (`i64`) -> `r8`!
            assert_eq!(emitted.relocs.len(), 1);
            assert_eq!(emitted.targets[0].symbol, Symbol::of_name("win64_callee"));
        }

        // 2. Win64 `sret` arrives in `rcx` (slot 0) and is returned in `rax` (`mov rax, rcx` = 48 89 C8)!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sret_p = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };
            let sig = b.sig(Conv::Win64, Variadic::No, &[sret_p, Param::of(Ty::I64)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let out_ptr = b.param(Ty::PTR);
            let v = b.param(Ty::I64);
            b.store(Flags::NONE, v, out_ptr, 0, MemAttrs::aligned(3));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "Win64 sret LIR builds");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "Win64 sret emits");
            assert!(
                emitted.code.windows(3).any(|w| w == [0x48, 0x89, 0xc8]),
                "Win64 sret must return RCX in RAX (mov rax, rcx = 48 89 C8), got {:02x?}",
                emitted.code.as_slice()
            );
        }
    }

    #[test]
    fn emits_i128_arithmetic_shifts_cmp_casts_mem_and_sysv64_2gpr_abi() {
        let alloc = test_alloc();

        // 1. `add(a: i128, b: i128) -> i128`: `add` + `adc` (0x11) and SysV64 2-GPR `rdi:rsi`, `rdx:rcx` -> `rax:rdx`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let sum = b.binary(Op::Add, Flags::NONE, a, bv);
            b.ret(&[sum]);
            let func = must_ok_msg(b.finish_checked(), "i128 add LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 add emits");
            assert!(
                emitted.code.windows(2).any(|w| (w[0] & 0xf8) == 0x48 && w[1] == 0x11),
                "i128 Add must emit 64-bit adc (REX.W 11), got {:02x?}",
                emitted.code.as_slice()
            );
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }

        // 2. `sub(a: i128, b: i128) -> i128`: `sub` + `sbb` (0x19).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let diff = b.binary(Op::Sub, Flags::NONE, a, bv);
            b.ret(&[diff]);
            let func = must_ok_msg(b.finish_checked(), "i128 sub LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 sub emits");
            assert!(
                emitted.code.windows(2).any(|w| (w[0] & 0xf8) == 0x48 && w[1] == 0x19),
                "i128 Sub must emit 64-bit sbb (REX.W 19), got {:02x?}",
                emitted.code.as_slice()
            );
        }

        // 3. `mul(a: i128, b: i128) -> i128`: `mul r64` (F7 /4) + cross `imul` (0F AF).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let prod = b.binary(Op::Mul, Flags::NONE, a, bv);
            b.ret(&[prod]);
            let func = must_ok_msg(b.finish_checked(), "i128 mul LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 mul emits");
            assert!(
                emitted.code.windows(2).any(|w| w[0] == 0xf7 && (w[1] & 0x38) == 0x20),
                "i128 Mul must emit mul r64 (F7 /4)"
            );
            assert!(
                emitted.code.windows(2).any(|w| w == [0x0f, 0xaf]),
                "i128 Mul must emit cross imul (0F AF)"
            );
        }

        // 4. Bitwise `And`/`Or`/`Xor`/`Not`/`Neg`, const & dynamic shifts (`Shl`/`Lshr`/`Ashr`),
        //    `Zext`/`Sext`/`Trunc`, `Load`/`Store`, and 4th stacked `i128` param at `[rbp+16]`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[
                    Param::of(Ty::I128),
                    Param::of(Ty::I128),
                    Param::of(Ty::I128),
                    Param::of(Ty::I128), // 4th i128 -> stacked at [rbp+16]..[rbp+24]!
                    Param::of(Ty::PTR),
                ],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let c = b.param(Ty::I128);
            let d = b.param(Ty::I128);
            let p = b.param(Ty::PTR);
            let k5 = b.iconst(Ty::I128, 5);
            let k70 = b.iconst(Ty::I128, 70);
            let s1 = b.binary(Op::Shl, Flags::NONE, a, k5);
            let s2 = b.binary(Op::Lshr, Flags::NONE, s1, k70);
            let s3 = b.binary(Op::Ashr, Flags::NONE, bv, c);
            let x1 = b.binary(Op::Xor, Flags::NONE, s2, s3);
            let x2 = b.binary(Op::And, Flags::NONE, x1, d);
            let x3 = b.binary(Op::Or, Flags::NONE, x2, c);
            let x4 = b.unary(Op::Neg, Flags::NONE, x3);
            let x5 = b.unary(Op::Not, Flags::NONE, x4);
            let loaded = b.load(Ty::I128, Flags::NONE, p, 0, MemAttrs::aligned(4));
            let combined = b.binary(Op::Add, Flags::NONE, x5, loaded);
            b.store(Flags::NONE, combined, p, 16, MemAttrs::aligned(4));
            let lo64 = b.convert(Op::Trunc, Flags::NONE, Ty::I64, combined);
            let z = b.convert(Op::Zext, Flags::NONE, Ty::I128, lo64);
            let s = b.convert(Op::Sext, Flags::NONE, Ty::I128, lo64);
            let res = b.binary(Op::Add, Flags::NONE, z, s);
            b.ret(&[res]);
            let func = must_ok_msg(b.finish_checked(), "i128 kitchen-sink LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 bitwise/shift/cast/mem/stack emits");
            assert!(
                emitted.code.windows(2).any(|w| w == [0x0f, 0xa4]),
                "const i128 Shl < 64 must emit shld imm8 (0F A4)"
            );
            assert!(
                emitted.code.windows(2).any(|w| w == [0x0f, 0xad]),
                "dynamic i128 Ashr must emit shrd cl (0F AD)"
            );
            assert!(emitted.unwind_frame.is_some(), "stacked i128 function must emit frame metadata");
            assert!(emitted.frame > 0, "stacked i128 function must record nonzero frame size");
        }

        // 5. All 10 `Icmp` predicates on `Ty::I128` (signed, unsigned, eq/ne).
        for cond in [
            blaze_lir::IntCond::Eq,
            blaze_lir::IntCond::Ne,
            blaze_lir::IntCond::Ult,
            blaze_lir::IntCond::Ule,
            blaze_lir::IntCond::Ugt,
            blaze_lir::IntCond::Uge,
            blaze_lir::IntCond::Slt,
            blaze_lir::IntCond::Sle,
            blaze_lir::IntCond::Sgt,
            blaze_lir::IntCond::Sge,
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I1)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let cmp = b.icmp(cond, a, bv);
            b.ret(&[cmp]);
            let func = must_ok_msg(b.finish_checked(), "i128 icmp LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 icmp emits");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }

        // 6. `Udiv`/`Sdiv`/`Urem`/`Srem` on `Ty::I128` (SysV64): traps at ud2 + C-ABI runtime call +
        //    live value preserved across the call.
        for (op, expected_sym, expected_traps) in [
            (Op::Udiv, "__udivti3", 1usize),
            (Op::Urem, "__umodti3", 1),
            (Op::Sdiv, "__divti3", 2),
            (Op::Srem, "__modti3", 1),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let c = b.param(Ty::I128);
            let q = b.binary(op, Flags::NONE, a, bv);
            let sum = b.binary(Op::Add, Flags::NONE, q, c);
            b.ret(&[sum]);
            let func = must_ok_msg(b.finish_checked(), "i128 div/rem LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, 0, alloc), "i128 div/rem emits");
            assert_eq!(emitted.traps.len(), expected_traps, "{op:?} trap count");
            for trap in emitted.traps.iter() {
                let off = usize::try_from(trap.at).unwrap_or(0);
                assert_eq!(emitted.code.get(off..off + 2), Some(&[0x0f, 0x0b][..]), "{op:?} trap must point at ud2");
            }
            assert!(
                emitted.targets.iter().any(|t| t.symbol == Symbol::of_name(expected_sym)),
                "{op:?} must call {expected_sym}"
            );
            assert!(emitted.unwind_frame.is_some(), "i128 div/rem call must emit frame metadata");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }

        // 7. `Op::Invoke` returning `Ty::I128`.
        {
            struct CalleeNames;
            impl Names for CalleeNames {
                fn name(&self, of: Outside) -> Option<Named<'_>> {
                    match of {
                        Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("make_i128"))),
                        Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                        | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                    }
                }
                fn routines(&self) -> RoutinePlaces {
                    RoutinePlaces::NONE
                }
            }
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I128)], &[Param::of(Ty::I128)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let unwind = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I128);
            let res = b.invoke(Flags::NONE, callee, sig, &[x], normal, unwind);
            b.begin(normal);
            let sum = b.binary(Op::Add, Flags::NONE, res, x);
            b.ret(&[sum]);
            b.begin(unwind);
            let exc = b.param(Ty::PTR);
            // The personality must terminate on a second panic during cleanup.
            let _ = b.call(Flags::NONE, callee, sig, &[x]);
            b.resume(exc);
            let func = must_ok_msg(b.finish_checked(), "i128 invoke LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &CalleeNames, CallMode::GotSlot, 0, alloc), "i128 invoke emits");
            assert_eq!(emitted.unwind.len(), 2, "only invoke and resume get unwind rows");
            assert_eq!(emitted.unwind[0].action, blaze_code::unwind::Action::Cleanup);
            assert_eq!(emitted.unwind[1].action, blaze_code::unwind::Action::Continue);
        }

        // 8. `UaddSat`/`UsubSat`/`SaddSat`/`SsubSat`, `Bswap`, `Clz`/`Ctz`/`Popcnt`, `Umin`/`Umax`/`Smin`/`Smax`.
        for op in [
            Op::UaddSat,
            Op::UsubSat,
            Op::SaddSat,
            Op::SsubSat,
            Op::Umin,
            Op::Umax,
            Op::Smin,
            Op::Smax,
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let r = b.binary(op, Flags::NONE, a, bv);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "i128 binary LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 sat/minmax emits");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }
        for op in [Op::Bswap, Op::Clz, Op::Ctz, Op::Popcnt] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I128)], &[Param::of(Ty::I128)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let r = b.unary(op, Flags::NONE, a);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "i128 unary LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i128 bitop emits");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }
    }

    #[test]
    fn emits_sysv64_tls_addr_with_fs_zero_and_got_pc32_relocs() {
        let alloc = test_alloc();

        struct TlsNames {
            descriptor: Named<'static>,
            getter: Named<'static>,
        }
        impl Names for TlsNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::TlsDesc => Some(self.descriptor),
                    Outside::Tls(0) => Some(Named::Symbol(Symbol::of_name("my_tls_var"))),
                    Outside::TlsGetter => Some(self.getter),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_) => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let tls_ref = b.reference(RefKind::Tls, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let addr = b.tls_addr(tls_ref);
        b.ret(&[addr]);
        let func = must_ok_msg(b.finish_checked(), "tls_addr LIR");
        assert!(super::require_x64_tls_target(func.view(), blaze_tier::Os::Linux).is_ok());
        assert!(super::require_x64_tls_target(func.view(), blaze_tier::Os::MacOs).is_err());
        assert!(super::require_x64_tls_target(func.view(), blaze_tier::Os::Device).is_err());
        let mut names = TlsNames { descriptor: Named::C("tls_desc"), getter: Named::C("tls_getter") };
        assert!(emit_opt_x64(func.view(), &names, CallMode::GotSlot, 0, alloc).is_ok());
        names.getter = Named::WeakC("tls_getter");
        assert!(emit_opt_x64(func.view(), &names, CallMode::GotSlot, 0, alloc).is_err());
        names.getter = Named::Symbol(Symbol::of_name("tls_getter"));
        names.descriptor = Named::WeakC("tls_desc");
        assert!(emit_opt_x64(func.view(), &names, CallMode::GotSlot, 0, alloc).is_err());
        names.descriptor = Named::Symbol(Symbol::of_name("tls_desc"));

        for (mode, expected_getter_kind) in [
            (CallMode::DirectBl, blaze_tier::RelocKind::Pc32),
            (CallMode::GotSlot, blaze_tier::RelocKind::GotPc32),
        ] {
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &names, mode, 0, alloc), "SysV64 Op::TlsAddr emits cleanly");
            assert!(
                emitted.code.windows(9).any(|w| w == [0x64, 0x48, 0x8b, 0x14, 0x25, 0, 0, 0, 0]),
                "Op::TlsAddr must read thread pointer via mov rdx, fs:[0]"
            );
            assert!(
                emitted.code.windows(5).any(|w| w == [0x49, 0x8b, 0x44, 0xf3, 0x20]),
                "Op::TlsAddr must load table slot via mov rax, [r11 + rsi*8 + 32]"
            );
            assert_eq!(emitted.relocs.len(), 3, "TlsAddr emits 3 relocs (TlsDesc, Tls, TlsGetter)");
            assert_eq!(emitted.relocs[0].kind, blaze_tier::RelocKind::GotPc32);
            assert_eq!(emitted.relocs[1].kind, blaze_tier::RelocKind::GotPc32);
            assert_eq!(emitted.relocs[2].kind, expected_getter_kind);
            assert!(emitted.relocs.iter().all(|r| r.addend == -4));
            assert!(emitted.relocs[0].at < emitted.relocs[1].at && emitted.relocs[1].at < emitted.relocs[2].at);
            assert!(emitted.unwind_frame.is_some(), "TlsAddr calls slow getter and must have a frame");
        }
    }

    #[test]
    fn emits_sysv64_and_win64_byval_caller_and_callee() {
        let alloc = test_alloc();

        // 1. SysV64 callee taking a 24-byte `byval` + caller passing a 96-byte `byval` (loop copy!).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let mut byval_24 = Param::of(Ty::PTR);
            byval_24.kind = ParamKind::Byval;
            byval_24.facts = Facts { size: 24, align: 3, ..Facts::default() }; // 8-byte aligned
            let mut byval_96 = Param::of(Ty::PTR);
            byval_96.kind = ParamKind::Byval;
            byval_96.facts = Facts { size: 96, align: 4, ..Facts::default() }; // 16-byte aligned

            let sig = b.sig(Conv::SysV64, Variadic::No, &[byval_24], &[Param::of(Ty::I64)]);
            let callee_sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64), byval_96], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let arg_ptr = b.param(Ty::PTR);
            let slot = b.slot(96, 4, SlotKind::Temp);
            let slot_ptr = b.slot_addr(slot);
            let first = b.load(Ty::I64, Flags::NONE, arg_ptr, 0, MemAttrs::aligned(3));
            let res = b.call(Flags::NONE, callee, callee_sig, &[first, slot_ptr]);
            b.ret(&[res]);
            let func = must_ok_msg(b.finish_checked(), "SysV64 byval LIR");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &OneCName("byval_callee"), CallMode::DirectBl, 0, alloc), "SysV64 byval caller + callee emits");
            assert!(emitted.code.starts_with(&[0x55, 0x48, 0x89, 0xe5]), "byval callee must establish rbp frame");
            // Incoming SysV64 byval address materialized via `lea r, [rbp + 16]` (`REX.W 8D 45/4D/... 10`).
            let has_lea_rbp_16 = emitted
                .code
                .windows(4)
                .any(|w| (w[0] & 0xf8) == 0x48 && w[1] == 0x8d && (w[2] & 0xc7) == 0x45 && w[3] == 0x10);
            assert!(has_lea_rbp_16, "SysV64 incoming byval must materialize [rbp + 16] via lea");
            assert!(emitted.frame >= 192, "frame must cover 96B outgoing byval + 96B local slot");
            assert_eq!(emitted.relocs.len(), 1);
        }

        // 2. Win64 caller passing a 32-byte `byval` in slot 0 (`rcx` = pointer to caller-local copy).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let mut byval_32 = Param::of(Ty::PTR);
            byval_32.kind = ParamKind::Byval;
            byval_32.facts = Facts { size: 32, align: 4, ..Facts::default() }; // 16-byte aligned

            let sig = b.sig(Conv::Win64, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            let callee_sig = b.sig(Conv::Win64, Variadic::No, &[byval_32], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src_ptr = b.param(Ty::PTR);
            let res = b.call(Flags::NONE, callee, callee_sig, &[src_ptr]);
            b.ret(&[res]);
            let func = must_ok_msg(b.finish_checked(), "Win64 byval LIR");

            let emitted = must_ok_msg(emit_opt_x64(func.view(), &OneCName("win64_byval_callee"), CallMode::DirectBl, 0, alloc), "Win64 byval caller emits");
            // Must pass pointer to local copy `[rsp + 32]` in `rcx`: `lea rcx, [rsp + 32]` (`48 8D 4C 24 20`)!
            assert!(
                emitted.code.windows(5).any(|w| w == [0x48, 0x8d, 0x4c, 0x24, 0x20]),
                "Win64 byval slot 0 must pass lea rcx, [rsp + 32] (above 32B shadow), got {:02x?}",
                emitted.code.as_slice()
            );
            assert!(emitted.frame >= 64, "Win64 frame must cover 32B shadow + 32B byval copy");
        }
    }

    #[test]
    fn populates_emitted_frame_and_unwind_metadata_for_eh_frame_fdes() {
        let alloc = test_alloc();

        // 1. Frameless leaf: `frame == 0` and `unwind_frame == None`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let s = b.binary(Op::Add, Flags::NONE, x, y);
            b.ret(&[s]);
            let func = must_ok_msg(b.finish_checked(), "leaf LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "leaf emits");
            assert_eq!(emitted.frame, 0);
            assert_eq!(emitted.unwind_frame, None);
        }

        // 2. Framed function with 3 live GPRs across a call -> saves `rbx, r12, r13` (bits 0, 1, 2 in `x_pairs`)!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let callee_sig = b.sig(Conv::SysV64, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let c = b.param(Ty::I64);
            let r = b.call(Flags::NONE, callee, callee_sig, &[]);
            let s1 = b.binary(Op::Add, Flags::NONE, r, a);
            let s2 = b.binary(Op::Add, Flags::NONE, s1, bv);
            let s3 = b.binary(Op::Add, Flags::NONE, s2, c);
            b.ret(&[s3]);
            let func = must_ok_msg(b.finish_checked(), "framed LIR");
            let emitted = must_ok_msg(emit_opt_x64(func.view(), &OneCName("ping"), CallMode::DirectBl, 0, alloc), "framed caller emits");
            assert!(emitted.code.starts_with(&[0x55, 0x48, 0x89, 0xe5]), "must emit push rbp; mov rbp, rsp");
            let uf = must_some_msg(emitted.unwind_frame, "framed function must populate unwind_frame");
            assert_eq!(uf.x_pairs, 0b00111, "must record rbx (bit 0), r12 (bit 1), r13 (bit 2) in x_pairs");
            assert_eq!(uf.d_pairs, 0);
            assert!(uf.word().is_ok(), "unwind_frame must encode to a valid Frame word");
            // 3 callee-save pushes (24B) + 8B alignment padding = 32B below saved rbp (16B-aligned!).
            assert_eq!(emitted.frame, 32, "emitted.frame must equal total bytes below saved rbp");
            assert_eq!(emitted.frame % 16, 0, "emitted.frame must keep RSP 16-byte aligned");
            // And the record must seal cleanly into `bzcode10`!
            let sealed = must_ok_msg(blaze_tier::record::seal(emitted), "framed x86-64 record must seal cleanly");
            assert!(sealed.record().unwind_frame.is_some());
        }
    }

    #[test]
    fn emits_x64_bpg2_branch_weights_flip_emitted_block_order() {
        use super::{emit_opt_x64_with_bpg2, emit_opt_x64_with_pgo};
        use blaze_bpg2::{Bpg2BodyKey, Bpg2Profile, BranchEntropyEntry};
        use blaze_own::DropWith;

        // Symmetric side-effecting diamond with distinct 32-bit immediates
        // (`0x1357_2469` in `arm_a` storing to `[ptr + 0]` vs `0x2469_1357` in `arm_b` storing to
        // `[ptr + 8]`): flipping `BPG2` branch weights on `entry`'s `Op::Br` must flip which arm
        // is emitted first in the x86-64 machine code (Rule 23: test the cause directly).
        let alloc: Alloc<'static> = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::SysV64,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let arm_a = b.create_block(BlockKind::Normal);
        let arm_b = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond_x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let ptr = b.param(Ty::PTR);
        let c0 = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(blaze_lir::IntCond::Eq, cond_x, c0);
        b.br(Flags::NONE, is_zero, (arm_a, &[]), (arm_b, &[]));

        b.begin(arm_a);
        let k_a = b.iconst(Ty::I64, 0x1357_2469);
        let a1 = b.binary(Op::Add, Flags::NONE, y, k_a);
        b.store(Flags::NONE, a1, ptr, 0, MemAttrs::aligned(3));
        let a2 = b.binary(Op::Xor, Flags::NONE, a1, k_a);
        b.jump((merge, &[a2]));

        b.begin(arm_b);
        let k_b = b.iconst(Ty::I64, 0x2469_1357);
        let b1 = b.binary(Op::Add, Flags::NONE, y, k_b);
        b.store(Flags::NONE, b1, ptr, 8, MemAttrs::aligned(3));
        let b2 = b.binary(Op::Xor, Flags::NONE, b1, k_b);
        b.jump((merge, &[b2]));

        b.begin(merge);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_checked(), "bpg2 x64 diamond LIR builds");
        let view = func.view();
        let entry_br = must_ok_msg(u32::try_from(view.terminator(entry)), "entry br fits u32");
        let sym = Symbol::of_name("x86_64::bpg2_diamond");

        let prof_favor_a: Bpg2Profile = Bpg2Profile::new_in(
            &[BranchEntropyEntry {
                body: sym.0,
                br_inst: entry_br,
                taken: 9_950,
                not_taken: 50,
                mispredicts: 10,
            }],
            &[],
            alloc,
        );
        let prof_favor_b: Bpg2Profile = Bpg2Profile::new_in(
            &[BranchEntropyEntry {
                body: sym.0,
                br_inst: entry_br,
                taken: 50,
                not_taken: 9_950,
                mispredicts: 10,
            }],
            &[],
            alloc,
        );

        let em_a = must_ok_msg(emit_opt_x64_with_bpg2(
            view,
            &NoNames,
            CallMode::DirectBl,
            0,
            Some((prof_favor_a.as_view(), Bpg2BodyKey::from(sym))),
            alloc,
        ), "x64 emit favoring arm_a succeeds");
        let em_b = must_ok_msg(emit_opt_x64_with_bpg2(
            view,
            &NoNames,
            CallMode::DirectBl,
            0,
            Some((prof_favor_b.as_view(), Bpg2BodyKey::from(sym))),
            alloc,
        ), "x64 emit favoring arm_b succeeds");
        prof_favor_b.drop_with(alloc);
        prof_favor_a.drop_with(alloc);

        let tag_a = 0x1357_2469u32.to_le_bytes();
        let tag_b = 0x2469_1357u32.to_le_bytes();
        let find_tag = |code: &[u8], tag: [u8; 4]| -> usize {
            code.windows(4)
                .position(|w| w == tag)
                .unwrap_or_else(|| panic!("missing x86-64 immediate tag {tag:02x?} in emitted code"))
        };

        let a_pos_a = find_tag(&em_a.code, tag_a);
        let a_pos_b = find_tag(&em_a.code, tag_b);
        assert!(
            a_pos_a < a_pos_b,
            "BPG2 favoring then-arm must emit arm_a (byte {a_pos_a}) before arm_b (byte {a_pos_b})"
        );

        let b_pos_a = find_tag(&em_b.code, tag_a);
        let b_pos_b = find_tag(&em_b.code, tag_b);
        assert!(
            b_pos_b < b_pos_a,
            "BPG2 favoring else-arm must emit arm_b (byte {b_pos_b}) before arm_a (byte {b_pos_a})"
        );
        assert_ne!(em_a.code.as_slice(), em_b.code.as_slice());

        // Callback entry point produces identical bytes to BPG2 entry point.
        let cb_favor_b = |src: usize, then_tgt: usize| -> Option<(u64, u64)> {
            if src == 0 && then_tgt == 1 { Some((50, 9_950)) } else { None }
        };
        let em_cb = must_ok_msg(emit_opt_x64_with_pgo(
            view,
            &NoNames,
            CallMode::DirectBl,
            0,
            Some(&cb_favor_b),
            alloc,
        ), "x64 emit_with_pgo succeeds");
        assert_eq!(em_cb.code.as_slice(), em_b.code.as_slice());
    }

    /// Rule 23 causal proof: x86-64 `fast_mode: true` (`EmitProfile::Fast`) MUST take `O(V + E)`
    /// RPO block layout (`compute_fast_block_layout`), skip multi-instruction ISLE pattern fusion,
    /// and emit valid sealed SysV64 & Win64 machine code across all 3 `EmitProfile`s.
    #[test]
    fn x64_fast_mode_uses_rpo_layout_and_emits_valid_code() {
        let alloc = test_alloc();

        for conv in [Conv::SysV64, Conv::Win64] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                conv,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            let slot = b.slot(8, 3, SlotKind::Temp);

            b.begin(entry);
            let n = b.param(Ty::I64);
            let seed = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let one = b.iconst(Ty::I64, 1);
            let two = b.iconst(Ty::I64, 2);
            let sptr = b.slot_addr(slot);
            b.store(Flags::NONE, seed, sptr, 0, MemAttrs::aligned(3));
            b.jump((header, &[zero, seed]));

            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cond = b.icmp(blaze_lir::IntCond::Slt, i, n);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let base = b.load(Ty::I64, Flags::NONE, sptr, 0, MemAttrs::aligned(3));
            let sh = b.binary(Op::Shl, Flags::NONE, i, two);
            let mixed = b.binary(Op::Add, Flags::NONE, base, sh);
            let next_acc = b.binary(Op::Add, Flags::NONE, acc, mixed);
            let next_i = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((header, &[next_i, next_acc]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);

            let func = must_ok_msg(b.finish_verified(), "x86-64 fast_mode loop LIR verifies");

            let (em_fast, st_fast) = must_ok_msg(emit_opt_x64_with_stats(
                func.view(),
                &NoNames,
                CallMode::GotSlot,
                Machine::X64_LEVEL,
                true,
                alloc,
            ), "x86-64 fast_mode emit must succeed");
            let (em_opt, st_opt) = must_ok_msg(emit_opt_x64_with_stats(
                func.view(),
                &NoNames,
                CallMode::GotSlot,
                Machine::X64_LEVEL,
                false,
                alloc,
            ), "x86-64 opt emit must succeed");

            assert_eq!(st_fast.fast_layout_hits, 1, "{conv:?} fast_mode must take compute_fast_block_layout");
            assert_eq!(st_fast.exttsp_layout_hits, 0, "{conv:?} fast_mode must skip Ext-TSP");
            assert_eq!(st_fast.pattern_fusion_skipped, 1, "{conv:?} fast_mode must skip pattern fusion");

            assert_eq!(st_opt.fast_layout_hits, 0, "{conv:?} opt mode must use Ext-TSP");
            assert_eq!(st_opt.exttsp_layout_hits, 1, "{conv:?} opt mode must hit compute_block_layout");
            assert_eq!(st_opt.pattern_fusion_skipped, 0, "{conv:?} opt mode must run pattern fusion");

            assert!(!em_fast.code.is_empty());
            assert!(!em_opt.code.is_empty());
            assert!(blaze_tier::record::seal(em_fast).is_ok(), "{conv:?} fast_mode record must seal");
            assert!(blaze_tier::record::seal(em_opt).is_ok(), "{conv:?} opt record must seal");

            if conv == Conv::SysV64 {
                let linux_x64 = Machine {
                    arch: blaze_tier::Arch::X86_64,
                    os: blaze_tier::Os::Linux,
                    features: Machine::X64_LEVEL,
                };
                for profile in [crate::EmitProfile::Fast, crate::EmitProfile::MidOpt, crate::EmitProfile::Opt] {
                    let (rec, insts, _) = crate::emit_opt_record_with_profile(
                        func.verified(),
                        &NoNames,
                        &RoutinePlaces::NONE,
                        linux_x64,
                        profile,
                        &[],
                        alloc,
                    )
                    .unwrap_or_else(|e| panic!("x86-64 {profile:?} record emit failed: {e:?}"));
                    assert!(insts > 0, "x86-64 {profile:?} must emit non-empty code");
                    assert!(blaze_tier::record::seal(rec).is_ok(), "x86-64 {profile:?} record must seal");
                }
            }
        }
    }

    #[test]
    fn ordinary_i1_memory_masks_the_loaded_byte_before_store() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(Ty::PTR);
        let bit = b.load(Ty::I1, Flags::NONE, p, 0, MemAttrs::aligned(0));
        b.store(Flags::NONE, bit, p, 1, MemAttrs::aligned(0));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_verified(), "ordinary i1 memory LIR verifies");
        let emitted = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "i1 memory emits");
        let expected = [
            0x44, 0x0f, 0xb6, 0x07, // movzx r8d, byte ptr [rdi]
            0x41, 0x83, 0xe0, 0x01, // and r8d, 1
            0x44, 0x88, 0x47, 0x01, // mov byte ptr [rdi + 1], r8b
        ];
        assert!(emitted.code.windows(expected.len()).any(|w| w == expected));
    }

    #[test]
    fn x64_opt_does_not_memsib_fuse_i128_or_vector_loads_and_stores() {
        let alloc = test_alloc();

        // 1. `i128` store & load via `ptr_add(base, shl(idx, 4))` (e.g. `core::array::try_from_fn`).
        //    x86-64 SIB only supports scales 1/2/4/8 (`scale_log2 <= 3`) and `i128` load/store
        //    does not emit `MemSib`, so `ptr_add` must stay materialized instead of `X64_SKIP_EMIT`.
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::SysV64,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I128)],
            &[Param::of(Ty::I128)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        let idx = b.param(Ty::I64);
        let val = b.param(Ty::I128);
        let four = b.iconst(Ty::I64, 4);
        let off_s = b.binary(Op::Shl, Flags::NONE, idx, four);
        let p_s = b.ptr_add(Flags::NONE, base, off_s);
        b.store(Flags::NONE, val, p_s, 0, MemAttrs::aligned(4));
        let off_l = b.binary(Op::Shl, Flags::NONE, idx, four);
        let p_l = b.ptr_add(Flags::NONE, base, off_l);
        let loaded = b.load(Ty::I128, Flags::NONE, p_l, 0, MemAttrs::aligned(4));
        b.ret(&[loaded]);
        let func = must_ok_msg(b.finish_verified(), "i128 scaled ptr_add LIR verifies");
        let em = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, alloc), "x86-64 opt emit must handle i128 scaled ptr_add without skipping ptr_add");
        assert!(blaze_tier::record::seal(em).is_ok());

        // 2. `vec64` (`<2 x i32>`, scale 3) and `vec128` (`<4 x i32>`, scale 4) scaled `ptr_add`.
        for (vty, shift_bits, align_log2) in [
            (must_some_msg(Ty::vector(Scalar::I32, 2), "v2i32"), 3u128, 3u8),
            (must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32"), 4u128, 4u8),
        ] {
            let mut vb = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let vsig = vb.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[],
            );
            vb.set_signature(vsig);
            let ve = vb.create_block(BlockKind::Normal);
            vb.begin(ve);
            let src = vb.param(Ty::PTR);
            let dst = vb.param(Ty::PTR);
            let vi = vb.param(Ty::I64);
            let sh = vb.iconst(Ty::I64, shift_bits);
            let o1 = vb.binary(Op::Shl, Flags::NONE, vi, sh);
            let ps = vb.ptr_add(Flags::NONE, src, o1);
            let v = vb.load(vty, Flags::NONE, ps, 0, MemAttrs::aligned(align_log2));
            let o2 = vb.binary(Op::Shl, Flags::NONE, vi, sh);
            let pd = vb.ptr_add(Flags::NONE, dst, o2);
            vb.store(Flags::NONE, v, pd, 0, MemAttrs::aligned(align_log2));
            vb.ret(&[]);
            let vfunc = must_ok_msg(vb.finish_verified(), "vector scaled ptr_add LIR verifies");
            let vem = must_ok_msg(emit_opt_x64(vfunc.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, alloc), "x86-64 opt emit must handle vector scaled ptr_add without skipping ptr_add");
            assert!(blaze_tier::record::seal(vem).is_ok());
        }
    }

    #[test]
    fn x64_opt_emits_i128_overflow_bitrev_float_convs_and_frem() {
        let alloc = test_alloc();

        // 1. All 6 128-bit overflow ops (`{ i128, i1 }`) + `project(0)` + `project(1)`.
        for op in [
            Op::UaddOverflow,
            Op::SaddOverflow,
            Op::UsubOverflow,
            Op::SsubOverflow,
            Op::UmulOverflow,
            Op::SmulOverflow,
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::SysV64,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128), Param::of(Ty::PTR)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I128);
            let bv = b.param(Ty::I128);
            let flag_ptr = b.param(Ty::PTR);
            let pair = b.overflow(op, a, bv);
            let val = b.project(pair, 0);
            let ovf = b.project(pair, 1);
            let ovf8 = b.convert(Op::Zext, Flags::NONE, Ty::I8, ovf);
            b.store(Flags::NONE, ovf8, flag_ptr, 0, MemAttrs::aligned(0));
            b.ret(&[val]);
            let func = must_ok_msg(b.finish_verified(), "i128 overflow LIR verifies");
            let em = emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, alloc)
                .unwrap_or_else(|e| panic!("x86-64 opt emit failed for i128 {op:?}: {e:?}"));
            assert!(blaze_tier::record::seal(em).is_ok());
        }

        // 2. `i128` `Bitrev`, `SitoFp`/`UitoFp` from `i128`, `FptoSi`/`FptoUi` to `i128`, and `Frem`.
        for fp in [Ty::F32, Ty::F64] {
            for (i2f, f2i) in [(Op::SitoFp, Op::FptoSi), (Op::UitoFp, Op::FptoUi)] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::SysV64,
                    Variadic::No,
                    &[Param::of(Ty::I128), Param::of(fp)],
                    &[Param::of(Ty::I128)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(Ty::I128);
                let d = b.param(fp);
                let rev = b.unary(Op::Bitrev, Flags::NONE, x);
                let f = b.convert(i2f, Flags::NONE, fp, rev);
                let rem = b.binary(Op::Frem, Flags::NONE, f, d);
                let back = b.convert(f2i, Flags::NONE, Ty::I128, rem);
                b.ret(&[back]);
                let func = must_ok_msg(b.finish_verified(), "i128 conv + frem LIR verifies");
                let em = emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, alloc)
                    .unwrap_or_else(|e| panic!("x86-64 opt emit failed for {fp:?} {i2f:?}/{f2i:?}: {e:?}"));
                assert!(blaze_tier::record::seal(em).is_ok());
            }
        }
    }

    #[test]
    fn x64_opt_emits_naked_asm_with_sym_and_local_labels() {
        use blaze_lir::builder::{AsmOperand, AsmPiece, RegKind};
        use blaze_lir::func::{AsmOperandKind, AsmRec, FnAttrs};

        struct OneSym;
        impl Names for OneSym {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::Symbol(Symbol([0x42; 32]))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> blaze_tier::RoutinePlaces {
                blaze_tier::RoutinePlaces::NONE
            }
        }

        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        b.set_attrs(FnAttrs(FnAttrs::NAKED));
        let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let callee = b.reference(RefKind::Func, 0);
        let op = AsmOperand { kind: AsmOperandKind::Sym, reg: "", reg_kind: RegKind::Class, aux: callee.0 };
        let asm_id = b.asm_block(
            &[
                AsmPiece::Text("test rdi, rdi\njz 2f\ncall "),
                AsmPiece::Operand { index: 0, modifier: None },
                AsmPiece::Text("\nret\n2:\nxor eax, eax\nret"),
            ],
            &[op],
            AsmRec::NAKED | AsmRec::NORETURN,
            "",
        );
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _p0 = b.param(Ty::I64);
        b.asm(asm_id, Ty::NONE, &[]);
        b.unreachable();
        let func = must_ok_msg(b.finish_verified(), "naked x64 LIR verifies");

        for (mode, want_kind) in [
            (CallMode::DirectBl, blaze_tier::RelocKind::Pc32),
            (CallMode::GotSlot, blaze_tier::RelocKind::GotPc32),
        ] {
            let em = must_ok_msg(emit_opt_x64(func.view(), &OneSym, mode, Machine::X64_LEVEL, alloc), "naked x86-64 fn must emit bare instructions without prologue");
            assert!(em.is_x86_64);
            assert!(em.unwind.is_empty(), "naked fn emits no unwind rows");
            // First instruction must be `test rdi, rdi` (`48 85 ff`), never `push rbp` (`55`).
            assert_eq!(&em.code[..3], &[0x48, 0x85, 0xff]);
            assert_eq!(em.relocs.len(), 1);
            assert_eq!(em.relocs[0].kind, want_kind);
            assert_eq!(em.relocs[0].addend, -4);
            assert_eq!(em.targets.len(), 2);
            assert_eq!(
                em.targets[super::to_idx(em.relocs[0].target)],
                blaze_code::record::Target { space: blaze_code::record::Space::Func, symbol: Symbol([0x42; 32]) }
            );
            assert!(em.targets.iter().any(|target|
                target.space == blaze_code::record::Space::WeakOutside
                    && target.symbol == Symbol::of_name("__blaze_x86_64_impure_asm")
            ));

            let em_c = must_ok_msg(emit_opt_x64(func.view(), &OneCName("blaze_naked_callee"), mode, Machine::X64_LEVEL, alloc), "naked x86-64 fn with C sym emits");
            blaze_tier::record::seal(em_c).unwrap_or_else(|e| panic!("seal failed for {mode:?}: {e:?}"));
        }
    }

    #[test]
    fn emits_avx2_vpmovx_for_vector_zext_sext_and_trunc() {
        let alloc = test_alloc();
        // Covers `blaze_columns::enc::bits::unpack` (`Simd<u32, 4>::cast::<u64>()` -> `v4i32` Zext `v4i64`)
        // plus sibling 128->256 widening `Zext`/`Sext` (`vpmov[sz]x*`) and 256->128 narrowing `Trunc`.
        let widen_cases: &[(Scalar, Scalar, u32, Op, u8)] = &[
            (Scalar::I32, Scalar::I64, 4, Op::Zext, 0x35), // vpmovzxdq ymm, xmm
            (Scalar::I32, Scalar::I64, 4, Op::Sext, 0x25), // vpmovsxdq ymm, xmm
            (Scalar::I16, Scalar::I32, 8, Op::Zext, 0x33), // vpmovzxwd ymm, xmm
            (Scalar::I16, Scalar::I32, 8, Op::Sext, 0x23), // vpmovsxwd ymm, xmm
            (Scalar::I8, Scalar::I16, 16, Op::Zext, 0x30), // vpmovzxbw ymm, xmm
            (Scalar::I8, Scalar::I16, 16, Op::Sext, 0x20), // vpmovsxbw ymm, xmm
        ];
        for &(src_s, dst_s, lanes, op, want_opc) in widen_cases {
            let src_ty = must_some_msg(Ty::vector(src_s, lanes), "src vec");
            let dst_ty = must_some_msg(Ty::vector(dst_s, lanes), "dst vec");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p_in = b.param(Ty::PTR);
            let p_out = b.param(Ty::PTR);
            let v = b.load(src_ty, Flags::NONE, p_in, 0, MemAttrs::aligned(4));
            let widened = b.convert(op, Flags::NONE, dst_ty, v);
            b.store(Flags::NONE, widened, p_out, 0, MemAttrs::aligned(5));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_verified(), "widen LIR verifies");

            let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                .unwrap_or_else(|e| panic!("AVX2 {op:?} {src_ty:?}->{dst_ty:?} failed: {e:?}"));
            assert!(
                has_vex3(&em.code, 2, false, true, want_opc),
                "expected VEX.256.66.0F38 {want_opc:#x} for {op:?} {src_ty:?}->{dst_ty:?}, code={:02x?}",
                em.code.as_slice()
            );
            assert!(
                em.code.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]),
                "expected vzeroupper for YMM {op:?}"
            );
        }

        // Narrowing `Trunc` (`v4i64 -> v4i32`) under AVX2.
        let v4i64 = must_some_msg(Ty::vector(Scalar::I64, 4), "v4i64");
        let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p_in = b.param(Ty::PTR);
        let p_out = b.param(Ty::PTR);
        let v = b.load(v4i64, Flags::NONE, p_in, 0, MemAttrs::aligned(5));
        let narrow = b.convert(Op::Trunc, Flags::NONE, v4i32, v);
        b.store(Flags::NONE, narrow, p_out, 0, MemAttrs::aligned(4));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_verified(), "trunc LIR verifies");
        must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc), "AVX2 Trunc v4i64->v4i32 must emit cleanly");

        // 64-bit -> 128-bit & 64-bit -> 256-bit widening `Zext`/`Sext` (`vpmov[sz]x*` reads low 64 bits).
        let widen64_cases: &[(Scalar, Scalar, u32, Op, bool, u8)] = &[
            (Scalar::I8, Scalar::I16, 8, Op::Zext, false, 0x30),
            (Scalar::I8, Scalar::I16, 8, Op::Sext, false, 0x20),
            (Scalar::I16, Scalar::I32, 4, Op::Zext, false, 0x33),
            (Scalar::I32, Scalar::I64, 2, Op::Zext, false, 0x35),
            (Scalar::I8, Scalar::I32, 8, Op::Zext, true, 0x31),
            (Scalar::I16, Scalar::I64, 4, Op::Sext, true, 0x24),
        ];
        for &(src_s, dst_s, lanes, op, want_l256, want_opc) in widen64_cases {
            let src_ty = must_some_msg(Ty::vector(src_s, lanes), "src vec64");
            let dst_ty = must_some_msg(Ty::vector(dst_s, lanes), "dst vec");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p_in = b.param(Ty::PTR);
            let p_out = b.param(Ty::PTR);
            let v = b.load(src_ty, Flags::NONE, p_in, 0, MemAttrs::aligned(3));
            let widened = b.convert(op, Flags::NONE, dst_ty, v);
            b.store(Flags::NONE, widened, p_out, 0, MemAttrs::aligned(if want_l256 { 5 } else { 4 }));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_verified(), "widen64 LIR verifies");
            let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                .unwrap_or_else(|e| panic!("AVX2 64-bit {op:?} {src_ty:?}->{dst_ty:?} failed: {e:?}"));
            assert!(
                has_vex3(&em.code, 2, false, want_l256, want_opc),
                "expected VEX.{}.66.0F38 {want_opc:#x} for {op:?} {src_ty:?}->{dst_ty:?}",
                if want_l256 { 256 } else { 128 }
            );
        }
    }

    #[test]
    fn emits_x64_vector_saturating_insert_fp_and_reduces() {
        let alloc = test_alloc();

        // 1. Vector saturating add/sub (`UaddSat`/`SaddSat`/`UsubSat`/`SsubSat`) across i8/i16 (SSE2 & AVX2)
        //    plus i32 unsigned saturating add/sub (AVX2) and combined with `llvm.x86.avx2.pshuf.b`
        //    (the exact `blaze_lex::utf8::first_invalid_avx2` pattern!).
        let sat_cases: &[(Scalar, u32, Op, u8, bool)] = &[
            (Scalar::I8, 16, Op::UaddSat, 0xdc, false),
            (Scalar::I8, 32, Op::UaddSat, 0xdc, true),
            (Scalar::I8, 16, Op::SaddSat, 0xec, false),
            (Scalar::I8, 32, Op::SaddSat, 0xec, true),
            (Scalar::I8, 16, Op::UsubSat, 0xd8, false),
            (Scalar::I8, 32, Op::UsubSat, 0xd8, true),
            (Scalar::I8, 16, Op::SsubSat, 0xe8, false),
            (Scalar::I8, 32, Op::SsubSat, 0xe8, true),
            (Scalar::I16, 8, Op::UaddSat, 0xdd, false),
            (Scalar::I16, 16, Op::UaddSat, 0xdd, true),
            (Scalar::I16, 8, Op::SaddSat, 0xed, false),
            (Scalar::I16, 16, Op::SaddSat, 0xed, true),
            (Scalar::I16, 8, Op::UsubSat, 0xd9, false),
            (Scalar::I16, 16, Op::UsubSat, 0xd9, true),
            (Scalar::I16, 8, Op::SsubSat, 0xe9, false),
            (Scalar::I16, 16, Op::SsubSat, 0xe9, true),
        ];
        for &(scalar, lanes, op, want_opc, l256) in sat_cases {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "sat vec ty");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let po = b.param(Ty::PTR);
            let va = b.load(vty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(vty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let res = b.binary(op, Flags::NONE, va, vb);
            b.store(Flags::NONE, res, po, 0, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_verified(), "sat LIR verifies");

            // AVX2 (`X64_LEVEL`) encoding check.
            let em_avx = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                .unwrap_or_else(|e| panic!("AVX2 {op:?} {vty:?} failed: {e:?}"));
            assert!(
                has_vex3(&em_avx.code, 1, false, l256, want_opc),
                "expected VEX.{}.66.0F {want_opc:#x} for {op:?} {vty:?}",
                if l256 { 256 } else { 128 }
            );
            assert!(blaze_tier::record::seal(em_avx).is_ok());

            // Baseline SSE2 (`features = 0`) for 128-bit vectors.
            if !l256 {
                let em_sse = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .unwrap_or_else(|e| panic!("SSE2 {op:?} {vty:?} failed: {e:?}"));
                assert!(
                    em_sse.code.windows(2).any(|w| w == [0x0f, want_opc]),
                    "expected SSE2 0F {want_opc:#x} for {op:?} {vty:?}"
                );
                assert!(blaze_tier::record::seal(em_sse).is_ok());
            }
        }

        // AVX2 `i32` unsigned saturating add/sub (`vpminud`/`vpmaxud`) for 128-bit & 256-bit.
        for (lanes, l256) in [(4u32, false), (8, true)] {
            let vty = must_some_msg(Ty::vector(Scalar::I32, lanes), "v32");
            for (op, want_0f38) in [(Op::UaddSat, 0x3bu8), (Op::UsubSat, 0x3fu8)] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let pa = b.param(Ty::PTR);
                let pb = b.param(Ty::PTR);
                let po = b.param(Ty::PTR);
                let va = b.load(vty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
                let vb = b.load(vty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
                let res = b.binary(op, Flags::NONE, va, vb);
                b.store(Flags::NONE, res, po, 0, MemAttrs::aligned(0));
                b.ret(&[]);
                let func = must_ok_msg(b.finish_verified(), "i32 sat LIR verifies");
                let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                    .unwrap_or_else(|e| panic!("AVX2 {op:?} {vty:?} failed: {e:?}"));
                assert!(has_vex3(&em.code, 2, false, l256, want_0f38));
                assert!(blaze_tier::record::seal(em).is_ok());
            }
        }

        // Keep the lexer shuffle/saturating subtract pair even with a scalarized consumer.
        for mixed in [false, true] {
            let v32 = must_some_msg(Ty::vector(Scalar::I8, 32), "v32i8");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let isig = b.sig(Conv::C, Variadic::No, &[Param::of(v32), Param::of(v32)], &[Param::of(v32)]);
            let pshufb = b.intrinsic("llvm.x86.avx2.pshuf.b", isig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pt = b.param(Ty::PTR);
            let pi = b.param(Ty::PTR);
            let po = b.param(Ty::PTR);
            let vt = b.load(v32, Flags::NONE, pt, 0, MemAttrs::aligned(0));
            let vi = b.load(v32, Flags::NONE, pi, 0, MemAttrs::aligned(0));
            let shuf = b.target_intrinsic(pshufb, &[vt, vi]);
            let sat = b.binary(Op::UsubSat, Flags::NONE, shuf, vi);
            b.store(Flags::NONE, sat, po, 0, MemAttrs::aligned(0));
            if mixed {
                let product = b.convert(Op::ReduceMul, Flags::NONE, Ty::I8, sat);
                b.store(Flags::NONE, product, po, 32, MemAttrs::aligned(0));
            }
            b.ret(&[]);
            let func = must_ok_msg(b.finish_verified(), "utf8 avx2 pattern verifies");
            let machine = Machine { arch: crate::Arch::X86_64, os: blaze_tier::Os::Linux, features: Machine::X64_LEVEL };
            assert_eq!(crate::opt::x64_lanes_needed(&func.view(), machine), mixed);
            let legal;
            let view = if mixed {
                legal = must_ok_msg(crate::opt::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc), "vector intrinsic with a scalarized consumer").0;
                legal.view()
            } else {
                func.view()
            };
            let em = must_ok_msg(emit_opt_x64(view, &NoNames, CallMode::DirectBl, machine.features, alloc), "vpshufb + UsubSat <32 x i8> must emit cleanly");
            assert!(has_vex3(&em.code, 2, false, true, 0x00), "expected vpshufb ymm");
            assert!(has_vex3(&em.code, 1, false, true, 0xd8), "expected vpsubusb ymm");
            assert!(blaze_tier::record::seal(em).is_ok());
        }

        // 2. Packing boundaries cover low-half XMM through full ZMM lanes.
        for (scalar, lanes, lane) in [
            (Scalar::I32, 2, 1),
            (Scalar::I8, 16u32, 13u32),
            (Scalar::I32, 4, 2),
            (Scalar::I64, 4, 3),
            (Scalar::I32, 16, 15),
            (Scalar::F32, 4, 1),
            (Scalar::F64, 4, 2),
        ] {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "insert vec");
            let sty = Ty::scalar(scalar);
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(sty), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pin = b.param(Ty::PTR);
            let sval = b.param(sty);
            let pout = b.param(Ty::PTR);
            let v = b.load(vty, Flags::NONE, pin, 0, MemAttrs::aligned(0));
            let ins = b.insert(v, sval, lane);
            b.store(Flags::NONE, ins, pout, 0, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_verified(), "insert LIR verifies");
            let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL | Machine::AVX512, alloc)
                .unwrap_or_else(|e| panic!("Op::Insert {vty:?} lane {lane} failed: {e:?}"));
            assert!(blaze_tier::record::seal(em).is_ok());
        }

        // 3. Vector FP `Fdiv`, `Sqrt`, `Fneg`, `Fabs` on 128-bit & 256-bit `f32`/`f64`.
        for (scalar, lanes, l256) in [(Scalar::F32, 4u32, false), (Scalar::F64, 2, false), (Scalar::F32, 8, true), (Scalar::F64, 4, true)] {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "fp vec");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let po = b.param(Ty::PTR);
            let va = b.load(vty, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(vty, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let d = b.binary(Op::Fdiv, Flags::NONE, va, vb);
            let a = b.unary(Op::Fabs, Flags::NONE, d);
            let s = b.unary(Op::Sqrt, Flags::NONE, a);
            let n = b.unary(Op::Fneg, Flags::NONE, s);
            b.store(Flags::NONE, n, po, 0, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_verified(), "vec fp LIR verifies");
            let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                .unwrap_or_else(|e| panic!("AVX2 vec FP {vty:?} failed: {e:?}"));
            assert!(em.code.contains(&0x5e), "expected vdivps/vdivpd opcode 0x5e");
            assert!(em.code.contains(&0x51), "expected vsqrtps/vsqrtpd opcode 0x51");
            assert!(blaze_tier::record::seal(em).is_ok());
            if !l256 {
                let em_sse = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .unwrap_or_else(|e| panic!("SSE2 vec FP {vty:?} failed: {e:?}"));
                assert!(blaze_tier::record::seal(em_sse).is_ok());
            }
        }

        // 4. Vector `ReduceUmin`, `ReduceUmax`, `ReduceSmin`, `ReduceSmax` across i8/i16/i32 (128 & 256-bit).
        for (scalar, lanes) in [(Scalar::I8, 16u32), (Scalar::I8, 32), (Scalar::I16, 8), (Scalar::I16, 16), (Scalar::I32, 4), (Scalar::I32, 8)] {
            let vty = must_some_msg(Ty::vector(scalar, lanes), "red vec");
            let sty = Ty::scalar(scalar);
            for op in [Op::ReduceUmin, Op::ReduceUmax, Op::ReduceSmin, Op::ReduceSmax] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(sty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let pin = b.param(Ty::PTR);
                let v = b.load(vty, Flags::NONE, pin, 0, MemAttrs::aligned(0));
                let r = b.convert(op, Flags::NONE, sty, v);
                b.ret(&[r]);
                let func = must_ok_msg(b.finish_verified(), "reduce LIR verifies");
                let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                    .unwrap_or_else(|e| panic!("AVX2 {op:?} {vty:?} failed: {e:?}"));
                assert!(blaze_tier::record::seal(em).is_ok());
            }
        }

        // 5. A scalar intrinsic cannot hide ReduceMul. The input adds remain
        //    packed even when the second add needs two native registers.
        for (features, lanes, split) in [(Machine::X64_LEVEL, 8, false), (Machine::X64_LEVEL, 8, true), (0, 4, true)] {
            use blaze_tier::Tier as _;
            let native = must_some_msg(Ty::vector(Scalar::I32, lanes), "native i32 vector");
            let wide = must_some_msg(Ty::vector(Scalar::I32, lanes * 2), "double-width i32 vector");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let psig = b.sig(Conv::C, Variadic::No, &[], &[]);
            let pause = b.intrinsic("llvm.x86.sse2.pause", psig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pin = b.param(Ty::PTR);
            b.target_intrinsic(pause, &[]);
            let v = b.load(native, Flags::NONE, pin, 0, MemAttrs::aligned(0));
            let sum = b.binary(Op::Add, Flags::NONE, v, v);
            let prod = b.convert(Op::ReduceMul, Flags::NONE, Ty::I32, sum);
            if split {
                let w = b.load(wide, Flags::NONE, pin, 0, MemAttrs::aligned(0));
                let doubled = b.binary(Op::Add, Flags::NONE, w, w);
                b.store(Flags::NONE, doubled, pin, 0, MemAttrs::aligned(0));
            }
            b.ret(&[prod]);
            let func = must_ok_msg(b.finish_verified(), "scalar intrinsic + reduce_mul verifies");
            let x64_mach = Machine { arch: crate::Arch::X86_64, os: blaze_tier::Os::Linux, features };
            assert!(
                crate::opt::x64_lanes_needed(&func.view(), x64_mach),
                "scalar TargetIntrinsic must NOT disable x64_lanes_needed for unsupported ReduceMul"
            );
            let (legal, _) = must_ok_msg(crate::opt::x64_legalized(func.view(), &RoutinePlaces::NONE, x64_mach, alloc), "mixed vector legalization");
            let view = legal.view();
            assert!(!crate::opt::x64_lanes_needed(&view, x64_mach));
            assert_eq!(
                (0..view.len()).filter(|&i| view.op(i) == Op::Add && super::ty_at(view.tys, i) == native).count(),
                if split { 3 } else { 1 },
            );
            assert!((0..view.len()).any(|i| view.op(i) == Op::TargetIntrinsic));
            assert!((0..view.len()).all(|i| view.op(i) != Op::ReduceMul));
            let em = must_ok_msg(crate::opt::Optimizer::standalone()
                .emit(func.verified(), &NoNames, x64_mach, alloc), "Optimizer must legalize ReduceMul despite scalar pause TargetIntrinsic");
            assert!(blaze_tier::record::seal(em).is_ok());
        }
    }

    #[test]
    fn stack_restore_and_unused_dyn_alloca_are_emitted_by_exhaustive_side_effect_classifier() {
        let alloc = test_alloc();
        // Causal regression: `Op::StackRestore` returns `Ty::NONE` (`X64Loc::None`) and was
        // previously skipped silently because `has_side_effect` omitted `Op::StackRestore` / `Op::DynAlloca`.
        assert!(super::x64_op_properties(Op::StackRestore).1);
        assert!(super::x64_op_properties(Op::DynAlloca).1);
        assert!(super::x64_op_properties(Op::Frem).1);
        assert!(!super::x64_op_properties(Op::Add).1);

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let saved = b.stack_save();
        b.stack_restore(saved);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_verified(), "stack_save + stack_restore LIR verifies");
        let em = must_ok_msg(emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc), "x86-64 must emit stack_save + stack_restore");
        // `mov rsp, <reg>` is `[0x48 | 0x4c, 0x89, modrm]` with `(modrm & 0xc7) == 0xc4`.
        let has_mov_rsp_from_reg = em.code.windows(3).any(|w| {
            (w[0] == 0x48 || w[0] == 0x4c) && w[1] == 0x89 && (w[2] & 0xc7) == 0xc4
        });
        assert!(
            has_mov_rsp_from_reg,
            "Op::StackRestore must emit `mov rsp, <saved>` (not be skipped as dead X64Loc::None)"
        );
        let em_code_len = em.code.len();
        assert!(blaze_tier::record::seal(em).is_ok());

        // Also verify `Op::DynAlloca` with unused result pointer still emits its probe loop.
        let mut b2 = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        b2.set_signature(sig2);
        let entry2 = b2.create_block(BlockKind::Normal);
        b2.begin(entry2);
        let sz = b2.param(Ty::I64);
        let saved2 = b2.stack_save();
        let align = b2.iconst(Ty::I64, 16);
        let _unused_ptr = b2.dyn_alloca(sz, align);
        b2.stack_restore(saved2);
        b2.ret(&[]);
        let func2 = must_ok_msg(b2.finish_verified(), "unused dyn_alloca + stack_restore verifies");
        let em2 = must_ok_msg(emit_opt_x64(func2.view(), &NoNames, CallMode::DirectBl, 0, alloc), "x86-64 must emit unused dyn_alloca + stack_restore");
        assert!(em2.code.len() > em_code_len, "unused DynAlloca must still be emitted");
        assert!(blaze_tier::record::seal(em2).is_ok());
    }

    #[test]
    fn linear_backedge_liveness_segtree_and_two_cursor_call_crossing_preserve_callee_saved_gprs() {
        let alloc = test_alloc();
        // Multi-loop function with a value defined before an outer loop and used inside an inner
        // loop across an external call — exercises the O(B) depth prefix sum, O(N + H log H)
        // backedge liveness segment tree, and O(1) amortized call-crossing cursors.
        let mut b = Builder::<Alloc<'static>, Full>::new_in(128, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let callee = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        let outer = b.create_block(BlockKind::Normal);
        let inner = b.create_block(BlockKind::Normal);
        let outer_latch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let bias = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((outer, &[zero, zero]));

        b.begin(outer);
        let i = b.param(Ty::I64);
        let acc_out = b.param(Ty::I64);
        b.jump((inner, &[zero, acc_out]));

        b.begin(inner);
        let j = b.param(Ty::I64);
        let acc_in = b.param(Ty::I64);
        let called = b.call(Flags::NONE, callee, callee_sig, &[acc_in]);
        let acc_step = b.binary(Op::Add, Flags::NONE, called, bias);
        let j_next = b.binary(Op::Add, Flags::NONE, j, one);
        let j_lt = b.icmp(blaze_lir::IntCond::Slt, j_next, n);
        b.br(Flags::NONE, j_lt, (inner, &[j_next, acc_step]), (outer_latch, &[acc_step]));

        b.begin(outer_latch);
        let acc_mid = b.param(Ty::I64);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        let i_lt = b.icmp(blaze_lir::IntCond::Slt, i_next, n);
        b.br(Flags::NONE, i_lt, (outer, &[i_next, acc_mid]), (exit, &[acc_mid]));

        b.begin(exit);
        let final_acc = b.param(Ty::I64);
        b.ret(&[final_acc]);

        let func = must_ok_msg(b.finish_verified(), "nested loop + call LIR verifies");
        let em = must_ok_msg(emit_opt_x64(func.view(), &OneCName("helper_fn"), CallMode::DirectBl, 0, alloc), "nested loop + call x86-64 emit must succeed");
        // Live values `n` and `bias` cross the inner-loop call and must save callee-saved GPRs!
        let unwind = must_some_msg(em.unwind_frame, "nested loop with call must emit unwind frame");
        assert_ne!(unwind.x_pairs, 0, "values live across loop call must allocate callee-saved GPRs");
        assert!(blaze_tier::record::seal(em).is_ok());
    }
}
