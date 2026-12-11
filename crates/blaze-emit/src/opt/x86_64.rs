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

use crate::Allocator;
use blaze_code::record::{Held, OWN_RELRO, Space, Symbol, Target, TrapKind, TrapRow};
use blaze_code::unwind::Frame;
use blaze_lir::{
    AtomicRmw, Block, Flags, FloatCond, IntCond, Op, Ordering, Ty, View,
    func::{BlockKind, Conv, IntrinsicId, ParamKind, ParamRec, RefId, RefKind, SigId},
};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, Vec, soa, with_brand};
use blaze_tier::{Emitted, Named, Names, Outside, Reloc, RelocKind, TierError, TierName};

use super::CallMode;
use super::bolt::{Bpg2BodyKey, Bpg2View};
use super::enc_x64::{
    self as x64, Cc, R8, R9, R10, R11, R12, R13, R14, R15, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP, XReg,
};
use super::layout::{compute_block_layout, compute_block_layout_with_pgo, compute_fast_block_layout};
use super::lir_helpers::{self, is_fp_ty, is_vec128_ty, is_vec256_ty, is_vec512_ty, is_vec_mask_ty};
use super::stack_protect::{self, LINUX_X86_64_CANARY_OFFSET, StackProtectorMode};
use super::release_opts::{MagicUdiv64, compute_magic_udiv64, dense_switch_plan, detect_tail_calls_x64};

/// `asm!` blocks (x86_64/asm.rs).
mod asm;

const TIER: TierName = TierName::Optimizer;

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
    let mut i = 0;
    while i < regs.len() {
        assert!(regs[i] < 16);
        mask |= 1u16 << regs[i];
        i += 1;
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

const XMM14: XReg = 14;
const XMM15: XReg = 15;

// Compile-time invariants locking both x86-64 ABI tables against scratch/caller/callee drift.
const _: () = {
    const RESERVED_GPRS: u16 = (1 << RSP) | (1 << RBP) | (1 << R10) | (1 << R11);
    const RESERVED_XMMS: u16 = (1 << XMM14) | (1 << XMM15);
    const SPECS: [&X64AbiSpec; 2] = [&SYSV64_ABI, &WIN64_ABI];
    let mut s = 0;
    while s < SPECS.len() {
        let spec = SPECS[s];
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
        assert!(spec.arg_gprs.len() >= 3);
        assert!(spec.c_routine_arg_gprs[0] == spec.arg_gprs[0]);
        assert!(spec.c_routine_arg_gprs[1] == spec.arg_gprs[1]);
        assert!(spec.c_routine_arg_gprs[2] == spec.arg_gprs[2]);
        s += 1;
    }
};

/// Maximum byte length for x86-64 `Optimizer`'s inline overlap-safe `Op::Memmove`.
const OPT_X64_MEMMOVE_INLINE_MOST: u64 = 32;
/// Maximum byte length for x86-64 `Optimizer`'s inline unrolled `Op::Memcpy` / `Op::Memset`.
const OPT_X64_BULK_INLINE_MOST: u64 = 64;

/// Supported x86-64 calling conventions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum X64Abi {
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
    fn of_conv(conv: Conv) -> Option<Self> {
        match conv {
            Conv::C | Conv::SysV64 => Some(Self::SysV64),
            Conv::Win64 => Some(Self::Win64),
            Conv::Aapcs
            | Conv::PreserveMost
            | Conv::BlazeResult
            | Conv::GpuVertex
            | Conv::GpuFragment
            | Conv::GpuKernel
            | Conv::GpuDevice => None,
        }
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
    const fn shadow_bytes(self) -> i32 {
        self.spec().shadow_bytes
    }

    /// `[rbp + incoming_stack_base + slot*8]` is the address of stacked incoming argument `slot`.
    #[inline]
    const fn incoming_stack_base(self) -> i32 {
        self.spec().incoming_stack_base
    }
}

/// Where one x86-64 argument is passed under `X64Abi`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum X64ArgLoc {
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
fn next_x64_arg(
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
    let is_fp = is_fp_ty(ty).is_some();
    let spec = abi.spec();
    match abi {
        X64Abi::SysV64 => {
            if kind == Some(ParamKind::Byval) {
                let (size, align_log2) = view.facts(param).map_or((0u32, 3u8), |f| (f.size, f.align.min(12)));
                let align = (1u32 << align_log2).max(8);
                *stack_bytes = stack_bytes.next_multiple_of(align);
                let off = *stack_bytes;
                *stack_bytes = stack_bytes.saturating_add(size.next_multiple_of(8));
                X64ArgLoc::SysVByval { stack_off: off, size }
            } else if is_i128_ty(ty) {
                if *gpr_idx + 2 <= spec.arg_gprs.len() {
                    let lo = spec.arg_gprs[*gpr_idx];
                    let hi = spec.arg_gprs[*gpr_idx + 1];
                    *gpr_idx += 2;
                    X64ArgLoc::GprPair(lo, hi)
                } else {
                    *stack_bytes = stack_bytes.next_multiple_of(16);
                    let off = *stack_bytes;
                    *stack_bytes = stack_bytes.saturating_add(16);
                    X64ArgLoc::StackPair(off)
                }
            } else if is_fp {
                if let Some(&reg) = spec.arg_fps.get(*fp_idx) {
                    *fp_idx += 1;
                    X64ArgLoc::Xmm(reg)
                } else {
                    let off = *stack_bytes;
                    *stack_bytes = stack_bytes.saturating_add(8);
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
                if param_idx < spec.arg_gprs.len() {
                    X64ArgLoc::Win64ByvalGpr { reg: spec.arg_gprs[param_idx], size, align }
                } else {
                    let off = *stack_bytes;
                    *stack_bytes = stack_bytes.saturating_add(8);
                    X64ArgLoc::Win64ByvalStack { stack_off: off, size, align }
                }
            } else if param_idx < spec.arg_gprs.len() {
                // Positional slots 0..4: slot `i` uses GPR[i] OR XMM[i], NOT independent counters!
                if is_fp {
                    X64ArgLoc::Xmm(spec.arg_fps[param_idx])
                } else {
                    X64ArgLoc::Gpr(spec.arg_gprs[param_idx])
                }
            } else {
                let off = *stack_bytes;
                *stack_bytes = stack_bytes.saturating_add(8);
                X64ArgLoc::Stack(off)
            }
        }
    }
}

/// Total stack argument bytes needed for `sig` under `abi` (excluding Win64's 32B shadow).
fn x64_stacked_bytes(view: &View<'_>, sig: blaze_lir::func::Sig<'_>, abi: X64Abi) -> u32 {
    let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
    for (idx, p) in sig.params.iter().enumerate() {
        let _ = next_x64_arg(view, abi, idx, p, &mut gi, &mut fi, &mut sb);
    }
    sb
}

/// Total stack argument bytes needed for a call/invoke instruction `inst` (including any
/// variadic arguments past `sig.params`).
fn x64_call_stacked_bytes(view: &View<'_>, inst: usize, sig: blaze_lir::func::Sig<'_>, abi: X64Abi) -> u32 {
    let at = to_idx(at_u32(view.data, inst));
    let args_at = if matches!(view.op(inst), Op::Invoke | Op::InvokeIndirect) { at + 5 } else { at + 3 };
    let argc = to_idx(at_u32(view.extra, args_at - 1));
    let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
    for idx in 0..argc {
        let av = at_u32(view.extra, args_at + idx);
        let synth = ParamRec { facts: 0, ty: ty_at(view.tys, to_idx(av)).0, ext: 0, kind: 0 };
        let p = sig.params.get(idx).unwrap_or(&synth);
        let _ = next_x64_arg(view, abi, idx, p, &mut gi, &mut fi, &mut sb);
    }
    sb
}

/// Total caller-local copy bytes needed for Win64 `ParamKind::Byval` arguments in `sig`.
fn x64_win64_byval_bytes(view: &View<'_>, sig: blaze_lir::func::Sig<'_>, abi: X64Abi) -> u64 {
    if abi != X64Abi::Win64 {
        return 0;
    }
    let mut cur = 0u64;
    for p in sig.params {
        if ParamKind::from_byte(p.kind) == Some(ParamKind::Byval) {
            if let Some(f) = view.facts(p) {
                let align = (1u64 << f.align.min(12)).max(16);
                cur = cur.next_multiple_of(align);
                cur = cur.saturating_add(u64::from(f.size));
            }
        }
    }
    cur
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
    let members = view.members(ty);
    if members.len() != 2 {
        return None;
    }
    let t0 = Ty(members[0]);
    let t1 = Ty(members[1]);
    if !is_supported_x64_scalar(t0) || t0 == Ty::NONE || !is_supported_x64_scalar(t1) || t1 == Ty::NONE {
        return None;
    }
    match (is_fp_ty(t0).is_some(), is_fp_ty(t1).is_some()) {
        (false, false) => Some(X64PairKind::GprGpr),
        (true, true) => Some(X64PairKind::XmmXmm),
        _ => Some(X64PairKind::Mixed),
    }
}

/// Whether `ty` is a 128-bit overflow result pair `{ i128, iN }` (`N <= 64`, typically `i1`).
fn is_x64_wide_ovf_pair(view: &View<'_>, ty: Ty) -> bool {
    if ty.compound_row().is_none() {
        return false;
    }
    let members = view.members(ty);
    if members.len() != 2 {
        return false;
    }
    let t0 = Ty(members[0]);
    let t1 = Ty(members[1]);
    is_i128_ty(t0) && t1.is_scalar() && t1.is_int() && t1.bits(64) <= 64
}

/// Whether a bulk memory instruction lowers to an external C runtime call (`memcpy`/`memset`/`memmove`/`memcmp`).
#[inline]
fn x64_bulk_needs_call(view: &View<'_>, inst: usize) -> bool {
    let op = view.op(inst);
    let at = to_idx(at_u32(view.data, inst));
    let len_v = to_idx(at_u32(view.extra, at + 2));
    let clen = extract_const_u64(view, len_v);
    match op {
        Op::Memcpy | Op::Memset => !clen.is_some_and(|n| n <= OPT_X64_BULK_INLINE_MOST),
        Op::Memmove => !clen.is_some_and(|n| n <= OPT_X64_MEMMOVE_INLINE_MOST),
        Op::Memcmp => !clen.is_some_and(|n| matches!(n, 0 | 1 | 2 | 4 | 8)),
        _ => false,
    }
}

#[inline]
fn to_idx<T>(n: T) -> usize
where
    usize: TryFrom<T>,
{
    usize::try_from(n).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of<T>(n: T) -> u32
where
    u32: TryFrom<T>,
{
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[inline]
fn i32_of<T>(n: T) -> i32
where
    i32: TryFrom<T>,
{
    i32::try_from(n).unwrap_or(i32::MAX)
}

#[inline]
fn u8_of<T>(n: T) -> u8
where
    u8: TryFrom<T>,
{
    u8::try_from(n).unwrap_or(u8::MAX)
}

#[inline]
fn trunc_u32(n: u64) -> u32 {
    let b = n.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[inline]
fn rel32_delta(target: usize, disp_at: usize) -> i32 {
    let next_ip = disp_at.saturating_add(4);
    if target >= next_ip {
        i32_of(target - next_ip)
    } else {
        i32_of(next_ip - target).wrapping_neg()
    }
}

#[inline]
fn spill_off(spill_base: i32, s: u32) -> i32 {
    spill_base.wrapping_add(i32_of(s).wrapping_mul(8))
}

#[inline]
fn at_u32(s: &[u32], i: usize) -> u32 {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_u8(s: &[u8], i: usize) -> u8 {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_bool(s: &[bool], i: usize) -> bool {
    s.get(i).copied().unwrap_or(false)
}

#[inline]
fn at_usize(s: &[usize], i: usize) -> usize {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_i32(s: &[i32], i: usize) -> i32 {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_opt<T: Copy>(s: &[Option<T>], i: usize) -> Option<T> {
    s.get(i).copied().flatten()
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
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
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

#[inline]
fn has_flag(flags: &[u8], i: usize, bit: u8) -> bool {
    (at_u8(flags, i) & bit) != 0
}

#[inline]
fn set_flag(flags: &mut [u8], i: usize, bit: u8, val: bool) {
    if let Some(slot) = flags.get_mut(i) {
        if val {
            *slot |= bit;
        } else {
            *slot &= !bit;
        }
    }
}

const X64_SKIP_EMIT: u8 = 1 << 0;
const X64_HAS_ANY_USE: u8 = 1 << 1;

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
fn patch_rel32(code: &mut [u8], disp_at: usize, target_off: usize) {
    let rel = rel32_delta(target_off, disp_at);
    if let Some(slot) = code.get_mut(disp_at..disp_at + 4) {
        slot.copy_from_slice(&rel.to_le_bytes());
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum VecW {
    W128,
    W256,
    W512,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum X64Fusion {
    None,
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
    /// When `Some(off)`, patch directly to an inline stub byte offset instead of a block start.
    target_off: Option<usize>,
}

#[inline]
fn cc_of(c: IntCond) -> Cc {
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
    ty == Ty::NONE || ty.is_ptr() || is_fp_ty(ty).is_some() || (ty.is_scalar() && ty.is_int() && ty.bits(64) <= 64)
}

#[inline]
fn mem_bytes_of(ty: Ty) -> Option<(u8, bool)> {
    if let Some(double) = is_fp_ty(ty) {
        return Some((if double { 8 } else { 4 }, true));
    }
    if ty.is_ptr() {
        return Some((8, false));
    }
    if ty.is_scalar() && ty.is_int() {
        let b = match ty.bits(64) {
            8 => 1,
            16 => 2,
            32 => 4,
            64 => 8,
            _ => return None,
        };
        return Some((b, false));
    }
    None
}

#[inline]
fn extract_const_u64(view: &View<'_>, inst: usize) -> Option<u64> {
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
    match op {
        Op::Iconst => {
            let w = at_u32(view.data, inst);
            let v = if bits <= 32 { u64::from(w) } else { i64::from(w.cast_signed()).cast_unsigned() };
            Some(v & mask)
        }
        Op::IconstWide => {
            let at = to_idx(at_u32(view.data, inst));
            let lo = u64::from(at_u32(view.extra, at));
            let hi = if ty.const_words() >= 2 { u64::from(at_u32(view.extra, at + 1)) } else { 0 };
            Some((lo | (hi << 32)) & mask)
        }
        _ => None,
    }
}

#[inline]
fn extract_const_i128(view: &View<'_>, inst: usize) -> Option<(u64, u64)> {
    let ty = ty_at(view.tys, inst);
    if !is_i128_ty(ty) {
        return None;
    }
    match view.op(inst) {
        Op::Iconst => {
            let v = i128::from(at_u32(view.data, inst).cast_signed()).cast_unsigned();
            let b = v.to_le_bytes();
            let lo = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
            let hi = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
            Some((lo, hi))
        }
        Op::IconstWide => {
            let at = to_idx(at_u32(view.data, inst));
            let lo = u64::from(at_u32(view.extra, at)) | (u64::from(at_u32(view.extra, at + 1)) << 32);
            let hi = u64::from(at_u32(view.extra, at + 2)) | (u64::from(at_u32(view.extra, at + 3)) << 32);
            Some((lo, hi))
        }
        _ => None,
    }
}

fn check_x64_sig(view: &View<'_>, sig_id: SigId, inst: Option<u32>) -> Result<X64Abi, TierError> {
    let Some(rec) = view.sigs.get(sig_id.index()) else {
        return Err(TierError::Refused { tier: TIER, inst, what: "missing signature" });
    };
    let Some(abi) = Conv::from_byte(rec.conv).and_then(X64Abi::of_conv) else {
        return Err(TierError::Refused { tier: TIER, inst, what: "unsupported x86-64 calling convention" });
    };
    // A SysV64 C-variadic call passes `al`; a SysV64 C-variadic definition keeps a register save
    // area for `blaze.va_start_sysv64` (`X64VaStart`). Win64's variadic convention is not built.
    if abi != X64Abi::SysV64 && rec.bits & blaze_lir::func::SigRec::VARIADIC != 0 {
        return Err(TierError::Refused { tier: TIER, inst, what: "variadic Win64 signature" });
    }
    let sig = view.sig(sig_id);
    let mut sret_count = 0usize;
    for (idx, p) in sig.params.iter().enumerate() {
        let kind = ParamKind::from_byte(p.kind);
        let ty = Ty(p.ty);
        match kind {
            Some(ParamKind::Value) => {
                let ok_ty = (is_supported_x64_scalar(ty) && ty != Ty::NONE)
                    || (abi == X64Abi::SysV64 && is_i128_ty(ty));
                if !ok_ty {
                    return Err(TierError::Refused { tier: TIER, inst, what: "unsupported x86-64 param type" });
                }
            }
            Some(ParamKind::Sret) => {
                sret_count += 1;
                if !is_supported_x64_scalar(ty)
                    || ty == Ty::NONE
                    || sret_count > 1
                    || is_fp_ty(ty).is_some()
                    || (abi == X64Abi::Win64 && idx != 0)
                {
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
                if facts.align > 12 || facts.size > (1 << 20) {
                    return Err(TierError::Refused { tier: TIER, inst, what: "oversized x86-64 byval parameter" });
                }
            }
            None => {
                return Err(TierError::Refused { tier: TIER, inst, what: "unknown x86-64 param kind" });
            }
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
            && ((is_supported_x64_scalar(ty) && ty != Ty::NONE)
                || (abi == X64Abi::SysV64 && sig.rets.len() == 1 && is_i128_ty(ty)));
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

/// A 64-bit vector (`<8 x i8>`, `<2 x f32>`, ..): its lane size (log2 bytes) and whether
/// its lanes are floats. It lives in an `xmm` register's low 8 bytes; memory sees 8 bytes.
fn is_vec64_ty(ty: Ty) -> Option<(u32, bool)> {
    if ty.form() != blaze_lir::ty::Form::Vector || ty.elem().bits(64) * ty.lanes() != 64 {
        return None;
    }
    let bits = ty.elem().bits(64);
    if bits < 8 {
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

/// Whether instruction `inst` makes or takes a 64-bit vector in an op that would read or write
/// the 8 bytes its register holds past its lanes: only load, store, shuffle, extract, widening
/// `zext`/`sext` (which read only the low 64 bits), and the integer reduces are built for one
/// (`emit_x64` takes a function with any other to its lanes).
pub(super) fn x64_vec64_unbuilt(view: &View<'_>, inst: usize) -> bool {
    let op = view.op(inst);
    let mut takes = false;
    view.each_value(inst, |v| takes |= is_vec64_ty(ty_at(view.tys, to_idx(v))).is_some());
    (is_vec64_ty(ty_at(view.tys, inst)).is_some() && !matches!(op, Op::Load | Op::Shuffle | Op::Uninit | Op::Freeze))
        || (takes
            && !matches!(
                op,
                Op::Store
                    | Op::Shuffle
                    | Op::Extract
                    | Op::Zext
                    | Op::Sext
                    | Op::ReduceAdd
                    | Op::ReduceAnd
                    | Op::ReduceOr
                    | Op::ReduceXor
                    | Op::ReduceUmax
                    | Op::ReduceUmin
                    | Op::ReduceSmax
                    | Op::ReduceSmin
            ))
}

pub(super) fn x64_is_vec_target_intrinsic(view: &View<'_>, inst: usize) -> bool {
    if view.op(inst) != Op::TargetIntrinsic {
        return false;
    }
    let mut is_vec = ty_at(view.tys, inst).is_vector();
    if !is_vec {
        view.each_value(inst, |v| is_vec |= ty_at(view.tys, to_idx(v)).is_vector());
    }
    is_vec
}

#[inline]
pub(super) fn is_x64_vec_ty(ty: Ty, has_avx2: bool, has_avx512: bool) -> Option<(u32, bool, VecW)> {
    if let Some((vsize, vfp)) = is_vec128_ty(ty).or(is_vec64_ty(ty)) {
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
    if !has_avx2 || is_vec64_ty(dst_ty).is_some() {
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

/// Single source of truth for integer vector reduction opcode selection (`ReduceAdd`, `ReduceAnd`,
/// `ReduceOr`, `ReduceXor`, `ReduceUmax`, `ReduceUmin`, `ReduceSmax`, `ReduceSmin`).
/// Returns `Some((is_0f38, opcode))` when supported for `(op, vsize, vw, has_avx2)`.
#[inline]
fn x64_reduce_int_opc(op: Op, vsize: u32, vw: VecW, has_avx2: bool) -> Option<(bool, u8)> {
    match op {
        Op::ReduceAdd => {
            if vw == VecW::W512 && vsize < 2 {
                return None;
            }
            let opc = match vsize {
                0 => 0xfc,
                1 => 0xfd,
                2 => 0xfe,
                _ => 0xd4,
            };
            Some((false, opc))
        }
        Op::ReduceXor => (vw != VecW::W512 || vsize >= 2).then_some((false, 0xef)),
        Op::ReduceOr => (vw != VecW::W512 || vsize >= 2).then_some((false, 0xeb)),
        Op::ReduceAnd => (vw != VecW::W512 || vsize >= 2).then_some((false, 0xdb)),
        Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax => {
            if vw == VecW::W512 {
                return None;
            }
            match (op, vsize) {
                (Op::ReduceUmin, 0) => Some((false, 0xda)), // [v]pminub (SSE2/AVX2)
                (Op::ReduceUmax, 0) => Some((false, 0xde)), // [v]pmaxub (SSE2/AVX2)
                (Op::ReduceSmin, 1) => Some((false, 0xea)), // [v]pminsw (SSE2/AVX2)
                (Op::ReduceSmax, 1) => Some((false, 0xee)), // [v]pmaxsw (SSE2/AVX2)
                (Op::ReduceSmin, 0) if has_avx2 => Some((true, 0x38)), // vpminsb
                (Op::ReduceSmax, 0) if has_avx2 => Some((true, 0x3c)), // vpmaxsb
                (Op::ReduceUmin, 1) if has_avx2 => Some((true, 0x3a)), // vpminuw
                (Op::ReduceUmax, 1) if has_avx2 => Some((true, 0x3e)), // vpmaxuw
                (Op::ReduceSmin, 2) if has_avx2 => Some((true, 0x39)), // vpminsd
                (Op::ReduceSmax, 2) if has_avx2 => Some((true, 0x3d)), // vpmaxsd
                (Op::ReduceUmin, 2) if has_avx2 => Some((true, 0x3b)), // vpminud
                (Op::ReduceUmax, 2) if has_avx2 => Some((true, 0x3f)), // vpmaxud
                _ => None,
            }
        }
        _ => None,
    }
}

/// Single source of truth for whether a vector-typed LIR instruction `inst` is natively lowered by
/// `emit_x64_vec_inst` (shared by `check_x64_subset` and `opt::x64_lanes_needed`, Rule 30).
pub(super) fn x64_vec_op_supported(
    view: &View<'_>,
    inst: usize,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
) -> bool {
    let ty = ty_at(view.tys, inst);
    let Some((vsize, vfp, vw)) = is_x64_vec_ty(ty, has_avx2, has_avx512) else {
        return true;
    };
    let op = view.op(inst);
    if vw == VecW::W512 {
        !vfp && vsize >= 2
            && matches!(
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
            )
            && (op != Op::Splat || extract_const_u64(view, to_idx(at_u32(view.data, inst))) == Some(0))
    } else {
        match op {
            Op::Param | Op::Load | Op::Splat | Op::Uninit | Op::Freeze => true,
            // A vector of the same width: the same register bits.
            Op::Bitcast => is_x64_vec_ty(ty_at(view.tys, to_idx(at_u32(view.data, inst))), has_avx2, has_avx512)
                .is_some_and(|(_, _, from)| from == vw),
            // Compare mask -> integer vector (`0` / `1` or `0` / `-1` per lane), OR AVX2 widening
            // `vpmov[sz]x*` (`v4i32 -> v4i64`, `v8i16 -> v8i32`, `v16i8 -> v16i16`, etc.).
            Op::Zext => {
                let src = to_idx(at_u32(view.data, inst));
                !vfp && (x64_mask_lanes(view, src, has_avx2, has_avx512).is_some_and(|(bits, _)| bits == ty.elem().bits(64))
                    || x64_vec_int_ext_opc(false, ty_at(view.tys, src), ty, has_avx2, has_avx512).is_some())
            }
            Op::Sext => {
                let src = to_idx(at_u32(view.data, inst));
                !vfp && (x64_mask_lanes(view, src, has_avx2, has_avx512).is_some_and(|(bits, _)| bits == ty.elem().bits(64))
                    || x64_vec_int_ext_opc(true, ty_at(view.tys, src), ty, has_avx2, has_avx512).is_some())
            }
            Op::Trunc => {
                let src = to_idx(at_u32(view.data, inst));
                !vfp && x64_vec_int_trunc_ok(ty_at(view.tys, src), ty, has_avx2, has_avx512)
            }
            // Through the red zone: both operands and the result fit its 128 bytes.
            Op::Shuffle => {
                let a = view.operands(inst).value();
                is_x64_vec_ty(ty_at(view.tys, to_idx(a.0)), has_avx2, has_avx512).is_some_and(|(_, _, aw)| aw != VecW::W512)
            }
            Op::Insert => {
                let at = to_idx(at_u32(view.data, inst));
                let vec_ty_in = ty_at(view.tys, to_idx(at_u32(view.extra, at)));
                let val_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
                let lane = at_u32(view.extra, at + 2);
                let total_bytes: u32 = if vw == VecW::W256 { 32 } else { 16 };
                vec_ty_in == ty
                    && lane < (total_bytes >> vsize)
                    && is_supported_x64_scalar(val_ty)
                    && (is_fp_ty(val_ty).is_some() == vfp)
            }
            Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Not | Op::Neg => !vfp,
            Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => {
                !vfp && (vsize <= 1 || (has_avx2 && vsize == 2 && matches!(op, Op::UaddSat | Op::UsubSat)))
            }
            Op::Mul => !vfp && (vsize == 1 || (has_avx2 && vsize == 2)), // pmullw / vpmulld
            Op::Smin | Op::Smax | Op::Umin | Op::Umax => !vfp && has_avx2 && vsize <= 2,
            Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Sqrt | Op::Fneg | Op::Fabs => vfp,
            Op::Fma => vfp && has_fma,
            Op::Fmuladd => vfp,
            Op::Select => {
                let at = to_idx(at_u32(view.data, inst));
                is_vec_mask_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at)))).is_some()
            }
            Op::TargetIntrinsic => {
                let at = to_idx(at_u32(view.data, inst));
                let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
                let argc = to_idx(at_u32(view.extra, at + 1));
                (vw == VecW::W128 && has_avx2 && name == b"blaze.neon.tbl16" && argc == 2 && !vfp && vsize == 0)
                    || (vw == VecW::W128
                        && has_avx2
                        && (name == b"blaze.neon.sdot" || name == b"blaze.neon.udot")
                        && argc == 3
                        && !vfp
                        && vsize == 2)
                    || (vw == VecW::W128 && name == b"llvm.x86.ssse3.pshuf.b.128" && argc == 2 && !vfp && vsize == 0)
                    || (vw == VecW::W256 && has_avx2 && name == b"llvm.x86.avx2.pshuf.b" && argc == 2 && !vfp && vsize == 0)
            }
            _ => false,
        }
    }
}

/// Complete instruction-level vector support check shared by `opt::x64_lanes_needed` so ANY
/// instruction consuming or producing a vector/mask that `check_x64_subset` would refuse
/// (vector ops, mask ops, `Bitmask`, `Reduce*`, `Extract`, vector-to-scalar `Bitcast`, masked/
/// gathered accesses) triggers lane legalization rather than failing at x86-64 selection.
pub(super) fn x64_inst_vec_supported(
    view: &View<'_>,
    inst: usize,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
) -> bool {
    let ty = ty_at(view.tys, inst);
    let op = view.op(inst);
    if is_vec_mask_ty(ty).is_some() {
        if op != Op::Icmp {
            return false;
        }
        let at = to_idx(at_u32(view.data, inst));
        let a_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
        return is_x64_vec_ty(a_ty, has_avx2, has_avx512)
            .is_some_and(|(vsize, vfp, vw)| !vfp && vw != VecW::W512 && (has_avx2 || vsize < 3));
    }
    if is_x64_vec_ty(ty, has_avx2, has_avx512).is_some() {
        return x64_vec_op_supported(view, inst, has_fma, has_avx2, has_avx512);
    }
    match op {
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
            is_x64_vec_ty(ty_at(view.tys, src_v), has_avx2, has_avx512)
                .is_some_and(|(vsize, vfp, vw)| !vfp && x64_reduce_int_opc(op, vsize, vw, has_avx2).is_some())
        }
        Op::ReduceFadd => {
            let src_v = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1));
            is_x64_vec_ty(ty_at(view.tys, src_v), has_avx2, has_avx512)
                .is_some_and(|(_, vfp, vw)| vfp && vw != VecW::W512)
        }
        Op::ReduceMul | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax => false,
        Op::Extract => {
            let at = to_idx(at_u32(view.data, inst));
            let vec_v = to_idx(at_u32(view.extra, at));
            let lane = at_u32(view.extra, at + 1);
            is_x64_vec_ty(ty_at(view.tys, vec_v), has_avx2, has_avx512).is_some_and(|(vsize, vfp, vw)| {
                let total_bytes: u32 = match vw {
                    VecW::W128 => 16,
                    VecW::W256 => 32,
                    VecW::W512 => 64,
                };
                lane < (total_bytes >> vsize) && (is_fp_ty(ty).is_some() == vfp) && (vw != VecW::W512 || has_avx2)
            })
        }
        Op::Bitcast => !ty_at(view.tys, to_idx(at_u32(view.data, inst))).is_vector(),
        Op::MaskedLoad
        | Op::MaskedStore
        | Op::Gather
        | Op::Scatter
        | Op::Vconst
        | Op::Swizzle
        | Op::Splat
        | Op::Insert
        | Op::Shuffle => false,
        Op::Param
        | Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Null
        | Op::Uninit
        | Op::Add
        | Op::Sub
        | Op::Mul
        | Op::Neg
        | Op::Udiv
        | Op::Sdiv
        | Op::Urem
        | Op::Srem
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Shl
        | Op::Lshr
        | Op::Ashr
        | Op::Rotl
        | Op::Rotr
        | Op::Umulhi
        | Op::Smulhi
        | Op::UaddSat
        | Op::SaddSat
        | Op::UsubSat
        | Op::SsubSat
        | Op::Umin
        | Op::Umax
        | Op::Smin
        | Op::Smax
        | Op::UaddOverflow
        | Op::SaddOverflow
        | Op::UsubOverflow
        | Op::SsubOverflow
        | Op::UmulOverflow
        | Op::SmulOverflow
        | Op::Clz
        | Op::Ctz
        | Op::Popcnt
        | Op::Bswap
        | Op::Bitrev
        | Op::Icmp
        | Op::Fcmp
        | Op::Select
        | Op::Zext
        | Op::Sext
        | Op::Trunc
        | Op::Fpext
        | Op::Fptrunc
        | Op::FptoUi
        | Op::FptoSi
        | Op::UitoFp
        | Op::SitoFp
        | Op::Fadd
        | Op::Fsub
        | Op::Fmul
        | Op::Fdiv
        | Op::Frem
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum
        | Op::Fcopysign
        | Op::Fneg
        | Op::Fabs
        | Op::Sqrt
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::Fma
        | Op::Fmuladd
        | Op::Freeze
        | Op::Assume
        | Op::PtrAdd
        | Op::PtrAddr
        | Op::Expose
        | Op::FromExposed
        | Op::PtrWithAddr
        | Op::FuncAddr
        | Op::DataAddr
        | Op::TlsAddr
        | Op::SlotAddr
        | Op::SlotLive
        | Op::SlotDead
        | Op::Load
        | Op::Store
        | Op::Memcpy
        | Op::Memmove
        | Op::Memset
        | Op::Memcmp
        | Op::AtomicLoad
        | Op::AtomicStore
        | Op::AtomicRmw
        | Op::Cmpxchg
        | Op::Fence
        | Op::Call
        | Op::CallIndirect
        | Op::TargetIntrinsic
        | Op::Asm
        | Op::Project
        | Op::FrameAddress
        | Op::ReturnAddress
        | Op::StackPointer
        | Op::Jump
        | Op::Br
        | Op::Switch
        | Op::Return
        | Op::Unreachable
        | Op::Trap
        | Op::Resume
        | Op::Invoke
        | Op::InvokeIndirect
        | Op::TailCall
        | Op::TailCallIndirect
        | Op::AsmBr
        | Op::Suspend
        | Op::Cancelled
        | Op::AddrSpaceCast
        | Op::GpuBarrier
        | Op::SubgroupOp
        | Op::GpuBuiltin
        | Op::GpuDiscard
        | Op::GpuDeriv
        | Op::TexSample
        | Op::RayQuery
        | Op::DynAlloca
        | Op::StackSave
        | Op::StackRestore => true,
    }
}

/// Exhaustive side-effect classifier for x86-64 codegen (`emit_x64_body`).
///
/// Any operation returning `true` MUST be emitted even when its allocated destination is
/// `X64Loc::None` (e.g., `Op::StackRestore`, `Op::DynAlloca`, `Op::Frem`, traps, calls,
/// memory/atomic ops, and terminators). Exhaustive over `Op` so newly added side-effecting LIR
/// opcodes fail compilation here instead of being silently skipped as dead code.
#[inline]
const fn x64_op_has_side_effect(op: Op) -> bool {
    match op {
        Op::Jump
        | Op::Br
        | Op::Switch
        | Op::Return
        | Op::Unreachable
        | Op::Trap
        | Op::Resume
        | Op::Invoke
        | Op::InvokeIndirect
        | Op::TailCall
        | Op::TailCallIndirect
        | Op::AsmBr
        | Op::Suspend
        | Op::Cancelled
        | Op::GpuDiscard
        | Op::Call
        | Op::CallIndirect
        | Op::TargetIntrinsic
        | Op::Asm
        | Op::TlsAddr
        | Op::Frem
        | Op::Load
        | Op::Store
        | Op::Memcpy
        | Op::Memmove
        | Op::Memset
        | Op::Memcmp
        | Op::AtomicLoad
        | Op::AtomicStore
        | Op::AtomicRmw
        | Op::Cmpxchg
        | Op::Fence
        | Op::MaskedLoad
        | Op::MaskedStore
        | Op::Gather
        | Op::Scatter
        | Op::GpuBarrier
        | Op::Udiv
        | Op::Sdiv
        | Op::Urem
        | Op::Srem
        | Op::DynAlloca
        | Op::StackRestore => true,
        Op::Param
        | Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Vconst
        | Op::Null
        | Op::Uninit
        | Op::Add
        | Op::Sub
        | Op::Mul
        | Op::Neg
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Shl
        | Op::Lshr
        | Op::Ashr
        | Op::Rotl
        | Op::Rotr
        | Op::Umulhi
        | Op::Smulhi
        | Op::UaddSat
        | Op::SaddSat
        | Op::UsubSat
        | Op::SsubSat
        | Op::Umin
        | Op::Umax
        | Op::Smin
        | Op::Smax
        | Op::UaddOverflow
        | Op::SaddOverflow
        | Op::UsubOverflow
        | Op::SsubOverflow
        | Op::UmulOverflow
        | Op::SmulOverflow
        | Op::Clz
        | Op::Ctz
        | Op::Popcnt
        | Op::Bswap
        | Op::Bitrev
        | Op::Icmp
        | Op::Fcmp
        | Op::Select
        | Op::Zext
        | Op::Sext
        | Op::Trunc
        | Op::Fpext
        | Op::Fptrunc
        | Op::FptoUi
        | Op::FptoSi
        | Op::UitoFp
        | Op::SitoFp
        | Op::Bitcast
        | Op::Fadd
        | Op::Fsub
        | Op::Fmul
        | Op::Fdiv
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum
        | Op::Fcopysign
        | Op::Fneg
        | Op::Fabs
        | Op::Sqrt
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::Fma
        | Op::Fmuladd
        | Op::Freeze
        | Op::Assume
        | Op::PtrAdd
        | Op::PtrAddr
        | Op::Expose
        | Op::FromExposed
        | Op::PtrWithAddr
        | Op::FuncAddr
        | Op::DataAddr
        | Op::SlotAddr
        | Op::SlotLive
        | Op::SlotDead
        | Op::Splat
        | Op::Extract
        | Op::Insert
        | Op::Shuffle
        | Op::Swizzle
        | Op::ReduceAdd
        | Op::ReduceMul
        | Op::ReduceAnd
        | Op::ReduceOr
        | Op::ReduceXor
        | Op::ReduceUmin
        | Op::ReduceUmax
        | Op::ReduceSmin
        | Op::ReduceSmax
        | Op::ReduceFadd
        | Op::ReduceFmul
        | Op::ReduceFmin
        | Op::ReduceFmax
        | Op::Bitmask
        | Op::Project
        | Op::FrameAddress
        | Op::ReturnAddress
        | Op::StackPointer
        | Op::AddrSpaceCast
        | Op::SubgroupOp
        | Op::GpuBuiltin
        | Op::GpuDeriv
        | Op::TexSample
        | Op::RayQuery
        | Op::StackSave => false,
    }
}

fn check_x64_subset(view: &View<'_>, has_fma: bool, has_avx2: bool, has_avx512: bool) -> Result<(), TierError> {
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
    for inst in 0..view.len() {
        let ty = ty_at(view.tys, inst);
        let vec_ty = is_x64_vec_ty(ty, has_avx2, has_avx512);
        let mask_ty = is_vec_mask_ty(ty);
        let pair_ty = classify_x64_pair(view, ty);
        let wide_ovf_ty = is_x64_wide_ovf_pair(view, ty);
        let i128_ty = is_i128_ty(ty);
        let op = view.op(inst);
        let asm_checked = asm::check(view, inst);
        if let Some(checked) = asm_checked {
            checked?;
        } else if !is_supported_x64_scalar(ty)
            && !i128_ty
            && !wide_ovf_ty
            && vec_ty.is_none()
            && mask_ty.is_none()
            && pair_ty.is_none()
        {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-scalar x86-64 type" });
        }
        if x64_vec64_unbuilt(view, inst) {
            return Err(TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "an x86-64 op on a 64-bit vector other than load, store, shuffle, extract and an integer reduce",
            });
        }
        let flags = Flags(at_u8(view.flags, inst));
        let honoured = match op {
            Op::Load | Op::Store => Flags::VOLATILE.0,
            Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence => 0xff,
            _ => 0,
        };
        if op.info().flags.meanings_only(flags).0 & !honoured != 0 {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unhonoured x86-64 flag" });
        }
        let ok = matches!(
            op,
            Op::Param
                | Op::Iconst
                | Op::IconstWide
                | Op::Fconst
                | Op::FconstWide
                | Op::Null
                | Op::Uninit
                | Op::Freeze
                | Op::Assume
                | Op::Add
                | Op::Sub
                | Op::Mul
                | Op::Neg
                | Op::And
                | Op::Or
                | Op::Xor
                | Op::Not
                | Op::Shl
                | Op::Lshr
                | Op::Ashr
                | Op::Rotl
                | Op::Rotr
                | Op::Udiv
                | Op::Sdiv
                | Op::Urem
                | Op::Srem
                | Op::Umulhi
                | Op::Smulhi
                | Op::UaddSat
                | Op::SaddSat
                | Op::UsubSat
                | Op::SsubSat
                | Op::Umin
                | Op::Umax
                | Op::Smin
                | Op::Smax
                | Op::UaddOverflow
                | Op::SaddOverflow
                | Op::UsubOverflow
                | Op::SsubOverflow
                | Op::UmulOverflow
                | Op::SmulOverflow
                | Op::Clz
                | Op::Ctz
                | Op::Popcnt
                | Op::Bswap
                | Op::Bitrev
                | Op::Icmp
                | Op::Fcmp
                | Op::Select
                | Op::Zext
                | Op::Sext
                | Op::Trunc
                | Op::Fpext
                | Op::Fptrunc
                | Op::SitoFp
                | Op::UitoFp
                | Op::FptoSi
                | Op::FptoUi
                | Op::Fadd
                | Op::Fsub
                | Op::Fmul
                | Op::Fdiv
                | Op::Frem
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
                | Op::Fma
                | Op::Fmuladd
                | Op::Bitcast
                | Op::Project
                | Op::SlotAddr
                | Op::SlotLive
                | Op::SlotDead
                | Op::DynAlloca
                | Op::StackSave
                | Op::StackRestore
                | Op::PtrAdd
                | Op::PtrAddr
                | Op::Expose
                | Op::FromExposed
                | Op::PtrWithAddr
                | Op::Load
                | Op::Store
                | Op::Memcpy
                | Op::Memmove
                | Op::Memset
                | Op::Memcmp
                | Op::AtomicLoad
                | Op::AtomicStore
                | Op::AtomicRmw
                | Op::Cmpxchg
                | Op::Fence
                | Op::DataAddr
                | Op::FuncAddr
                | Op::TlsAddr
                | Op::Jump
                | Op::Br
                | Op::Switch
                | Op::Return
                | Op::Resume
                | Op::Trap
                | Op::Unreachable
                | Op::Splat
                | Op::Insert
                | Op::Extract
                | Op::Shuffle
                | Op::Bitmask
                | Op::ReduceAdd
                | Op::ReduceAnd
                | Op::ReduceOr
                | Op::ReduceXor
                | Op::ReduceUmax
                | Op::ReduceUmin
                | Op::ReduceSmax
                | Op::ReduceSmin
                | Op::ReduceFadd
                | Op::Call
                | Op::CallIndirect
                | Op::Invoke
                | Op::InvokeIndirect
                | Op::TailCall
                | Op::TailCallIndirect
                | Op::TargetIntrinsic
                | Op::Asm
        );
        if !ok {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: op.name() });
        }
        // `bitmask` of a compare's mask: `movmsk` of its lanes' width (16-bit lanes packed to
        // bytes first, in 128 bits).
        if op == Op::Bitmask
            && !x64_mask_lanes(view, to_idx(at_u32(view.data, inst)), has_avx2, has_avx512)
                .is_some_and(|(bits, vw)| matches!(bits, 8 | 32 | 64) || (bits == 16 && vw == VecW::W128))
        {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "an x86-64 bitmask of other than a compare's mask" });
        }
        if op == Op::Fma && !has_fma {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 FMA requires Machine::FMA" });
        }
        if i128_ty {
            let ok_128 = matches!(
                op,
                Op::Param
                    | Op::Iconst
                    | Op::IconstWide
                    | Op::Uninit
                    | Op::Freeze
                    | Op::Add
                    | Op::Sub
                    | Op::Neg
                    | Op::Mul
                    | Op::UaddSat
                    | Op::UsubSat
                    | Op::SaddSat
                    | Op::SsubSat
                    | Op::And
                    | Op::Or
                    | Op::Xor
                    | Op::Not
                    | Op::Shl
                    | Op::Lshr
                    | Op::Ashr
                    | Op::Rotl
                    | Op::Rotr
                    | Op::Bswap
                    | Op::Bitrev
                    | Op::Clz
                    | Op::Ctz
                    | Op::Popcnt
                    | Op::Umin
                    | Op::Umax
                    | Op::Smin
                    | Op::Smax
                    | Op::Zext
                    | Op::Sext
                    | Op::Select
                    | Op::Project
                    | Op::Load
                    | Op::Call
                    | Op::CallIndirect
                    | Op::Invoke
                    | Op::InvokeIndirect
                    | Op::TailCall
                    | Op::TailCallIndirect
            ) || (func_abi == X64Abi::SysV64
                && matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::FptoSi | Op::FptoUi));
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
        if wide_ovf_ty
            && !matches!(
                op,
                Op::UaddOverflow
                    | Op::SaddOverflow
                    | Op::UsubOverflow
                    | Op::SsubOverflow
                    | Op::UmulOverflow
                    | Op::SmulOverflow
            )
        {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 wide overflow op" });
        }
        if pair_ty.is_some()
            && !matches!(
                op,
                Op::Param
                    | Op::UaddOverflow
                    | Op::SaddOverflow
                    | Op::UsubOverflow
                    | Op::SsubOverflow
                    | Op::UmulOverflow
                    | Op::SmulOverflow
                    | Op::Cmpxchg
                    | Op::Call
                    | Op::CallIndirect
                    | Op::Invoke
                    | Op::InvokeIndirect
                    | Op::Asm
            )
        {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 compound op" });
        }
        if mask_ty.is_some() {
            let mok = if op == Op::Icmp {
                let at = to_idx(at_u32(view.data, inst));
                let a_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
                is_x64_vec_ty(a_ty, has_avx2, has_avx512)
                    .is_some_and(|(vsize, vfp, vw)| !vfp && vw != VecW::W512 && (has_avx2 || vsize < 3))
            } else {
                false
            };
            if !mok {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 vector mask op" });
            }
        }
        if vec_ty.is_some() && !x64_vec_op_supported(view, inst, has_fma, has_avx2, has_avx512) {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 vector op" });
        }
        match op {
            Op::Fpext => {
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
                if src_ty != Ty::F32 || ty != Ty::F64 {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 fpext" });
                }
            }
            Op::Fptrunc => {
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
                if src_ty != Ty::F64 || ty != Ty::F32 {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 fptrunc" });
                }
            }
            Op::SitoFp | Op::UitoFp => {
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
                let src_ok = (src_ty.is_scalar() && src_ty.is_int() && src_ty.bits(64) <= 64)
                    || (func_abi == X64Abi::SysV64 && is_i128_ty(src_ty));
                if is_fp_ty(ty).is_none() || !src_ok {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 int-to-fp" });
                }
            }
            Op::FptoSi | Op::FptoUi => {
                let src_ty = ty_at(view.tys, to_idx(at_u32(view.data, inst)));
                let dst_bits = ty.bits(64);
                let dst_ok = (ty.is_scalar() && ty.is_int() && matches!(dst_bits, 8 | 16 | 32 | 64))
                    || (func_abi == X64Abi::SysV64 && is_i128_ty(ty));
                if is_fp_ty(src_ty).is_none() || !dst_ok {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 fp-to-int" });
                }
            }
            Op::Frem | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fcopysign | Op::FminNum | Op::FmaxNum if vec_ty.is_none() => {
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
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 sat/bitrev width" });
                }
            }
            Op::Bitrev => {
                if (!matches!(ty.bits(64), 8 | 16 | 32 | 64) && !is_i128_ty(ty)) || is_fp_ty(ty).is_some() {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 sat/bitrev width" });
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
            Op::Cmpxchg => {
                let at = to_idx(at_u32(view.data, inst));
                let exp_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)));
                if pair_ty != Some(X64PairKind::GprGpr) || mem_bytes_of(exp_ty).is_none_or(|(_, is_fp)| is_fp) {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 cmpxchg" });
                }
            }
            Op::AtomicRmw => {
                let at = to_idx(at_u32(view.data, inst));
                let kind = AtomicRmw::from_word(at_u32(view.extra, at));
                if kind.is_none() || mem_bytes_of(ty).is_none_or(|(_, is_fp)| is_fp) {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 atomic_rmw" });
                }
            }
            Op::Select if vec_ty.is_none() && is_fp_ty(ty).is_some() => {
                // Scalar FP select is supported in emit_x64_fp_call_ctrl_inst!
            }
            _ => {}
        }
        if op == Op::TargetIntrinsic {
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
            } else if name == b"llvm.x86.ssse3.pshuf.b.128" && argc == 2 {
                is_vec128_ty(ty) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
            } else if has_avx2 && name == b"llvm.x86.avx2.pshuf.b" && argc == 2 {
                is_vec256_ty(ty) == Some((0, false))
                    && is_vec256_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((0, false))
                    && is_vec256_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
            } else if name == b"blaze.prefetch.r1" && argc == 1 && ty == Ty::NONE {
                let arg_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)));
                is_supported_x64_scalar(arg_ty) && is_fp_ty(arg_ty).is_none() && arg_ty != Ty::NONE
            } else if name == b"blaze.va_start_sysv64" && argc == 1 && ty == Ty::NONE {
                // The emitter refuses it by name outside a SysV64 C-variadic definition.
                ty_at(view.tys, to_idx(at_u32(view.extra, at + 2))) == Ty::PTR
            } else if has_avx2 && name == b"blaze.neon.tbl16" && argc == 2 {
                is_vec128_ty(ty) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
            } else if has_avx2 && (name == b"blaze.neon.sdot" || name == b"blaze.neon.udot") && argc == 3 {
                is_vec128_ty(ty) == Some((2, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)))) == Some((2, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 3)))) == Some((0, false))
                    && is_vec128_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 4)))) == Some((0, false))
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
            let src_v = if op == Op::ReduceFadd {
                to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1))
            } else {
                to_idx(at_u32(view.data, inst))
            };
            let Some((vsize, vfp, vw)) = is_x64_vec_ty(ty_at(view.tys, src_v), has_avx2, has_avx512) else {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce" });
            };
            let ok_red = if op == Op::ReduceFadd {
                vfp && vw != VecW::W512
            } else {
                !vfp && x64_reduce_int_opc(op, vsize, vw, has_avx2).is_some()
            };
            if !ok_red {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "mismatched SSE2 reduce kind" });
            }
        }
        if op == Op::Extract {
            let at = to_idx(at_u32(view.data, inst));
            let vec_v = to_idx(at_u32(view.extra, at));
            let lane = at_u32(view.extra, at + 1);
            let Some((vsize, vfp, vw)) = is_x64_vec_ty(ty_at(view.tys, vec_v), has_avx2, has_avx512) else {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 extract" });
            };
            let total_bytes: u32 = match vw {
                VecW::W128 => 16,
                VecW::W256 => 32,
                VecW::W512 => 64,
            };
            let max_lane = total_bytes >> vsize;
            if lane >= max_lane || (is_fp_ty(ty).is_some() != vfp) || (vw == VecW::W512 && !has_avx2) {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 extract lane/type" });
            }
        }
        if matches!(op, Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect | Op::Invoke | Op::InvokeIndirect) {
            let at = to_idx(at_u32(view.data, inst));
            let sig_id = SigId(at_u32(view.extra, at + 1));
            let call_abi = check_x64_sig(view, sig_id, Some(u32_of(inst)))?;
            if matches!(op, Op::TailCall | Op::TailCallIndirect) {
                let sig = view.sig(sig_id);
                let func_sig = view.sig(SigId(view.head.sig));
                let has_byval = sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval));
                if call_abi != func_abi || x64_stacked_bytes(view, sig, call_abi) > 0 || has_byval {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x64 tail call ABI/stack mismatch" });
                }
                if sig.rets.len() != func_sig.rets.len()
                    || !sig.rets.iter().zip(func_sig.rets.iter()).all(|(a, b)| a.ty == b.ty && a.kind == b.kind && a.ext == b.ext)
                {
                    return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x64 tail call return mismatch" });
                }
            }
        }
    }
    Ok(())
}

/// Resolves an external C runtime routine (`"memcpy"`, `"memset"`, `"memmove"`, `"memcmp"`) into `out.targets`.
fn resolve_x64_c_routine<'a>(name: &str, out: &mut Emitted<'a>) -> u32 {
    let sym = Symbol::of_name(name);
    for (idx, t) in out.targets.iter().enumerate() {
        if t.space == Space::Outside && t.symbol == sym {
            return u32_of(idx);
        }
    }
    let start = u32_of(out.text.len());
    out.text.extend_from_slice(name.as_bytes());
    out.names.push((sym, start, u32_of(name.len())));
    let idx = u32_of(out.targets.len());
    out.targets.push(Target { space: Space::Outside, symbol: sym });
    idx
}

fn resolve_x64_outside<'a>(
    names: &dyn Names,
    of: Outside,
    space: Space,
    allow_c_name: bool,
    out: &mut Emitted<'a>,
    inst: usize,
) -> Result<u32, TierError> {
    match names.name(of) {
        Some(Named::Symbol(symbol)) => {
            let idx = u32_of(out.targets.len());
            out.targets.push(Target { space, symbol });
            Ok(idx)
        }
        Some(Named::C(name)) => {
            if !allow_c_name {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "C name for non-func/static" });
            }
            let sym = Symbol::of_name(name);
            let start = u32_of(out.text.len());
            out.text.extend_from_slice(name.as_bytes());
            out.names.push((sym, start, u32_of(name.len())));
            let idx = u32_of(out.targets.len());
            out.targets.push(Target { space: Space::Outside, symbol: sym });
            Ok(idx)
        }
        Some(Named::WeakC(name)) => {
            if !allow_c_name {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "C name for non-func/static" });
            }
            let sym = Symbol::of_name(name);
            let start = u32_of(out.text.len());
            out.text.extend_from_slice(name.as_bytes());
            out.names.push((sym, start, u32_of(name.len())));
            let idx = u32_of(out.targets.len());
            out.targets.push(Target { space: Space::WeakOutside, symbol: sym });
            Ok(idx)
        }
        None => Err(TierError::NoName { tier: TIER, of }),
    }
}

/// Resolves simultaneous parallel GPR copies over registers & stack spill slots using `R10`/`R11`.
fn emit_parallel_x64_gpr<A: Allocator>(
    buf: &mut Vec<u8, A>,
    moves: &mut Vec<(X64Loc, X64Loc), A>,
    frame_reg: XReg,
    spill_base: i32,
) {
    let mut i = 0;
    while let Some(&(dst, src)) = moves.get(i) {
        if dst == src {
            moves.remove_swap(i);
        } else {
            i += 1;
        }
    }
    let emit_one = |buf: &mut Vec<u8, A>, dst: X64Loc, src: X64Loc| match (dst, src) {
        (X64Loc::Gpr(d), X64Loc::Gpr(s)) => {
            if d != s {
                x64::mov_rr(buf, true, d, s);
            }
        }
        (X64Loc::Gpr(d), X64Loc::GprSpill(s)) => {
            x64::load_disp(buf, 8, d, frame_reg, spill_off(spill_base, s));
        }
        (X64Loc::GprSpill(d), X64Loc::Gpr(s)) => {
            x64::store_disp(buf, 8, s, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::GprSpill(d), X64Loc::GprSpill(s)) => {
            x64::load_disp(buf, 8, R11, frame_reg, spill_off(spill_base, s));
            x64::store_disp(buf, 8, R11, frame_reg, spill_off(spill_base, d));
        }
        other => {
            debug_assert!(false, "unexpected non-GPR location pair in emit_parallel_x64_gpr: {other:?}");
        }
    };
    while !moves.is_empty() {
        let mut ready = None;
        for (idx, &(dst, _)) in moves.iter().enumerate() {
            if !moves.iter().any(|&(_, s)| s == dst) {
                ready = Some(idx);
                break;
            }
        }
        if let Some(idx) = ready {
            let (dst, src) = moves.remove_swap(idx);
            emit_one(buf, dst, src);
        } else {
            let (dst, src) = moves.remove_swap(0);
            match dst {
                X64Loc::Gpr(d) => x64::mov_rr(buf, true, R10, d),
                X64Loc::GprSpill(s) => x64::load_disp(buf, 8, R10, frame_reg, spill_off(spill_base, s)),
                X64Loc::None
                | X64Loc::Xmm(_)
                | X64Loc::XmmSpill(_)
                | X64Loc::VecSpill(_)
                | X64Loc::Vec256Spill(_)
                | X64Loc::Vec512Spill(_)
                | X64Loc::GprPair(_, _)
                | X64Loc::XmmPair(_, _)
                | X64Loc::PairSpill(_, _)
                | X64Loc::AsmSpill(_)
                | X64Loc::WideOvfSpill(_) => {
                    debug_assert!(false, "unexpected non-GPR cycle dst in emit_parallel_x64_gpr: {dst:?}");
                }
            }
            for m in moves.iter_mut() {
                if m.1 == dst {
                    m.1 = X64Loc::Gpr(R10);
                }
            }
            emit_one(buf, dst, src);
        }
    }
}

/// Resolves simultaneous parallel XMM/YMM copies using `XMM14`/`XMM15`.
fn emit_parallel_x64_xmm<A: Allocator>(
    buf: &mut Vec<u8, A>,
    moves: &mut Vec<(X64Loc, X64Loc), A>,
    frame_reg: XReg,
    spill_base: i32,
    use_256: bool,
) {
    let mut i = 0;
    while let Some(&(dst, src)) = moves.get(i) {
        if dst == src {
            moves.remove_swap(i);
        } else {
            i += 1;
        }
    }
    let emit_rr = |buf: &mut Vec<u8, A>, d: XReg, s: XReg| {
        if use_256 {
            x64::vmovdqa_rr(buf, true, d, s);
        } else {
            x64::movdqa_rr(buf, d, s);
        }
    };
    let emit_one = |buf: &mut Vec<u8, A>, dst: X64Loc, src: X64Loc| match (dst, src) {
        (X64Loc::Xmm(d), X64Loc::Xmm(s)) => {
            if d != s {
                emit_rr(buf, d, s);
            }
        }
        (X64Loc::Xmm(d), X64Loc::XmmSpill(s)) => {
            x64::load_fp_disp(buf, true, d, frame_reg, spill_off(spill_base, s));
        }
        (X64Loc::XmmSpill(d), X64Loc::Xmm(s)) => {
            x64::store_fp_disp(buf, true, s, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::XmmSpill(d), X64Loc::XmmSpill(s)) => {
            x64::load_fp_disp(buf, true, XMM15, frame_reg, spill_off(spill_base, s));
            x64::store_fp_disp(buf, true, XMM15, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::Xmm(d), X64Loc::VecSpill(s)) => {
            x64::movdqu_load(buf, d, frame_reg, spill_off(spill_base, s));
        }
        (X64Loc::VecSpill(d), X64Loc::Xmm(s)) => {
            x64::movdqu_store(buf, s, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::VecSpill(d), X64Loc::VecSpill(s)) => {
            x64::movdqu_load(buf, XMM15, frame_reg, spill_off(spill_base, s));
            x64::movdqu_store(buf, XMM15, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::Xmm(d), X64Loc::Vec256Spill(s)) => {
            x64::vmovdqu_load(buf, true, d, frame_reg, spill_off(spill_base, s));
        }
        (X64Loc::Vec256Spill(d), X64Loc::Xmm(s)) => {
            x64::vmovdqu_store(buf, true, s, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::Vec256Spill(d), X64Loc::Vec256Spill(s)) => {
            x64::vmovdqu_load(buf, true, XMM15, frame_reg, spill_off(spill_base, s));
            x64::vmovdqu_store(buf, true, XMM15, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::Xmm(d), X64Loc::Vec512Spill(s)) => {
            x64::avx512_vmovdqu64_load(buf, d, frame_reg, spill_off(spill_base, s));
        }
        (X64Loc::Vec512Spill(d), X64Loc::Xmm(s)) => {
            x64::avx512_vmovdqu64_store(buf, s, frame_reg, spill_off(spill_base, d));
        }
        (X64Loc::Vec512Spill(d), X64Loc::Vec512Spill(s)) => {
            x64::avx512_vmovdqu64_load(buf, XMM15, frame_reg, spill_off(spill_base, s));
            x64::avx512_vmovdqu64_store(buf, XMM15, frame_reg, spill_off(spill_base, d));
        }
        other => {
            debug_assert!(false, "unexpected non-XMM location pair in emit_parallel_x64_xmm: {other:?}");
        }
    };
    while !moves.is_empty() {
        let mut ready = None;
        for (idx, &(dst, _)) in moves.iter().enumerate() {
            if !moves.iter().any(|&(_, s)| s == dst) {
                ready = Some(idx);
                break;
            }
        }
        if let Some(idx) = ready {
            let (dst, src) = moves.remove_swap(idx);
            emit_one(buf, dst, src);
        } else {
            let (dst, src) = moves.remove_swap(0);
            match dst {
                X64Loc::Xmm(d) => emit_rr(buf, XMM14, d),
                X64Loc::XmmSpill(s) => x64::load_fp_disp(buf, true, XMM14, frame_reg, spill_off(spill_base, s)),
                X64Loc::VecSpill(s) => x64::movdqu_load(buf, XMM14, frame_reg, spill_off(spill_base, s)),
                X64Loc::Vec256Spill(s) => x64::vmovdqu_load(buf, true, XMM14, frame_reg, spill_off(spill_base, s)),
                X64Loc::Vec512Spill(s) => x64::avx512_vmovdqu64_load(buf, XMM14, frame_reg, spill_off(spill_base, s)),
                X64Loc::None
                | X64Loc::Gpr(_)
                | X64Loc::GprSpill(_)
                | X64Loc::GprPair(_, _)
                | X64Loc::XmmPair(_, _)
                | X64Loc::PairSpill(_, _)
                | X64Loc::AsmSpill(_)
                | X64Loc::WideOvfSpill(_) => {
                    debug_assert!(false, "unexpected non-XMM cycle dst in emit_parallel_x64_xmm: {dst:?}");
                }
            }
            for m in moves.iter_mut() {
                if m.1 == dst {
                    m.1 = X64Loc::Xmm(XMM14);
                }
            }
            emit_one(buf, dst, src);
        }
    }
}

/// Shared read-only emission context for Phase 4 of [`emit_opt_x64`].
/// The bytes of a SysV64 C-variadic definition's register save area: `rdi, rsi, rdx, rcx, r8,
/// r9` (48), then `xmm0..xmm7` (128), as the psABI's `reg_save_area` is laid out (§3.5.7).
const X64_VA_SAVE_BYTES: u64 = 176;

/// How a SysV64 C-variadic definition's `blaze.va_start_sysv64(dst)` fills the 24-byte
/// `va_list` `{ gp_offset: u32, fp_offset: u32, overflow_arg_area: ptr, reg_save_area: ptr }`.
#[derive(Clone, Copy, Debug)]
struct X64VaStart {
    /// `rbp`-relative address of the register save area the prologue fills.
    save_rbp: i32,
    /// The first variadic GPR's offset in the area: 8 per named GPR (48 once all six are named).
    gp_offset: u32,
    /// The first variadic XMM's offset in the area: 48 + 16 per named XMM (176 once all eight are).
    fp_offset: u32,
    /// `rbp`-relative address of the first variadic stack argument (past the named ones).
    overflow_rbp: i32,
}

struct X64EmitCtx<'b, 'a> {
    view: View<'b>,
    /// `Some` in a SysV64 C-variadic definition (see [`X64VaStart`]).
    va_start: Option<X64VaStart>,
    names: &'b dyn Names,
    call_mode: CallMode,
    func_abi: X64Abi,
    has_bmi2: bool,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
    has_sse41: bool,
    has_ymm: bool,
    needs_frame: bool,
    /// The function has a landing block: every call gets an unwind row.
    has_landing: bool,
    has_dyn_alloca: bool,
    frame_reg: XReg,
    frame_delta: i32,
    cs_bytes: i32,
    frame_bytes: i32,
    stack_guard_disp: Option<i32>,
    win64_byval_base: i32,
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
    alloc: Alloc<'a>,
}

impl<'b, 'a> X64EmitCtx<'b, 'a> {
    fn emit_epilogue(&self, buf: &mut Vec<u8, Alloc<'a>>) {
        if self.has_ymm {
            x64::vzeroupper(buf);
        }
        if self.needs_frame {
            for (k, &x) in self.saved_cs_xmm.iter().enumerate() {
                let off = self
                    .xmm_save_base
                    .wrapping_add(i32_of(k).wrapping_mul(16))
                    .wrapping_add(self.frame_delta);
                x64::movdqu_load(buf, x, self.frame_reg, off);
            }
            if self.has_dyn_alloca {
                x64::lea_base_disp(buf, true, RSP, RBP, -self.cs_bytes);
            } else if self.frame_bytes > 0 {
                x64::alu_ri(buf, true, 0, RSP, self.frame_bytes); // add rsp, frame_bytes
            }
            for &r in self.saved_cs.iter().rev() {
                x64::pop_r64(buf, r);
            }
            x64::pop_r64(buf, RBP);
        }
    }

    /// Emits a 3-argument C runtime routine call (`memcpy`/`memset`/`memmove`/`memcmp`)
    /// using the active function's ABI (`rdi/rsi/rdx` on SysV64; `rcx/rdx/r8` + 32B shadow on Win64).
    fn emit_c_routine_call(
        &self,
        buf: &mut Vec<u8, Alloc<'a>>,
        out: &mut Emitted<'a>,
        gpr_m: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
        cw: &mut Vec<(X64Loc, u64), Alloc<'a>>,
        name: &str,
        args: [u32; 3],
    ) {
        let arg_regs = self.func_abi.c_routine_arg_gprs();
        gpr_m.clear();
        cw.clear();
        for (dst_reg, arg_v) in arg_regs.into_iter().zip(args) {
            let dst = X64Loc::Gpr(dst_reg);
            let avi = to_idx(arg_v);
            let src = at_loc(self.loc_of, avi);
            if src == X64Loc::None {
                cw.push((dst, at_opt(self.const_u64, avi).unwrap_or(0)));
            } else {
                gpr_m.push((dst, src));
            }
        }
        emit_parallel_x64_gpr(buf, gpr_m, self.frame_reg, self.spill_base);
        for &(dst, val) in cw.iter() {
            if let X64Loc::Gpr(r) = dst {
                x64::mov_imm64(buf, r, val);
            }
        }
        let target = resolve_x64_c_routine(name, out);
        match self.call_mode {
            CallMode::DirectBl => {
                let disp_at = u32_of(x64::call_rel32(buf));
                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
            }
            CallMode::GotSlot => {
                let disp_at = u32_of(x64::call_rip_got(buf));
                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
            }
        }
    }

    fn load_pair_half(
        &self,
        buf: &mut Vec<u8, Alloc<'a>>,
        v: u32,
        hi: bool,
        scratch: XReg,
        sp_adj: i32,
    ) -> Result<XReg, TierError> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::GprPair(r_lo, r_hi) => Ok(if hi { r_hi } else { r_lo }),
            X64Loc::PairSpill(s0, s1) => {
                let slot = if hi { s1 } else { s0 };
                let adj = if self.has_dyn_alloca { 0 } else { sp_adj };
                x64::load_disp(buf, 8, scratch, self.frame_reg, spill_off(self.spill_base.wrapping_add(adj), slot));
                Ok(scratch)
            }
            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR pair" }),
        }
    }

    fn pair_mem_disp(buf: &mut Vec<u8, Alloc<'a>>, base: XReg, low: i32) -> (XReg, i32, i32) {
        if let Some(high) = low.checked_add(8) {
            (base, low, high)
        } else {
            x64::lea_base_disp(buf, true, R11, base, low);
            (R11, 0, 8)
        }
    }

    fn store_pair_from_scratch(&self, buf: &mut Vec<u8, Alloc<'a>>, dst_loc: X64Loc, lo_r: XReg, hi_r: XReg) {
        match dst_loc {
            X64Loc::GprPair(d_lo, d_hi) => {
                if d_lo != lo_r {
                    x64::mov_rr(buf, true, d_lo, lo_r);
                }
                if d_hi != hi_r {
                    x64::mov_rr(buf, true, d_hi, hi_r);
                }
            }
            X64Loc::PairSpill(s0, s1) => {
                x64::store_disp(buf, 8, lo_r, self.frame_reg, spill_off(self.spill_base, s0));
                x64::store_disp(buf, 8, hi_r, self.frame_reg, spill_off(self.spill_base, s1));
            }
            _ => {}
        }
    }

    /// Copies `size` bytes from `[src_reg]` into `[rsp + dst_rsp_off]` for `ParamKind::Byval`.
    /// Clobbers only `R10`/`R11` (and preserves `RAX`/`RCX` when emitting a loop for `size > 64`).
    fn emit_byval_copy(buf: &mut Vec<u8, Alloc<'a>>, dst_rsp_off: i32, src_reg: XReg, size: u32) {
        if size == 0 {
            return;
        }
        if size <= 64 {
            let mut off = 0u32;
            while off + 8 <= size {
                let d = i32_of(off);
                x64::load_disp(buf, 8, R10, src_reg, d);
                x64::store_disp(buf, 8, R10, RSP, dst_rsp_off.wrapping_add(d));
                off += 8;
            }
            if off + 4 <= size {
                let d = i32_of(off);
                x64::load_disp(buf, 4, R10, src_reg, d);
                x64::store_disp(buf, 4, R10, RSP, dst_rsp_off.wrapping_add(d));
                off += 4;
            }
            if off + 2 <= size {
                let d = i32_of(off);
                x64::load_disp(buf, 2, R10, src_reg, d);
                x64::store_disp(buf, 2, R10, RSP, dst_rsp_off.wrapping_add(d));
                off += 2;
            }
            if off < size {
                let d = i32_of(off);
                x64::load_disp(buf, 1, R10, src_reg, d);
                x64::store_disp(buf, 1, R10, RSP, dst_rsp_off.wrapping_add(d));
            }
            return;
        }
        if src_reg != R11 {
            x64::mov_rr(buf, true, R11, src_reg);
        }
        x64::push_r64(buf, RAX);
        x64::push_r64(buf, RCX);
        x64::lea_base_disp(buf, true, RCX, RSP, dst_rsp_off.wrapping_add(16));
        let bulk = size & !7;
        x64::mov_imm64(buf, RAX, u64::from(bulk));
        let loop_head = buf.len();
        x64::load_disp(buf, 8, R10, R11, 0);
        x64::store_disp(buf, 8, R10, RCX, 0);
        x64::alu_ri(buf, true, 0, R11, 8);
        x64::alu_ri(buf, true, 0, RCX, 8);
        x64::alu_ri(buf, true, 5, RAX, 8);
        let back = x64::jcc_rel32(buf, Cc::Ne);
        patch_rel32(buf, back, loop_head);
        let mut rem_off = 0i32;
        let rem = size & 7;
        if rem & 4 != 0 {
            x64::load_disp(buf, 4, R10, R11, rem_off);
            x64::store_disp(buf, 4, R10, RCX, rem_off);
            rem_off += 4;
        }
        if rem & 2 != 0 {
            x64::load_disp(buf, 2, R10, R11, rem_off);
            x64::store_disp(buf, 2, R10, RCX, rem_off);
            rem_off += 2;
        }
        if rem & 1 != 0 {
            x64::load_disp(buf, 1, R10, R11, rem_off);
            x64::store_disp(buf, 1, R10, RCX, rem_off);
        }
        x64::pop_r64(buf, RCX);
        x64::pop_r64(buf, RAX);
    }

    fn load_gpr(&self, buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg) -> Result<XReg, TierError> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::Gpr(r) => Ok(r),
            X64Loc::GprSpill(s) => {
                x64::load_disp(buf, 8, scratch, self.frame_reg, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::None => {
                self.remat_gpr(buf, v, scratch)?;
                Ok(scratch)
            }
            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" }),
        }
    }

    /// Writes `v`, which has no location, into `dst`: a constant, or a stack slot's address (a
    /// `slot_addr` folded into its memory uses).
    fn remat_gpr(&self, buf: &mut Vec<u8, Alloc<'a>>, v: u32, dst: XReg) -> Result<(), TierError> {
        let vi = to_idx(v);
        if let Some(c) = at_opt(self.const_u64, vi) {
            x64::mov_imm64(buf, dst, c);
            return Ok(());
        }
        if self.view.op(vi) == Op::SlotAddr {
            x64::lea_base_disp(
                buf,
                true,
                dst,
                self.frame_reg,
                at_i32(self.slot_at, to_idx(at_u32(self.view.data, vi))).wrapping_add(self.frame_delta),
            );
            return Ok(());
        }
        Err(TierError::Refused {
            tier: TIER,
            inst: Some(v),
            what: "x86-64 argument with no location that is neither a constant nor a slot address",
        })
    }

    fn load_xmm(&self, buf: &mut Vec<u8, Alloc<'a>>, v: u32, double: bool, scratch: XReg) -> Result<XReg, TierError> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::Xmm(r) => Ok(r),
            X64Loc::XmmSpill(s) => {
                x64::load_fp_disp(buf, double, scratch, self.frame_reg, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 XMM" }),
        }
    }

    fn dst_gpr(&self, inst: usize) -> Result<(XReg, Option<u32>), TierError> {
        match at_loc(self.loc_of, inst) {
            X64Loc::Gpr(r) => Ok((r, None)),
            X64Loc::GprSpill(s) => Ok((R10, Some(s))),
            X64Loc::None => Ok((R10, None)),
            _ => Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "expected x64 GPR dst" }),
        }
    }

    fn dst_xmm(&self, inst: usize) -> Result<(XReg, Option<u32>), TierError> {
        match at_loc(self.loc_of, inst) {
            X64Loc::Xmm(r) => Ok((r, None)),
            X64Loc::XmmSpill(s) => Ok((XMM14, Some(s))),
            X64Loc::None => Ok((XMM14, None)),
            _ => Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "expected x64 XMM dst" }),
        }
    }

    fn load_vec(&self, buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg) -> Result<XReg, TierError> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::Xmm(r) => Ok(r),
            X64Loc::VecSpill(s) => {
                x64::movdqu_load(buf, scratch, self.frame_reg, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::Vec256Spill(s) => {
                x64::vmovdqu_load(buf, true, scratch, self.frame_reg, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::Vec512Spill(s) => {
                x64::avx512_vmovdqu64_load(buf, scratch, self.frame_reg, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 Vec" }),
        }
    }

    fn dst_vec(&self, inst: usize) -> Result<(XReg, Option<(u32, VecW)>), TierError> {
        match at_loc(self.loc_of, inst) {
            X64Loc::Xmm(r) => Ok((r, None)),
            X64Loc::VecSpill(s) => Ok((XMM14, Some((s, VecW::W128)))),
            X64Loc::Vec256Spill(s) => Ok((XMM14, Some((s, VecW::W256)))),
            X64Loc::Vec512Spill(s) => Ok((XMM14, Some((s, VecW::W512)))),
            X64Loc::None => Ok((XMM14, None)),
            _ => Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "expected x64 Vec dst" }),
        }
    }

    fn store_vec_spill(&self, buf: &mut Vec<u8, Alloc<'a>>, r: XReg, sp: Option<(u32, VecW)>) {
        if let Some((s, vw)) = sp {
            match vw {
                VecW::W512 => x64::avx512_vmovdqu64_store(buf, r, self.frame_reg, spill_off(self.spill_base, s)),
                VecW::W256 => x64::vmovdqu_store(buf, true, r, self.frame_reg, spill_off(self.spill_base, s)),
                VecW::W128 => x64::movdqu_store(buf, r, self.frame_reg, spill_off(self.spill_base, s)),
            }
        }
    }

    fn narrow_x64(buf: &mut Vec<u8, Alloc<'a>>, r: XReg, bits: u32) {
        match bits {
            1 => x64::alu_ri(buf, false, 4, r, 1), // and r32, 1
            8 => x64::movzx_b(buf, r, r),
            16 => x64::movzx_w(buf, r, r),
            32 => x64::mov_rr(buf, false, r, r),
            _ => {}
        }
    }

    fn extend_x64(buf: &mut Vec<u8, Alloc<'a>>, rd: XReg, rs: XReg, bits: u32, signed: bool) {
        match (bits, signed) {
            (8, true) => x64::movsx_b(buf, rd, rs),
            (8, false) => x64::movzx_b(buf, rd, rs),
            (16, true) => x64::movsx_w(buf, rd, rs),
            (16, false) => x64::movzx_w(buf, rd, rs),
            _ => {
                if rd != rs {
                    x64::mov_rr(buf, true, rd, rs);
                }
                let sh = u8_of(u64::from(64 - bits));
                x64::shift_ri(buf, true, 4, rd, sh);
                x64::shift_ri(buf, true, if signed { 7 } else { 5 }, rd, sh);
            }
        }
    }

    fn emit_cmp_x64(&self, buf: &mut Vec<u8, Alloc<'a>>, cond: IntCond, a: u32, bv: u32, op_ty: Ty) -> Result<(), TierError> {
        let bits = op_ty.bits(64);
        let ra = self.load_gpr(buf, a, R10)?;
        let signed = matches!(cond, IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge);
        if (bits == 64 || bits == 32) && at_opt(self.const_u64, to_idx(bv)) == Some(0) && matches!(cond, IntCond::Eq | IntCond::Ne) {
            x64::test_rr(buf, bits == 64, ra, ra);
        } else if (bits == 64 || bits == 32)
            && let Some(imm) = at_opt(self.const_u64, to_idx(bv)).and_then(|v| i32::try_from(v.cast_signed()).ok())
        {
            x64::alu_ri(buf, bits == 64, 7, ra, imm); // cmp ra, imm32
        } else if bits < 32 {
            let rb = self.load_gpr(buf, bv, R11)?;
            Self::extend_x64(buf, R10, ra, bits, signed);
            Self::extend_x64(buf, R11, rb, bits, signed);
            x64::alu_rr(buf, true, 0x39, R10, R11);
        } else {
            let rb = self.load_gpr(buf, bv, R11)?;
            x64::alu_rr(buf, bits != 32, 0x39, ra, rb);
        }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "edge parallel-move scratch buffers and target block range")]
    fn emit_edge_x64(
        &self,
        buf: &mut Vec<u8, Alloc<'a>>,
        gpr_m: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
        xmm_m: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
        cw: &mut Vec<(X64Loc, u64), Alloc<'a>>,
        tb: u32,
        astart: usize,
        alen: usize,
    ) -> Result<(), TierError> {
        let tp = self.view.params(Block(tb));
        gpr_m.clear();
        xmm_m.clear();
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
                        gpr_m.push((dst, src));
                    }
                }
                X64Loc::Xmm(_) | X64Loc::XmmSpill(_) | X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_) => xmm_m.push((dst, src)),
                X64Loc::GprPair(d0, d1) => match src {
                    X64Loc::GprPair(s0, s1) => {
                        gpr_m.push((X64Loc::Gpr(d0), X64Loc::Gpr(s0)));
                        gpr_m.push((X64Loc::Gpr(d1), X64Loc::Gpr(s1)));
                    }
                    X64Loc::PairSpill(s0, s1) => {
                        gpr_m.push((X64Loc::Gpr(d0), X64Loc::GprSpill(s0)));
                        gpr_m.push((X64Loc::Gpr(d1), X64Loc::GprSpill(s1)));
                    }
                    _ => {}
                },
                X64Loc::XmmPair(d0, d1) => match src {
                    X64Loc::XmmPair(s0, s1) => {
                        xmm_m.push((X64Loc::Xmm(d0), X64Loc::Xmm(s0)));
                        xmm_m.push((X64Loc::Xmm(d1), X64Loc::Xmm(s1)));
                    }
                    X64Loc::PairSpill(s0, s1) => {
                        xmm_m.push((X64Loc::Xmm(d0), X64Loc::XmmSpill(s0)));
                        xmm_m.push((X64Loc::Xmm(d1), X64Loc::XmmSpill(s1)));
                    }
                    _ => {}
                },
                X64Loc::PairSpill(d0, d1) => match src {
                    X64Loc::GprPair(s0, s1) => {
                        gpr_m.push((X64Loc::GprSpill(d0), X64Loc::Gpr(s0)));
                        gpr_m.push((X64Loc::GprSpill(d1), X64Loc::Gpr(s1)));
                    }
                    X64Loc::XmmPair(s0, s1) => {
                        xmm_m.push((X64Loc::XmmSpill(d0), X64Loc::Xmm(s0)));
                        xmm_m.push((X64Loc::XmmSpill(d1), X64Loc::Xmm(s1)));
                    }
                    X64Loc::PairSpill(s0, s1) => {
                        gpr_m.push((X64Loc::GprSpill(d0), X64Loc::GprSpill(s0)));
                        gpr_m.push((X64Loc::GprSpill(d1), X64Loc::GprSpill(s1)));
                    }
                    _ => {}
                },
                X64Loc::AsmSpill(_) => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(sv), what: "x86-64 block parameter of a multi-output asm" });
                }
                X64Loc::WideOvfSpill(_) => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(sv), what: "x86-64 block parameter of a wide overflow pair" });
                }
                X64Loc::None => {}
            }
        }
        emit_parallel_x64_gpr(buf, gpr_m, self.frame_reg, self.spill_base);
        emit_parallel_x64_xmm(buf, xmm_m, self.frame_reg, self.spill_base, self.has_ymm);
        for &(dst, val) in cw.iter() {
            match dst {
                X64Loc::Gpr(r) => x64::mov_imm64(buf, r, val),
                X64Loc::GprSpill(s) => {
                    x64::mov_imm64(buf, R10, val);
                    x64::store_disp(buf, 8, R10, self.frame_reg, spill_off(self.spill_base, s));
                }
                _ => {}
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
    emit_opt_x64_inner(view, names, call_mode, features, fast_mode, None, None, StackProtectorMode::None, alloc)
}

pub(super) fn emit_opt_x64_with_stack_protector<'a>(
    view: &View<'_>, names: &dyn Names, features: u64, fast_mode: bool,
    mode: StackProtectorMode, alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    emit_opt_x64_inner(*view, names, CallMode::GotSlot, features, fast_mode, None, None, mode, alloc)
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
    emit_opt_x64_inner(view, names, call_mode, features, false, branch_weights, None, StackProtectorMode::None, alloc).map(|(em, _)| em)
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
    emit_opt_x64_inner(view, names, call_mode, features, false, None, bpg2, StackProtectorMode::None, alloc).map(|(em, _)| em)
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
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, X64EmitStats), TierError> {
    if (view.head.attrs & blaze_lir::func::FnAttrs::NAKED) != 0 {
        if view.head.ptr_bits != 64 || view.blocks() == 0 {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "non-64-bit or empty x86-64 naked func" });
        }
        let mut out = Emitted::new_in(alloc);
        out.is_x86_64 = true;
        let mut code: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
        let range = view.block(Block(0));
        for inst in view.params(Block(0)).end..range.end {
            match view.op(inst) {
                Op::Asm => asm::emit_naked(&view, names, call_mode, &mut out, &mut code, inst, alloc)?,
                Op::Unreachable => break,
                _ => {
                    return Err(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "an instruction other than `naked_asm!` in a `#[unsafe(naked)]` x86-64 function",
                    });
                }
            }
        }
        out.code = code;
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
    let has_sse41 = has_bmi2 || has_fma || has_avx2 || has_avx512;
    check_x64_subset(&view, has_fma, has_avx2, has_avx512)?;

    // Canonicalize into dominator-respecting RPO order before linear-interval register allocation.
    let rpo_owned = blaze_lir::coldsplit::reorder_blocks_rpo(view, alloc).ok().flatten();
    let view = rpo_owned.as_ref().map_or(view, |r| r.func.view());

    let func_sig = view.sig(SigId(view.head.sig));
    let func_abi = Conv::from_byte(func_sig.conv)
        .and_then(X64Abi::of_conv)
        .ok_or(TierError::Refused { tier: TIER, inst: None, what: "unsupported x86-64 calling convention" })?;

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
    let has_ymm = (has_avx2 && (0..len).any(|i| is_vec256_ty(ty_at(view.tys, i)).is_some()))
        || (has_avx512 && (0..len).any(|i| is_vec512_ty(ty_at(view.tys, i)).is_some()))
        || uses_sdot_ymm;
    let blocks = view.blocks();
    let mut tail_calls = detect_tail_calls_x64(&view, call_mode == CallMode::DirectBl, alloc);
    let func_has_stack_or_byval = x64_stacked_bytes(&view, func_sig, func_abi) > 0
        || func_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval));
    for inst in 0..len {
        let op = view.op(inst);
        if matches!(op, Op::Call | Op::CallIndirect) && at_bool(&tail_calls, inst) {
            let at = to_idx(at_u32(view.data, inst));
            let call_sig = view.sig(SigId(at_u32(view.extra, at + 1)));
            let call_abi = Conv::from_byte(call_sig.conv).and_then(X64Abi::of_conv).unwrap_or(func_abi);
            let call_has_stack_or_byval = x64_stacked_bytes(&view, call_sig, call_abi) > 0
                || call_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval));
            if func_has_stack_or_byval || call_has_stack_or_byval {
                set_at(&mut tail_calls, inst, false);
            }
        }
    }
    let (block_order, stats) = if fast_mode {
        (
            compute_fast_block_layout(&view, alloc).order,
            X64EmitStats {
                fast_layout_hits: 1,
                exttsp_layout_hits: 0,
                pattern_fusion_skipped: 1,
            },
        )
    } else if let Some(cb) = branch_weights {
        (
            compute_block_layout_with_pgo(&view, Some(cb), alloc).order,
            X64EmitStats {
                fast_layout_hits: 0,
                exttsp_layout_hits: 1,
                pattern_fusion_skipped: 0,
            },
        )
    } else if let Some((profile, body)) = bpg2 {
        let cb = |src_block: usize, _then_target: usize| -> Option<(u64, u64)> {
            if src_block >= view.blocks() {
                return None;
            }
            let term = view.terminator(Block(u32_of(src_block)));
            if view.op(term) != Op::Br {
                return None;
            }
            let orig_inst = rpo_owned
                .as_ref()
                .and_then(|r| r.old_inst_of_new.get(term).copied())
                .unwrap_or(term);
            profile.branch_counts(body, u32_of(orig_inst))
        };
        (
            compute_block_layout_with_pgo(&view, Some(&cb), alloc).order,
            X64EmitStats {
                fast_layout_hits: 0,
                exttsp_layout_hits: 1,
                pattern_fusion_skipped: 0,
            },
        )
    } else {
        (
            compute_block_layout(&view, alloc).order,
            X64EmitStats {
                fast_layout_hits: 0,
                exttsp_layout_hits: 1,
                pattern_fusion_skipped: 0,
            },
        )
    };

    // Precompute outgoing call area size (Win64 32B home space + max stacked outgoing args)
    // and Win64 caller-local `ParamKind::Byval` copy area.
    let mut max_outgoing_bytes = 0u64;
    let mut max_win64_byval_bytes = 0u64;
    for inst in 0..len {
        let op = view.op(inst);
        if (matches!(op, Op::Call | Op::CallIndirect) && !at_bool(&tail_calls, inst))
            || matches!(op, Op::Invoke | Op::InvokeIndirect)
        {
            let at = to_idx(at_u32(view.data, inst));
            let call_sig = view.sig(SigId(at_u32(view.extra, at + 1)));
            let call_abi = Conv::from_byte(call_sig.conv).and_then(X64Abi::of_conv).unwrap_or(func_abi);
            let stacked = u64::from(x64_call_stacked_bytes(&view, inst, call_sig, call_abi));
            let shadow = u64::try_from(call_abi.shadow_bytes()).unwrap_or(0);
            max_outgoing_bytes = max_outgoing_bytes.max(shadow + stacked);
            max_win64_byval_bytes = max_win64_byval_bytes.max(x64_win64_byval_bytes(&view, call_sig, call_abi));
        } else if (matches!(op, Op::Memcpy | Op::Memset | Op::Memmove | Op::Memcmp) && x64_bulk_needs_call(&view, inst))
            || op == Op::Frem
        {
            let shadow = u64::try_from(func_abi.shadow_bytes()).unwrap_or(0);
            max_outgoing_bytes = max_outgoing_bytes.max(shadow);
        }
    }
    let has_dyn_alloca = (0..len)
        .any(|i| matches!(view.op(i), Op::DynAlloca | Op::StackSave | Op::StackRestore));
    let win64_byval_base_u64 = max_outgoing_bytes.next_multiple_of(16);
    let Ok(win64_byval_base) = i32::try_from(win64_byval_base_u64) else {
        return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
    };
    let slot_base = (win64_byval_base_u64 + max_win64_byval_bytes).next_multiple_of(16);

    // 0. Layout local stack slots at `[rsp + slot_base..spill_base]`.
    //    Pack disjoint slot lifetimes when raw slots exceed 1 KiB so `EmitProfile::Fast`
    //    (which skips mid-end SROA) stays compact on large dispatchers.
    let raw_slot_bytes: u64 = view.slots.iter().map(|s| u64::from(s.size)).sum();
    let (slot_at, slot_cursor) = if view.slots.len() > 1
        && raw_slot_bytes > 1024
        && view.slots.iter().all(|s| s.align <= 12)
    {
        const X64_FRAME_LIMIT: u64 = 0x7fff_ffff;
        let Ok(packed) = crate::pass::frame::pack_slots(view, slot_base, X64_FRAME_LIMIT, alloc) else {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
        };
        let mut packed_slots: Vec<i32, Alloc<'a>> = Vec::with_capacity_in(packed.slot_at.len(), alloc);
        for &off in packed.slot_at.iter() {
            let Ok(off_i32) = i32::try_from(off) else {
                return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
            };
            packed_slots.push(off_i32);
        }
        (packed_slots, packed.end)
    } else {
        let mut linear_cursor = slot_base;
        let mut linear_slots: Vec<i32, Alloc<'a>> = Vec::with_capacity_in(view.slots.len(), alloc);
        for slot in view.slots {
            let align = 1u64 << slot.align.min(12);
            linear_cursor = linear_cursor.next_multiple_of(align);
            let Ok(off) = i32::try_from(linear_cursor) else {
                return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
            };
            linear_slots.push(off);
            linear_cursor += u64::from(slot.size);
        }
        (linear_slots, linear_cursor)
    };
    let Ok(spill_base) = i32::try_from(slot_cursor.next_multiple_of(8)) else {
        return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
    };

    // 1. Precompute block ownership, use counts, constants, and loop depths (single-slab SoAs).
    with_brand(|brand| -> Result<(Emitted<'a>, X64EmitStats), TierError> {
    let balloc = BrandedAlloc::new(alloc, brand);
    let mut inst_soa = LinearGuard::new(
        X64InstTable::from_elem_in(
            &balloc,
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
        |v| v.free(&balloc),
    );
    let mut blk_soa = LinearGuard::new(
        X64BlockTable::from_elem_in(
            &balloc,
            X64BlockRow { depth: 0, is_loop_header: false, byte_off: 0 },
            blocks,
        ),
        |v| v.free(&balloc),
    );
    let entry_params = view.params(Block(0));
    let sret_param: Option<usize> = func_sig
        .params
        .iter()
        .enumerate()
        .find_map(|(k, p)| (ParamKind::from_byte(p.kind) == Some(ParamKind::Sret)).then_some(entry_params.start + k))
        .filter(|&p| p < entry_params.end);
    let mut call_sites: Vec<(usize, X64Abi), Alloc<'a>> =
        Vec::with_capacity_in((len / 16).min(blocks.saturating_mul(2)), alloc);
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
        }
        let mut depth_delta: Vec<i64, Alloc<'a>> = if fast_mode {
            Vec::new_in(alloc)
        } else {
            let mut v = Vec::with_capacity_in(blocks.saturating_add(1), alloc);
            v.resize(blocks.saturating_add(1), 0);
            v
        };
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
                    if !has_dyn_alloca
                        && view.op(pi) == Op::SlotAddr
                        && let Some(total) = at_i32(&slot_at, to_idx(at_u32(view.data, pi))).checked_add(off)
                    {
                        set_at(fusion, inst, X64Fusion::MemRspOff { off: total });
                        inc_u32(slot_folded, pi);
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
                    let (bytes, allow_sib) = if is_vec64_ty(access_ty).is_some() {
                        (8u8, false)
                    } else if let Some((_, _, vw)) = is_x64_vec_ty(access_ty, has_avx2, has_avx512) {
                        let b = match vw {
                            VecW::W128 => 16u8,
                            VecW::W256 => 32u8,
                            VecW::W512 => 64u8,
                        };
                        (b, false)
                    } else if is_i128_mem {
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
                        if let Some(total) = at_i32(&slot_at, to_idx(at_u32(view.data, pi)))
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
                                if let Some(cv) = at_opt(const_u64, to_idx(r)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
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
                                    if (1..=3).contains(&want_sc)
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
                    if is_fp_or_vfp && (fl.0 & (Flags::CONTRACT.0 | Flags::REASSOC.0) != 0) {
                        let at = to_idx(at_u32(view.data, inst));
                        let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                        let try_mul = |flags: &[u8], m: u32, acc: u32| -> Option<(u32, u32, u32)> {
                            let mi = to_idx(m);
                            if at_u32(use_count, mi) == 1
                                && at_u32(inst_block, mi) == b
                                && view.op(mi) == Op::Fmul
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
                _ => {}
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
                X64Fusion::MemRspOff { .. } | X64Fusion::Fma { .. } => {}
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
                        Op::Sub | Op::PtrAdd => {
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
                        _ => {}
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
        for b in 0..blocks {
            let bw = 1u32 << (at_u32(block_depth, b).min(4) * 3);
            for inst in view.block(Block(u32_of(b))) {
                let op = view.op(inst);
                let ty = ty_at(view.tys, inst);
                if func_abi == X64Abi::Win64
                    && (is_fp_ty(ty).is_some()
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
                                | Op::Frem
                                | Op::Bitcast
                                | Op::Memcpy
                                | Op::Memmove
                                | Op::Memset
                        ))
                {
                    win64_touches_xmm_scratch = true;
                }
                if (matches!(op, Op::Call | Op::CallIndirect) && !at_bool(&tail_calls, inst))
                    || matches!(op, Op::Invoke | Op::InvokeIndirect)
                {
                    let at = to_idx(at_u32(view.data, inst));
                    let call_sig = view.sig(SigId(at_u32(view.extra, at + 1)));
                    let call_abi = Conv::from_byte(call_sig.conv).and_then(X64Abi::of_conv).unwrap_or(func_abi);
                    call_sites.push((inst, call_abi));
                } else if matches!(op, Op::Memcpy | Op::Memset | Op::Memmove | Op::Memcmp)
                    && x64_bulk_needs_call(&view, inst)
                {
                    call_sites.push((inst, func_abi));
                } else if matches!(op, Op::TlsAddr | Op::Resume | Op::Asm | Op::Frem) {
                    call_sites.push((inst, func_abi));
                } else if is_i128_ty(ty_at(view.tys, inst))
                    && matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::FptoSi | Op::FptoUi)
                {
                    call_sites.push((inst, func_abi));
                } else if matches!(op, Op::SitoFp | Op::UitoFp)
                    && is_i128_ty(ty_at(view.tys, to_idx(at_u32(view.data, inst))))
                {
                    call_sites.push((inst, func_abi));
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
        let mut header_max_term: Vec<usize, Alloc<'a>> = Vec::with_capacity_in(blocks, alloc);
        header_max_term.resize(blocks, 0);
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
            let mut headers: Vec<(usize, usize), Alloc<'a>> =
                Vec::with_capacity_in(n_active_headers, alloc);
            for tb in 0..blocks {
                let max_term = at_usize(&header_max_term, tb);
                if max_term > 0 {
                    let tstart = view.block(Block(u32_of(tb))).start;
                    if let Some(last) = headers.last_mut()
                        && last.0 == tstart
                    {
                        last.1 = last.1.max(max_term);
                    } else {
                        headers.push((tstart, max_term));
                    }
                }
            }
            let h_len = headers.len();
            let mut seg: Vec<usize, Alloc<'a>> = Vec::with_capacity_in(h_len.saturating_mul(2), alloc);
            seg.resize(h_len.saturating_mul(2), 0);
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
                        if is_fp_ty(rty).is_some() {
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

        let mut active_gpr: Vec<ActiveX64, Alloc<'a>> = Vec::with_capacity_in(16, alloc);
        let mut active_xmm: Vec<ActiveX64, Alloc<'a>> = Vec::with_capacity_in(16, alloc);
        let mut gpr_used = [false; 16];
        let mut xmm_used = [false; 16];
        let mut spill_busy: Vec<usize, Alloc<'a>> = Vec::with_capacity_in(64, alloc);

        let alloc_spill = |busy: &mut Vec<usize, Alloc<'a>>, cnt: &mut u32, start: usize, end: usize| -> u32 {
            for (idx, until) in busy.iter_mut().enumerate() {
                if *until < start {
                    *until = end;
                    return u32_of(idx);
                }
            }
            let s = *cnt;
            *cnt += 1;
            busy.push(end);
            s
        };

        let caller_gprs = func_abi.caller_saved_gprs();
        let callee_gprs = func_abi.callee_saved_gprs();
        let caller_xmms = func_abi.caller_saved_xmms();
        let callee_xmms = func_abi.callee_saved_xmms();
        debug_assert!(call_sites.windows(2).all(|w| w[0].0 < w[1].0));
        let mut next_sysv_call = 0usize;
        let mut next_win64_call = 0usize;

        for inst in 0..len {
            let mut w = 0;
            while let Some(&a) = active_gpr.get(w) {
                if a.end < inst {
                    set_at(&mut gpr_used, to_idx(a.reg), false);
                    active_gpr.remove_swap(w);
                } else {
                    w += 1;
                }
            }
            let mut w = 0;
            while let Some(&a) = active_xmm.get(w) {
                if a.end < inst {
                    set_at(&mut xmm_used, to_idx(a.reg), false);
                    active_xmm.remove_swap(w);
                } else {
                    w += 1;
                }
            }
            let inst_ty = ty_at(view.tys, inst);
            if has_flag(inst_flags, inst, X64_SKIP_EMIT)
                || inst_ty == Ty::NONE
                || !has_flag(inst_flags, inst, X64_HAS_ANY_USE)
            {
                continue;
            }
            // An `asm!` block's two or more outputs: a contiguous spill slot each.
            if let Some(at) = asm::member_slots(&view, inst, at_usize(last_use, inst), &mut num_spills, &mut spill_busy) {
                set_at(loc_of, inst, at);
                continue;
            }
            // A `{ i128, iN }` wide overflow pair: 3 contiguous spill slots (`lo`, `hi`, `overflow`).
            if is_x64_wide_ovf_pair(&view, inst_ty) {
                let base_slot = num_spills;
                num_spills += 3;
                let end_pos = at_usize(last_use, inst);
                spill_busy.push(end_pos);
                spill_busy.push(end_pos);
                spill_busy.push(end_pos);
                set_at(loc_of, inst, X64Loc::WideOvfSpill(base_slot));
                continue;
            }
            let pp = at_u32(phi_partner, inst);
            if at_u8(hint, inst) == u8::MAX && pp != u32::MAX {
                match at_loc(loc_of, to_idx(pp)) {
                    X64Loc::Gpr(r) | X64Loc::Xmm(r) => set_at(hint, inst, r),
                    _ => {}
                }
            }
            let end = at_usize(last_use, inst);
            // O(1) amortized call-crossing check over strictly-increasing `call_sites`.
            while let Some(&(c, cabi)) = call_sites.get(next_sysv_call) {
                if c > inst && cabi == X64Abi::SysV64 {
                    break;
                }
                next_sysv_call += 1;
            }
            while let Some(&(c, cabi)) = call_sites.get(next_win64_call) {
                if c > inst && cabi == X64Abi::Win64 {
                    break;
                }
                next_win64_call += 1;
            }
            let crosses_sysv_call = call_sites.get(next_sysv_call).is_some_and(|&(c, _)| c < end);
            let crosses_win64_call = call_sites.get(next_win64_call).is_some_and(|&(c, _)| c < end);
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
            if let Some(pkind) = pair_kind {
                match pkind {
                    X64PairKind::GprGpr => {
                        let pick = |used: &[bool; 16]| -> Option<XReg> {
                            if crosses_any_call {
                                callee_gprs.iter().copied().find(|&r| !at_bool(used, to_idx(r)) && gpr_survives(r))
                            } else {
                                caller_gprs
                                    .iter()
                                    .copied()
                                    .chain(callee_gprs.iter().copied())
                                    .find(|&r| !at_bool(used, to_idx(r)))
                            }
                        };
                        if let Some(r0) = pick(&gpr_used) {
                            set_at(&mut gpr_used, to_idx(r0), true);
                            if let Some(r1) = pick(&gpr_used) {
                                set_at(&mut gpr_used, to_idx(r1), true);
                                if func_abi.is_callee_saved_gpr(r0) {
                                    set_at(&mut used_callee, to_idx(r0), true);
                                }
                                if func_abi.is_callee_saved_gpr(r1) {
                                    set_at(&mut used_callee, to_idx(r1), true);
                                }
                                set_at(loc_of, inst, X64Loc::GprPair(r0, r1));
                                active_gpr.push(ActiveX64 { end, reg: r0, inst, weight: u32::MAX });
                                active_gpr.push(ActiveX64 { end, reg: r1, inst, weight: u32::MAX });
                            } else {
                                set_at(&mut gpr_used, to_idx(r0), false);
                                let s0 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                                let s1 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                                set_at(loc_of, inst, X64Loc::PairSpill(s0, s1));
                            }
                        } else {
                            let s0 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                            let s1 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                            set_at(loc_of, inst, X64Loc::PairSpill(s0, s1));
                        }
                    }
                    X64PairKind::XmmXmm => {
                        let pick = |used: &[bool; 16]| -> Option<XReg> {
                            if crosses_any_call {
                                callee_xmms.iter().copied().find(|&r| !at_bool(used, to_idx(r)) && xmm_survives(r))
                            } else {
                                caller_xmms
                                    .iter()
                                    .copied()
                                    .chain(callee_xmms.iter().copied())
                                    .find(|&r| !at_bool(used, to_idx(r)))
                            }
                        };
                        if let Some(r0) = pick(&xmm_used) {
                            set_at(&mut xmm_used, to_idx(r0), true);
                            if let Some(r1) = pick(&xmm_used) {
                                set_at(&mut xmm_used, to_idx(r1), true);
                                if func_abi.is_callee_saved_xmm(r0) {
                                    set_at(&mut used_callee_xmm, to_idx(r0), true);
                                }
                                if func_abi.is_callee_saved_xmm(r1) {
                                    set_at(&mut used_callee_xmm, to_idx(r1), true);
                                }
                                set_at(loc_of, inst, X64Loc::XmmPair(r0, r1));
                                active_xmm.push(ActiveX64 { end, reg: r0, inst, weight: u32::MAX });
                                active_xmm.push(ActiveX64 { end, reg: r1, inst, weight: u32::MAX });
                            } else {
                                set_at(&mut xmm_used, to_idx(r0), false);
                                let s0 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                                let s1 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                                set_at(loc_of, inst, X64Loc::PairSpill(s0, s1));
                            }
                        } else {
                            let s0 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                            let s1 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                            set_at(loc_of, inst, X64Loc::PairSpill(s0, s1));
                        }
                    }
                    X64PairKind::Mixed => {
                        let s0 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                        let s1 = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
                        set_at(loc_of, inst, X64Loc::PairSpill(s0, s1));
                    }
                }
                continue;
            }

            let vinfo = is_x64_vec_ty(inst_ty, has_avx2, has_avx512);
            let is_mask = is_vec_mask_ty(inst_ty).is_some();
            let is_vec = vinfo.is_some() || is_mask;
            let vec_w = match vinfo {
                Some((_, _, vw)) => vw,
                None if is_mask && has_ymm && {
                    let at = to_idx(at_u32(view.data, inst));
                    view.op(inst) == Op::Icmp && is_vec256_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at + 1)))).is_some()
                } => VecW::W256,
                None => VecW::W128,
            };
            if is_fp_ty(inst_ty).is_some() || is_vec {
                let alloc_vec_spill = |busy: &mut Vec<usize, Alloc<'a>>, cnt: &mut u32, start: usize, end: usize, slots: usize| -> u32 {
                    if busy.len() >= slots {
                        for idx in 0..=(busy.len() - slots) {
                            if (0..slots).all(|k| at_usize(busy, idx + k) < start) {
                                for k in 0..slots {
                                    set_at(busy, idx + k, end);
                                }
                                return u32_of(idx);
                            }
                        }
                    }
                    let s = *cnt;
                    *cnt += u32_of(slots);
                    for _ in 0..slots {
                        busy.push(end);
                    }
                    s
                };
                let spill_loc = |busy: &mut Vec<usize, Alloc<'a>>, cnt: &mut u32| -> X64Loc {
                    if is_vec {
                        match vec_w {
                            VecW::W512 => X64Loc::Vec512Spill(alloc_vec_spill(busy, cnt, inst, end, 8)),
                            VecW::W256 => X64Loc::Vec256Spill(alloc_vec_spill(busy, cnt, inst, end, 4)),
                            VecW::W128 => X64Loc::VecSpill(alloc_vec_spill(busy, cnt, inst, end, 2)),
                        }
                    } else {
                        X64Loc::XmmSpill(alloc_spill(busy, cnt, inst, end))
                    }
                };
                // On Win64, scalar FP and 128-bit XMM survive Win64 calls in `xmm6..xmm13`!
                // YMM/ZMM upper lanes are always caller-saved on both SysV64 and Win64.
                let can_use_cs_xmm = !is_vec || vec_w == VecW::W128;
                let h = at_u8(hint, inst);
                let chosen = if crosses_any_call {
                    if can_use_cs_xmm {
                        if h != u8::MAX && h < 14 && !at_bool(&xmm_used, to_idx(h)) && xmm_survives(h) {
                            Some(h)
                        } else {
                            callee_xmms.iter().copied().find(|&r| !at_bool(&xmm_used, to_idx(r)) && xmm_survives(r))
                        }
                    } else {
                        None
                    }
                } else if h != u8::MAX && !at_bool(&xmm_used, to_idx(h)) && h < 14 {
                    Some(h)
                } else {
                    caller_xmms
                        .iter()
                        .copied()
                        .chain(callee_xmms.iter().copied())
                        .find(|&r| !at_bool(&xmm_used, to_idx(r)))
                };
                if let Some(r) = chosen {
                    set_at(loc_of, inst, X64Loc::Xmm(r));
                    set_at(&mut xmm_used, to_idx(r), true);
                    if func_abi.is_callee_saved_xmm(r) {
                        set_at(&mut used_callee_xmm, to_idx(r), true);
                    }
                    active_xmm.push(ActiveX64 { end, reg: r, inst, weight });
                } else {
                    set_at(loc_of, inst, spill_loc(&mut spill_busy, &mut num_spills));
                }
            } else {
                let h = at_u8(hint, inst);
                let chosen = if crosses_any_call {
                    if h != u8::MAX && gpr_survives(h) && !at_bool(&gpr_used, to_idx(h)) && h != RSP && h != RBP && h != R10 && h != R11 {
                        Some(h)
                    } else {
                        callee_gprs.iter().copied().find(|&r| !at_bool(&gpr_used, to_idx(r)) && gpr_survives(r))
                    }
                } else if h != u8::MAX && !at_bool(&gpr_used, to_idx(h)) && h != RSP && h != RBP && h != R10 && h != R11 {
                    Some(h)
                } else {
                    caller_gprs
                        .iter()
                        .copied()
                        .chain(callee_gprs.iter().copied())
                        .find(|&r| !at_bool(&gpr_used, to_idx(r)))
                };
                if let Some(r) = chosen {
                    set_at(loc_of, inst, X64Loc::Gpr(r));
                    set_at(&mut gpr_used, to_idx(r), true);
                    if func_abi.is_callee_saved_gpr(r) {
                        set_at(&mut used_callee, to_idx(r), true);
                    }
                    active_gpr.push(ActiveX64 { end, reg: r, inst, weight });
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
                        let s = alloc_spill(&mut spill_busy, &mut num_spills, victim.inst, victim.end);
                        set_at(loc_of, victim.inst, X64Loc::GprSpill(s));
                        set_at(loc_of, inst, X64Loc::Gpr(victim.reg));
                        if func_abi.is_callee_saved_gpr(victim.reg) {
                            set_at(&mut used_callee, to_idx(victim.reg), true);
                        }
                        active_gpr.push(ActiveX64 { end, reg: victim.reg, inst, weight });
                    } else {
                        let s = alloc_spill(&mut spill_busy, &mut num_spills, inst, end);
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
    let emitted = emit_x64_body(
        view,
        names,
        call_mode,
        func_abi,
        has_bmi2,
        has_fma,
        has_avx2,
        has_avx512,
        has_sse41,
        has_ymm,
        len,
        win64_byval_base,
        spill_base,
        num_spills,
        !call_sites.is_empty(),
        has_dyn_alloca,
        sret_param,
        &used_callee,
        &used_callee_xmm,
        &slot_at,
        &tail_calls,
        &block_order,
        entry_params,
        const_u64,
        fusion,
        inst_flags,
        loc_of,
        is_loop_header,
        block_byte_off,
        stack_protector,
        alloc,
    )?;
    Ok((emitted, stats))
    })
}

#[expect(clippy::too_many_arguments, reason = "Phase 4 x86-64 machine-code emission state from Phases 0-3")]
fn emit_x64_body<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    func_abi: X64Abi,
    has_bmi2: bool,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
    has_sse41: bool,
    has_ymm: bool,
    len: usize,
    win64_byval_base: i32,
    spill_base: i32,
    num_spills: u32,
    has_calls: bool,
    has_dyn_alloca: bool,
    sret_param: Option<usize>,
    used_callee: &[bool],
    used_callee_xmm: &[bool],
    slot_at: &[i32],
    tail_calls: &[bool],
    block_order: &[usize],
    entry_params: core::ops::Range<usize>,
    const_u64: &[Option<u64>],
    fusion: &[X64Fusion],
    inst_flags: &[u8],
    loc_of: &[X64Loc],
    is_loop_header: &[bool],
    block_byte_off: &mut [usize],
    stack_protector: StackProtectorMode,
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    let mut code: Vec<u8, Alloc<'a>> = Vec::with_capacity_in(len * 6 + 32, alloc);
    let mut patches: Vec<Rel32Patch, Alloc<'a>> =
        Vec::with_capacity_in(block_order.len().saturating_mul(2), alloc);
    let mut jt_patches: Vec<JumpTablePatch, Alloc<'a>> = Vec::with_capacity_in(16, alloc);
    let mut guard_patches = Vec::new_in(alloc);
    let mut out = Emitted::new_in(alloc);
    out.is_x86_64 = true;

    let mut saved_cs: Vec<XReg, Alloc<'a>> = Vec::with_capacity_in(7, alloc);
    for &r in func_abi.callee_saved_gprs() {
        if at_bool(used_callee, to_idx(r)) {
            saved_cs.push(r);
        }
    }
    let mut saved_cs_xmm: Vec<XReg, Alloc<'a>> = Vec::with_capacity_in(10, alloc);
    for &x in func_abi.all_callee_saved_xmms() {
        if at_bool(used_callee_xmm, to_idx(x)) {
            saved_cs_xmm.push(x);
        }
    }
    let func_sig = view.sig(SigId(view.head.sig));
    let has_incoming_stack_args = x64_stacked_bytes(&view, func_sig, func_abi) > 0;
    let spills_end = u64::try_from(spill_base).unwrap_or(0) + u64::from(num_spills) * 8;
    let xmm_save_base_u64 = if saved_cs_xmm.is_empty() { spills_end } else { spills_end.next_multiple_of(16) };
    let Ok(xmm_save_base) = i32::try_from(xmm_save_base_u64) else {
        return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
    };
    let raw_frame = xmm_save_base_u64 + u64::try_from(saved_cs_xmm.len()).unwrap_or(0) * 16;
    // A SysV64 C-variadic definition: its register save area, 16-aligned past the rest of the frame.
    let is_variadic = func_abi == X64Abi::SysV64
        && view.sigs.get(SigId(view.head.sig).index()).is_some_and(|s| s.bits & blaze_lir::func::SigRec::VARIADIC != 0);
    let va_save_at = is_variadic.then(|| raw_frame.next_multiple_of(16));
    let raw_frame = va_save_at.map_or(raw_frame, |at| at + X64_VA_SAVE_BYTES);
    let has_landing = (0..view.blocks()).any(|b| view.block_kind(Block(u32_of(b))).is_landing());
    let mut needs_frame = has_calls
        || has_landing
        || has_dyn_alloca
        || !saved_cs.is_empty()
        || !saved_cs_xmm.is_empty()
        || raw_frame > 0
        || has_incoming_stack_args
        || is_variadic;
    // SysV64/Win64: on entry `rsp % 16 == 8`; `push rbp` makes `rsp % 16 == 0`; ensure total pushes + frame_bytes % 16 == 0!
    let cs_odd = saved_cs.len() % 2 == 1;
    let mut frame_bytes: i32 = if raw_frame == 0 && !cs_odd {
        0
    } else {
        let mut f = raw_frame.next_multiple_of(16);
        if cs_odd {
            f = (raw_frame + 8).next_multiple_of(16).saturating_sub(8);
            if f < raw_frame {
                f += 16;
            }
        }
        i32::try_from(f).map_err(|_| TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" })?
    };

    let guard_plan = stack_protect::stack_protector_policy(&view, stack_protector)
        .place(frame_bytes as u32)
        .ok_or(TierError::Refused { tier: TIER, inst: None, what: "stack protector frame overflow" })?;
    let stack_guard_disp = if guard_plan.needs_guard {
        if func_abi != X64Abi::SysV64 {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "stack protector requires the Linux SysV runtime" });
        }
        needs_frame = true;
        frame_bytes = frame_bytes.checked_add(guard_plan.frame_delta as i32)
            .ok_or(TierError::Refused { tier: TIER, inst: None, what: "stack protector frame overflow" })?;
        // The guard is immediately above the padded RSP-relative locals, spills and XMM
        // saves, and immediately below the RBP-relative push area.
        Some(guard_plan.guard_slot_offset as i32 - frame_bytes - i32_of(saved_cs.len()) * 8)
    } else {
        None
    };

    if needs_frame {
        let mut x_pairs = 0u8;
        for (bit, &cs_reg) in X64Abi::SysV64.callee_saved_gprs().iter().enumerate() {
            if saved_cs.contains(&cs_reg) {
                x_pairs |= 1u8 << u8_of(bit);
            }
        }
        let mut d_pairs = 0u8;
        if func_abi == X64Abi::Win64 {
            if saved_cs.contains(&RDI) {
                d_pairs |= 1 << 0;
            }
            if saved_cs.contains(&RSI) {
                d_pairs |= 1 << 1;
            }
            if !saved_cs_xmm.is_empty() {
                d_pairs |= 1 << 2;
            }
        }
        let cs_bytes = u32_of(saved_cs.len()).saturating_mul(8);
        let fb = u32::try_from(frame_bytes).unwrap_or(0);
        out.frame = cs_bytes.saturating_add(fb);
        out.unwind_frame = Some(Frame { x_pairs, d_pairs });

        x64::push_r64(&mut code, RBP);
        x64::mov_rr(&mut code, true, RBP, RSP);
        for &r in saved_cs.iter() {
            x64::push_r64(&mut code, r);
        }
        if frame_bytes > 0 {
            x64::alu_ri(&mut code, true, 5, RSP, frame_bytes); // sub rsp, frame_bytes
        }
        if let Some(disp) = stack_guard_disp {
            stack_protect::emit_x86_64_prologue_canary(&mut code, disp, LINUX_X86_64_CANARY_OFFSET);
        }
        for (k, &x) in saved_cs_xmm.iter().enumerate() {
            let off = xmm_save_base.wrapping_add(i32_of(k).wrapping_mul(16));
            x64::movdqu_store(&mut code, x, RSP, off);
        }
    }

    let cs_bytes_i32 = i32_of(saved_cs.len()).wrapping_mul(8);
    // The C-variadic register save area, filled before any named parameter leaves its register:
    // every argument GPR, then every argument XMM (whole: `al` only bounds how many the caller
    // set, and storing all eight is what the area's layout asks).
    let va_start = match va_save_at {
        Some(at) => {
            let Ok(at) = i32::try_from(at) else {
                return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
            };
            let save_rbp = at.wrapping_sub(cs_bytes_i32).wrapping_sub(frame_bytes);
            for (k, &r) in SYSV64_ABI.arg_gprs.iter().enumerate() {
                x64::store_disp(&mut code, 8, r, RBP, save_rbp.wrapping_add(i32_of(k).wrapping_mul(8)));
            }
            for (k, &x) in SYSV64_ABI.arg_fps.iter().enumerate() {
                x64::movdqu_store(&mut code, x, RBP, save_rbp.wrapping_add(48).wrapping_add(i32_of(k).wrapping_mul(16)));
            }
            let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
            for (k, p) in func_sig.params.iter().enumerate() {
                let _ = next_x64_arg(&view, func_abi, k, p, &mut gi, &mut fi, &mut sb);
            }
            Some(X64VaStart {
                save_rbp,
                gp_offset: u32_of(gi.min(SYSV64_ABI.arg_gprs.len()) * 8),
                fp_offset: u32_of(48 + fi.min(SYSV64_ABI.arg_fps.len()) * 16),
                overflow_rbp: func_abi.incoming_stack_base().wrapping_add(i32_of(sb)),
            })
        }
        None => None,
    };
    let frame_reg = if has_dyn_alloca { RBP } else { RSP };
    let frame_delta = if has_dyn_alloca { -(cs_bytes_i32.wrapping_add(frame_bytes)) } else { 0 };
    let spill_base = spill_base.wrapping_add(frame_delta);

    let ctx = X64EmitCtx {
        view,
        va_start,
        names,
        call_mode,
        func_abi,
        has_bmi2,
        has_fma,
        has_avx2,
        has_avx512,
        has_sse41,
        has_ymm,
        needs_frame,
        has_landing,
        has_dyn_alloca,
        frame_reg,
        frame_delta,
        cs_bytes: cs_bytes_i32,
        frame_bytes,
        stack_guard_disp,
        win64_byval_base,
        spill_base,
        xmm_save_base,
        sret_param,
        saved_cs: &saved_cs,
        saved_cs_xmm: &saved_cs_xmm,
        slot_at,
        tail_calls,
        const_u64,
        fusion,
        loc_of,
        alloc,
    };

    // Marshal SysV64 / Win64 entry arguments (registers + incoming stack slots + byval) into allocated locs.
    let mut gpr_moves: Vec<(X64Loc, X64Loc), Alloc<'a>> = Vec::with_capacity_in(16, alloc);
    let mut xmm_moves: Vec<(X64Loc, X64Loc), Alloc<'a>> = Vec::with_capacity_in(16, alloc);
    let mut const_writes: Vec<(X64Loc, u64), Alloc<'a>> = Vec::with_capacity_in(8, alloc);
    {
        #[derive(Clone, Copy)]
        enum IncomingStack {
            Scalar(usize, u32),
            Pair(usize, u32),
            ByvalAddr(usize, u32),
        }
        let (mut gi, mut fi, mut sb) = (0usize, 0usize, 0u32);
        let mut stack_loads: Vec<IncomingStack, Alloc<'a>> =
            Vec::with_capacity_in(func_sig.params.len(), alloc);
        for (k, p) in (entry_params.start..entry_params.end).enumerate() {
            let Some(param_rec) = func_sig.params.get(k) else {
                continue;
            };
            let dst = at_loc(loc_of, p);
            match next_x64_arg(&view, func_abi, k, param_rec, &mut gi, &mut fi, &mut sb) {
                X64ArgLoc::Gpr(reg) | X64ArgLoc::Win64ByvalGpr { reg, .. } => {
                    if dst != X64Loc::None {
                        gpr_moves.push((dst, X64Loc::Gpr(reg)));
                    }
                }
                X64ArgLoc::GprPair(r_lo, r_hi) => match dst {
                    X64Loc::GprPair(d_lo, d_hi) => {
                        gpr_moves.push((X64Loc::Gpr(d_lo), X64Loc::Gpr(r_lo)));
                        gpr_moves.push((X64Loc::Gpr(d_hi), X64Loc::Gpr(r_hi)));
                    }
                    X64Loc::PairSpill(s0, s1) => {
                        gpr_moves.push((X64Loc::GprSpill(s0), X64Loc::Gpr(r_lo)));
                        gpr_moves.push((X64Loc::GprSpill(s1), X64Loc::Gpr(r_hi)));
                    }
                    _ => {}
                },
                X64ArgLoc::Xmm(reg) => {
                    if dst != X64Loc::None {
                        xmm_moves.push((dst, X64Loc::Xmm(reg)));
                    }
                }
                X64ArgLoc::Stack(stack_off) | X64ArgLoc::Win64ByvalStack { stack_off, .. } => {
                    if dst != X64Loc::None {
                        stack_loads.push(IncomingStack::Scalar(p, stack_off));
                    }
                }
                X64ArgLoc::StackPair(stack_off) => {
                    if dst != X64Loc::None {
                        stack_loads.push(IncomingStack::Pair(p, stack_off));
                    }
                }
                X64ArgLoc::SysVByval { stack_off, .. } => {
                    if dst != X64Loc::None {
                        stack_loads.push(IncomingStack::ByvalAddr(p, stack_off));
                    }
                }
            }
        }
        emit_parallel_x64_gpr(&mut code, &mut gpr_moves, frame_reg, spill_base);
        emit_parallel_x64_xmm(&mut code, &mut xmm_moves, frame_reg, spill_base, has_ymm);
        let in_base = func_abi.incoming_stack_base();
        for &item in stack_loads.iter() {
            match item {
                IncomingStack::Scalar(p, stack_off) => {
                    let ty = ty_at(view.tys, p);
                    let off = in_base.wrapping_add(i32_of(stack_off));
                    let dst = at_loc(loc_of, p);
                    if let Some(double) = is_fp_ty(ty) {
                        match dst {
                            X64Loc::Xmm(r) => x64::load_fp_disp(&mut code, double, r, RBP, off),
                            X64Loc::XmmSpill(s) => {
                                x64::load_fp_disp(&mut code, double, XMM14, RBP, off);
                                x64::store_fp_disp(&mut code, double, XMM14, frame_reg, spill_off(spill_base, s));
                            }
                            _ => {}
                        }
                    } else {
                        match dst {
                            X64Loc::Gpr(r) => x64::load_disp(&mut code, 8, r, RBP, off),
                            X64Loc::GprSpill(s) => {
                                x64::load_disp(&mut code, 8, R10, RBP, off);
                                if ty.bits(64) < 64 {
                                    X64EmitCtx::narrow_x64(&mut code, R10, ty.bits(64));
                                }
                                x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s));
                            }
                            _ => {}
                        }
                    }
                }
                IncomingStack::Pair(p, stack_off) => {
                    let off = in_base.wrapping_add(i32_of(stack_off));
                    let dst = at_loc(loc_of, p);
                    match dst {
                        X64Loc::GprPair(d_lo, d_hi) => {
                            x64::load_disp(&mut code, 8, d_lo, RBP, off);
                            x64::load_disp(&mut code, 8, d_hi, RBP, off.wrapping_add(8));
                        }
                        X64Loc::PairSpill(s0, s1) => {
                            x64::load_disp(&mut code, 8, R10, RBP, off);
                            x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s0));
                            x64::load_disp(&mut code, 8, R10, RBP, off.wrapping_add(8));
                            x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s1));
                        }
                        _ => {}
                    }
                }
                IncomingStack::ByvalAddr(p, stack_off) => {
                    let off = in_base.wrapping_add(i32_of(stack_off));
                    match at_loc(loc_of, p) {
                        X64Loc::Gpr(r) => x64::lea_base_disp(&mut code, true, r, RBP, off),
                        X64Loc::GprSpill(s) => {
                            x64::lea_base_disp(&mut code, true, R10, RBP, off);
                            x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s));
                        }
                        _ => {}
                    }
                }
            }
        }
        for p in entry_params {
            let ty = ty_at(view.tys, p);
            if is_fp_ty(ty).is_some() || is_i128_ty(ty) || ty.bits(64) >= 64 {
                continue;
            }
            match at_loc(loc_of, p) {
                X64Loc::Gpr(r) => X64EmitCtx::narrow_x64(&mut code, r, ty.bits(64)),
                X64Loc::GprSpill(s) => {
                    x64::load_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s));
                    X64EmitCtx::narrow_x64(&mut code, R10, ty.bits(64));
                    x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s));
                }
                _ => {}
            }
        }
    }

    // Emit blocks in hot-first order (cold/trap blocks sunk; loop headers 16B-aligned with optimal NOPs)!
    for (order_idx, &b) in block_order.iter().enumerate() {
        let next_block = block_order.get(order_idx + 1).copied();
        if b != 0 && at_bool(is_loop_header, b) {
            let rem = code.len() % 16;
            if rem != 0 {
                x64::emit_nops(&mut code, 16 - rem);
            }
        }
        set_at(block_byte_off, b, code.len());
        let range = view.block(Block(u32_of(b)));
        // A landing block's one parameter is the exception, which the unwinder left in `rax`
        // (the Itanium ABI's first data register on x86-64).
        if view.block_kind(Block(u32_of(b))).is_landing() {
            for p in view.params(Block(u32_of(b))) {
                match at_loc(loc_of, p) {
                    X64Loc::Gpr(r) if r != RAX => x64::mov_rr(&mut code, true, r, RAX),
                    X64Loc::GprSpill(s) => x64::store_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s)),
                    _ => {}
                }
            }
        }
        let mut inst = range.start;
        while inst < range.end {
            if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                inst += 1;
                continue;
            }
            if asm::emit(&ctx, &mut out, &mut code, inst)? {
                inst += 1;
                continue;
            }
            let op = view.op(inst);
            let ty = ty_at(view.tys, inst);
            let fp_ty = is_fp_ty(ty);
            let vec_ty = is_x64_vec_ty(ty, has_avx2, has_avx512);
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
            if !x64_op_has_side_effect(op) && loc == X64Loc::None {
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
                emit_x64_i128_inst(&ctx, code, &mut out, &mut gpr_moves, inst, op, ty, bits)?;
            code = next_code;
            if i128_handled {
                inst += 1;
                continue;
            }
            let (next_code, alu_handled) = emit_x64_alu_mem_inst(
                &ctx,
                code,
                &mut out,
                &mut gpr_moves,
                &mut const_writes,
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
                &ctx,
                code,
                &mut out,
                &mut patches,
                &mut jt_patches,
                &mut guard_patches,
                &mut gpr_moves,
                &mut xmm_moves,
                &mut const_writes,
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
    for p in &patches {
        let target_off = at_usize(block_byte_off, to_idx(p.target_block));
        patch_rel32(&mut code, p.disp_at, target_off);
    }
    for jp in &jt_patches {
        let target_off = jp.target_off.unwrap_or_else(|| at_usize(block_byte_off, to_idx(jp.target_block)));
        let delta = if target_off >= jp.table_base {
            i32_of(target_off - jp.table_base)
        } else {
            i32_of(jp.table_base - target_off).wrapping_neg()
        };
        if let Some(slot) = code.get_mut(jp.entry_at..jp.entry_at + 4) {
            slot.copy_from_slice(&delta.to_le_bytes());
        }
    }

    // 6. Resolve each landing row's block number to its byte offset and populate `out.pads`.
    for row in out.unwind.iter_mut() {
        if row.action != blaze_code::unwind::Action::Continue {
            row.landing = u32_of(at_usize(block_byte_off, to_idx(row.landing)));
        }
    }
    out.pads.reserve(out.unwind.len());
    for i in 0..out.unwind.len() {
        let pad = out.unwind[i].pad();
        out.pads.push(pad);
    }

    if !guard_patches.is_empty() {
        let cold_offset = code.len();
        let got = call_mode == CallMode::GotSlot;
        let at = stack_protect::emit_x86_64_fail_block(&mut code, got);
        let target = resolve_x64_c_routine(stack_protect::STACK_CHK_FAIL, &mut out);
        let kind = if got { RelocKind::GotPc32 } else { RelocKind::Pc32 };
        out.relocs.push(Reloc { at: u32_of(at), in_relro: false, kind, target, addend: -4 });
        for &disp_at in guard_patches.iter() {
            if i32::try_from(cold_offset - (disp_at + 4)).is_err() {
                return Err(TierError::TooLarge { tier: TIER, what: "stack protector failure branch" });
            }
            patch_rel32(&mut code, disp_at, cold_offset);
        }
    }
    out.code = code;
    Ok(out)
}

fn emit_x64_vec_inst<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    mut code: Vec<u8, Alloc<'a>>,
    inst: usize,
    op: Op,
    vec_ty: Option<(u32, bool, VecW)>,
    mask_ty: Option<u32>,
) -> Result<(Vec<u8, Alloc<'a>>, bool), TierError> {
    let view = ctx.view;
    let has_fma = ctx.has_fma;
    let has_avx2 = ctx.has_avx2;
    let has_avx512 = ctx.has_avx512;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let fusion = ctx.fusion;
    let const_u64 = ctx.const_u64;
    let loc_of = ctx.loc_of;
    let load_gpr = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| ctx.load_gpr(buf, v, scratch);
    let load_xmm = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, double: bool, scratch: XReg| ctx.load_xmm(buf, v, double, scratch);
    let dst_gpr = |i: usize| ctx.dst_gpr(i);
    let dst_xmm = |i: usize| ctx.dst_xmm(i);
    let load_vec = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| ctx.load_vec(buf, v, scratch);
    let dst_vec = |i: usize| ctx.dst_vec(i);
    let store_vec_spill = |buf: &mut Vec<u8, Alloc<'a>>, r: XReg, sp: Option<(u32, VecW)>| ctx.store_vec_spill(buf, r, sp);
    let narrow_x64 = |buf: &mut Vec<u8, Alloc<'a>>, r: XReg, b: u32| X64EmitCtx::narrow_x64(buf, r, b);
    {
        {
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
                let (vd, sp) = dst_vec(inst)?;
                let mut va = load_vec(&mut code, a_v, XMM14)?;
                let mut vb = load_vec(&mut code, b_v, XMM15)?;
                let unsigned = matches!(cond, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge);
                if unsigned {
                    // Bias both operands by sign bit (`1 << (elem_bits - 1)`) so signed `pcmpgt` gives exact unsigned order!
                    let sign_bit = 1u64 << ((8u32 << vsize) - 1);
                    x64::mov_imm64(&mut code, R10, sign_bit);
                    if has_avx2 {
                        x64::mov_gpr_to_xmm(&mut code, vsize == 3, XMM14, R10);
                        x64::avx2_vpbroadcast(&mut code, l256, vsize, XMM14, XMM14);
                        if va == XMM14 {
                            // `a_v` was spilled into XMM14: reload into XMM15 first.
                            let va2 = load_vec(&mut code, a_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, va2, XMM14);
                            let vb2 = load_vec(&mut code, b_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, XMM15, vb2, XMM14);
                            va = vd;
                            vb = XMM15;
                        } else if vb == XMM14 {
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, va, XMM14);
                            let vb2 = load_vec(&mut code, b_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, XMM15, vb2, XMM14);
                            va = vd;
                            vb = XMM15;
                        } else {
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, va, XMM14);
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, XMM15, vb, XMM14);
                            va = vd;
                            vb = XMM15;
                        }
                    } else {
                        // Baseline SSE2 sign-bit splat into XMM15 (only `vsize < 3` allowed in check_x64_subset).
                        let mask32 = match vsize {
                            0 => 0x8080_8080u64,
                            1 => 0x8000_8000u64,
                            _ => 0x8000_0000u64,
                        };
                        x64::mov_imm64(&mut code, R10, mask32);
                        x64::mov_gpr_to_xmm(&mut code, false, XMM15, R10);
                        x64::pshufd(&mut code, XMM15, XMM15, 0x00);
                        if va != XMM14 {
                            x64::movdqa_rr(&mut code, XMM14, va);
                        }
                        x64::vec_int_bin(&mut code, 0xef, XMM14, XMM15);
                        if vb != vd {
                            x64::movdqa_rr(&mut code, vd, vb);
                        }
                        x64::vec_int_bin(&mut code, 0xef, vd, XMM15);
                        va = XMM14;
                        vb = vd;
                    }
                }
                let (is_eq, swap, invert) = match cond {
                    IntCond::Eq => (true, false, false),
                    IntCond::Ne => (true, false, true),
                    IntCond::Sgt | IntCond::Ugt => (false, false, false),
                    IntCond::Slt | IntCond::Ult => (false, true, false),
                    IntCond::Sle | IntCond::Ule => (false, false, true), // !(a > b)
                    IntCond::Sge | IntCond::Uge => (false, true, true),  // !(b > a)
                };
                let (lhs, rhs) = if swap { (vb, va) } else { (va, vb) };
                if has_avx2 {
                    if vsize == 3 {
                        x64::avx_vec_int_0f38(&mut code, l256, if is_eq { 0x29 } else { 0x37 }, vd, lhs, rhs);
                    } else {
                        let opc = if is_eq {
                            match vsize {
                                0 => 0x74,
                                1 => 0x75,
                                _ => 0x76,
                            }
                        } else {
                            match vsize {
                                0 => 0x64,
                                1 => 0x65,
                                _ => 0x66,
                            }
                        };
                        x64::avx_vec_int_bin_w(&mut code, l256, opc, vd, lhs, rhs);
                    }
                    if invert {
                        x64::avx_vec_int_bin_w(&mut code, l256, 0x76, XMM15, XMM15, XMM15); // all ones
                        x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, vd, XMM15);
                    }
                } else {
                    let opc = if is_eq {
                        match vsize {
                            0 => 0x74,
                            1 => 0x75,
                            _ => 0x76,
                        }
                    } else {
                        match vsize {
                            0 => 0x64,
                            1 => 0x65,
                            _ => 0x66,
                        }
                    };
                    if vd == rhs && vd != lhs {
                        x64::movdqa_rr(&mut code, XMM15, rhs);
                        x64::movdqa_rr(&mut code, vd, lhs);
                        x64::vec_int_bin(&mut code, opc, vd, XMM15);
                    } else {
                        if vd != lhs {
                            x64::movdqa_rr(&mut code, vd, lhs);
                        }
                        x64::vec_int_bin(&mut code, opc, vd, rhs);
                    }
                    if invert {
                        x64::vec_int_bin(&mut code, 0x76, XMM15, XMM15);
                        x64::vec_int_bin(&mut code, 0xef, vd, XMM15);
                    }
                }
                store_vec_spill(&mut code, vd, sp);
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
                let (rd, sp) = dst_gpr(inst)?;
                let vs = load_vec(&mut code, src, XMM14)?;
                if bits == 16 {
                    // Saturating keeps each all-ones or zero lane: its bytes then hold the lanes.
                    if vs != XMM15 {
                        x64::movdqa_rr(&mut code, XMM15, vs);
                    }
                    x64::packsswb(&mut code, XMM15, XMM15);
                    x64::movmsk(&mut code, false, 8, rd, XMM15);
                } else {
                    x64::movmsk(&mut code, vw == VecW::W256, bits, rd, vs);
                }
                // A register wider than the lanes (a 64-bit vector's, or 16-bit lanes doubled).
                if lanes < 32 {
                    x64::alu_ri(&mut code, false, 4, rd, i32_of(u64::from((1u32 << lanes) - 1)));
                }
                if let Some(s) = sp {
                    x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                }
                return Ok((code, true));
            }
            if op == Op::Shuffle {
                // Both operands stored below `rsp` (System V's 128-byte red zone: no signal
                // handler writes there), the result's lanes copied from them by `r11`, then
                // loaded. A 128- or 256-bit operand pair and result need at most 96 bytes.
                let mut o = view.operands(inst);
                let (a, b, mask) = (o.value(), o.value(), o.mask());
                let refuse = |what| TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what };
                let (lsize, _, aw) = is_x64_vec_ty(ty_at(view.tys, to_idx(a.0)), has_avx2, has_avx512).ok_or(refuse("non-vector x86-64 shuffle"))?;
                let (_, _, dw) = is_x64_vec_ty(ty_at(view.tys, inst), has_avx2, has_avx512).ok_or(refuse("non-vector x86-64 shuffle result"))?;
                let bytes = |w: VecW| -> i32 {
                    match w {
                        VecW::W128 => 16,
                        VecW::W256 => 32,
                        VecW::W512 => 64,
                    }
                };
                let size = |t: Ty, w: VecW| if is_vec64_ty(t).is_some() { 8 } else { bytes(w) };
                let (in_bytes, out_bytes) = (size(ty_at(view.tys, to_idx(a.0)), aw), size(ty_at(view.tys, inst), dw));
                if 2 * in_bytes + out_bytes > 128 {
                    return Err(refuse("an x86-64 shuffle past the 128-byte red zone"));
                }
                let lane = 1i32 << lsize;
                let lane_u8 = u8::try_from(lane).map_err(|_| refuse("x86-64 shuffle lane width"))?;
                let n = u32::try_from(in_bytes / lane).map_err(|_| refuse("x86-64 shuffle lane count"))?;
                let a_off = -(2 * in_bytes + out_bytes);
                let b_off = a_off + in_bytes;
                let out_off = b_off + in_bytes;
                let vec_store = |buf: &mut Vec<u8, Alloc<'a>>, w: VecW, r: XReg, off: i32| match w {
                    VecW::W128 => x64::movdqu_store(buf, r, RSP, off),
                    VecW::W256 => x64::vmovdqu_store(buf, true, r, RSP, off),
                    VecW::W512 => x64::avx512_vmovdqu64_store(buf, r, RSP, off),
                };
                let va = load_vec(&mut code, a.0, XMM15)?;
                vec_store(&mut code, aw, va, a_off);
                let vb = load_vec(&mut code, b.0, XMM15)?;
                vec_store(&mut code, aw, vb, b_off);
                for (i, &k) in (0i32..).zip(mask) {
                    let src = match k < n {
                        true => a_off + i32::try_from(k).map_err(|_| refuse("x86-64 shuffle lane index"))? * lane,
                        false if k < 2 * n => b_off + i32::try_from(k - n).map_err(|_| refuse("x86-64 shuffle lane index"))? * lane,
                        false => return Err(refuse("an x86-64 shuffle lane past both operands")),
                    };
                    x64::load_disp(&mut code, lane_u8, R11, RSP, src);
                    x64::store_disp(&mut code, lane_u8, R11, RSP, out_off + i * lane);
                }
                let (vd, sp) = dst_vec(inst)?;
                match dw {
                    VecW::W128 => x64::movdqu_load(&mut code, vd, RSP, out_off),
                    VecW::W256 => x64::vmovdqu_load(&mut code, true, vd, RSP, out_off),
                    VecW::W512 => x64::avx512_vmovdqu64_load(&mut code, vd, RSP, out_off),
                }
                store_vec_spill(&mut code, vd, sp);
                return Ok((code, true));
            }

            // 128-bit SSE2, 256-bit AVX2 (`ymm`), and 512-bit AVX-512 (`zmm`, 256B/iter!) vector fast path!
            if let Some((vsize, vfp, vw)) = vec_ty {
                let l256 = vw == VecW::W256;
                let l512 = vw == VecW::W512;
                match op {
                    Op::Param => {}
                    Op::Uninit => {
                        let (vd, sp) = dst_vec(inst)?;
                        if l512 {
                            x64::avx512_int_bin(&mut code, false, 0xef, vd, vd, vd);
                        } else if has_avx2 {
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, vd, vd);
                        } else {
                            x64::vec_int_bin(&mut code, 0xef, vd, vd);
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    // `bitcast` of a vector as wide / `freeze`: the same bits.
                    Op::Freeze | Op::Bitcast => {
                        let (vd, sp) = dst_vec(inst)?;
                        let vs = load_vec(&mut code, at_u32(view.data, inst), XMM14)?;
                        if vd != vs {
                            if l512 {
                                x64::avx512_int_bin(&mut code, false, 0xeb, vd, vs, vs);
                            } else if has_avx2 {
                                x64::vmovdqa_rr(&mut code, l256, vd, vs);
                            } else {
                                x64::movdqa_rr(&mut code, vd, vs);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Sext => {
                        let (vd, sp) = dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        let src_ty = ty_at(view.tys, to_idx(src_v));
                        let dst_ty = ty_at(view.tys, inst);
                        let vs = load_vec(&mut code, src_v, XMM14)?;
                        if let Some(opc) = x64_vec_int_ext_opc(true, src_ty, dst_ty, has_avx2, has_avx512) {
                            x64::vpmovx_rr(&mut code, l256, opc, vd, vs);
                        } else if vd != vs {
                            if l512 {
                                x64::avx512_int_bin(&mut code, false, 0xeb, vd, vs, vs);
                            } else if has_avx2 {
                                x64::vmovdqa_rr(&mut code, l256, vd, vs);
                            } else {
                                x64::movdqa_rr(&mut code, vd, vs);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Zext => {
                        let (vd, sp) = dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        let src_ty = ty_at(view.tys, to_idx(src_v));
                        let dst_ty = ty_at(view.tys, inst);
                        let vs = load_vec(&mut code, src_v, XMM14)?;
                        if let Some(opc) = x64_vec_int_ext_opc(false, src_ty, dst_ty, has_avx2, has_avx512) {
                            x64::vpmovx_rr(&mut code, l256, opc, vd, vs);
                        } else if has_avx2 {
                            // Compare mask (`0` or all-ones per lane) -> `0` or `1` per lane.
                            x64::mov_imm64(&mut code, R10, 1);
                            x64::mov_gpr_to_xmm(&mut code, vsize == 3, XMM15, R10);
                            x64::avx2_vpbroadcast(&mut code, l256, vsize, XMM15, XMM15);
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xdb, vd, vs, XMM15);
                        } else {
                            let one32 = match vsize {
                                0 => 0x0101_0101u64,
                                1 => 0x0001_0001u64,
                                _ => 0x0000_0001u64,
                            };
                            x64::mov_imm64(&mut code, R10, one32);
                            x64::mov_gpr_to_xmm(&mut code, false, XMM15, R10);
                            x64::pshufd(&mut code, XMM15, XMM15, 0x00);
                            if vd != vs {
                                x64::movdqa_rr(&mut code, vd, vs);
                            }
                            x64::vec_int_bin(&mut code, 0xdb, vd, XMM15);
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Trunc => {
                        let (vd, sp) = dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        let src_ty = ty_at(view.tys, to_idx(src_v));
                        let dst_ty = ty_at(view.tys, inst);
                        let vs = load_vec(&mut code, src_v, XMM14)?;
                        let src_bytes = i32_of(u64::from(src_ty.elem().bits(64) / 8));
                        let dst_bytes = i32_of(u64::from(dst_ty.elem().bits(64) / 8));
                        let dst_u8 = u8::try_from(dst_bytes).unwrap_or(1);
                        let lanes = i32_of(u64::from(dst_ty.lanes()));
                        x64::alu_ri(&mut code, true, 5, RSP, 32); // sub rsp, 32
                        x64::vmovdqu_store(&mut code, true, vs, RSP, 0);
                        for k in 1..lanes {
                            x64::load_disp(&mut code, dst_u8, R10, RSP, k * src_bytes);
                            x64::store_disp(&mut code, dst_u8, R10, RSP, k * dst_bytes);
                        }
                        x64::vmovdqu_load(&mut code, false, vd, RSP, 0);
                        x64::alu_ri(&mut code, true, 0, RSP, 32); // add rsp, 32
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Splat => {
                        let (vd, sp) = dst_vec(inst)?;
                        let src_v = at_u32(view.data, inst);
                        if !vfp && at_opt(const_u64, to_idx(src_v)) == Some(0) {
                            if l512 {
                                x64::avx512_int_bin(&mut code, false, 0xef, vd, vd, vd);
                            } else if has_avx2 {
                                x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, vd, vd);
                            } else {
                                x64::vec_int_bin(&mut code, 0xef, vd, vd);
                            }
                        } else if has_avx2 {
                            if vfp {
                                let vs = load_xmm(&mut code, src_v, vsize == 3, XMM14)?;
                                x64::avx2_vpbroadcast(&mut code, l256, vsize, vd, vs);
                            } else {
                                let rs = load_gpr(&mut code, src_v, R10)?;
                                x64::mov_gpr_to_xmm(&mut code, vsize == 3, vd, rs);
                                x64::avx2_vpbroadcast(&mut code, l256, vsize, vd, vd);
                            }
                        } else if vfp {
                            let vs = load_xmm(&mut code, src_v, vsize == 3, XMM14)?;
                            if vd != vs {
                                x64::movdqa_rr(&mut code, vd, vs);
                            }
                            if vsize == 3 {
                                x64::punpcklqdq(&mut code, vd, vd);
                            } else {
                                x64::pshufd(&mut code, vd, vd, 0x00);
                            }
                        } else {
                            let rs = load_gpr(&mut code, src_v, R10)?;
                            if vsize == 3 {
                                x64::mov_gpr_to_xmm(&mut code, true, vd, rs);
                                x64::punpcklqdq(&mut code, vd, vd);
                            } else if vsize == 2 {
                                x64::mov_gpr_to_xmm(&mut code, false, vd, rs);
                                x64::pshufd(&mut code, vd, vd, 0x00);
                            } else if vsize == 1 {
                                x64::movzx_w(&mut code, R10, rs);
                                x64::mov_rr(&mut code, false, R11, R10);
                                x64::shift_ri(&mut code, false, 4, R11, 16);
                                x64::alu_rr(&mut code, false, 0x09, R10, R11);
                                x64::mov_gpr_to_xmm(&mut code, false, vd, R10);
                                x64::pshufd(&mut code, vd, vd, 0x00);
                            } else {
                                x64::movzx_b(&mut code, R10, rs);
                                x64::imul_rri(&mut code, false, R10, R10, 0x0101_0101i32);
                                x64::mov_gpr_to_xmm(&mut code, false, vd, R10);
                                x64::pshufd(&mut code, vd, vd, 0x00);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Load => {
                        let (vd, sp) = dst_vec(inst)?;
                        let v64 = is_vec64_ty(ty_at(view.tys, inst)).is_some();
                        let emit_vld = |buf: &mut Vec<u8, Alloc<'a>>, base: XReg, off: i32| {
                            if v64 {
                                x64::load_fp_disp(buf, true, vd, base, off);
                            } else if l512 {
                                x64::avx512_vmovdqu64_load(buf, vd, base, off);
                            } else if has_avx2 {
                                x64::vmovdqu_load(buf, l256, vd, base, off);
                            } else {
                                x64::movdqu_load(buf, vd, base, off);
                            }
                        };
                        match at_fusion(fusion, inst) {
                            X64Fusion::MemRspOff { off } => emit_vld(&mut code, RSP, off),
                            X64Fusion::MemBaseOff { base, off, .. } => {
                                let rb = load_gpr(&mut code, base, R11)?;
                                emit_vld(&mut code, rb, off);
                            }
                            _ => {
                                let at = to_idx(at_u32(view.data, inst));
                                let rb = load_gpr(&mut code, at_u32(view.extra, at), R11)?;
                                let off = at_u32(view.extra, at + 1).cast_signed();
                                emit_vld(&mut code, rb, off);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (vd, sp) = dst_vec(inst)?;
                        let va = load_vec(&mut code, at_u32(view.extra, at), XMM14)?;
                        let vb = load_vec(&mut code, at_u32(view.extra, at + 1), XMM15)?;
                        if op == Op::Mul && vsize == 2 {
                            x64::avx_vec_int_0f38(&mut code, l256, 0x40, vd, va, vb); // vpmulld
                        } else {
                            let opc = match op {
                                Op::Add => match vsize {
                                    0 => 0xfc,
                                    1 => 0xfd,
                                    2 => 0xfe,
                                    _ => 0xd4,
                                },
                                Op::Sub => match vsize {
                                    0 => 0xf8,
                                    1 => 0xf9,
                                    2 => 0xfa,
                                    _ => 0xfb,
                                },
                                Op::Mul => 0xd5, // pmullw
                                Op::And => 0xdb,
                                Op::Or => 0xeb,
                                Op::Xor => 0xef,
                                _ => {
                                    return Err(TierError::Refused {
                                        tier: TIER,
                                        inst: Some(u32_of(inst)),
                                        what: "unsupported x86-64 vector int op",
                                    });
                                }
                            };
                            if l512 {
                                let w64 = matches!(op, Op::Add | Op::Sub) && vsize == 3;
                                x64::avx512_int_bin(&mut code, w64, opc, vd, va, vb);
                            } else if has_avx2 {
                                x64::avx_vec_int_bin_w(&mut code, l256, opc, vd, va, vb);
                            } else if vd == vb && vd != va {
                                x64::movdqa_rr(&mut code, XMM15, vb);
                                x64::movdqa_rr(&mut code, vd, va);
                                x64::vec_int_bin(&mut code, opc, vd, XMM15);
                            } else {
                                if vd != va {
                                    x64::movdqa_rr(&mut code, vd, va);
                                }
                                x64::vec_int_bin(&mut code, opc, vd, vb);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => {
                        let at = to_idx(at_u32(view.data, inst));
                        let a_v = at_u32(view.extra, at);
                        let b_v = at_u32(view.extra, at + 1);
                        let (vd, sp) = dst_vec(inst)?;
                        if vsize <= 1 {
                            let va = load_vec(&mut code, a_v, XMM14)?;
                            let vb = load_vec(&mut code, b_v, XMM15)?;
                            let opc = match (op, vsize) {
                                (Op::UaddSat, 0) => 0xdcu8, // [v]paddusb
                                (Op::UaddSat, _) => 0xdd,   // [v]paddusw
                                (Op::SaddSat, 0) => 0xec,   // [v]paddsb
                                (Op::SaddSat, _) => 0xed,   // [v]paddsw
                                (Op::UsubSat, 0) => 0xd8,   // [v]psubusb
                                (Op::UsubSat, _) => 0xd9,   // [v]psubusw
                                (Op::SsubSat, 0) => 0xe8,   // [v]psubsb
                                _ => 0xe9,                  // [v]psubsw
                            };
                            if has_avx2 {
                                x64::avx_vec_int_bin_w(&mut code, l256, opc, vd, va, vb);
                            } else if vd == vb && vd != va {
                                x64::movdqa_rr(&mut code, XMM15, vb);
                                x64::movdqa_rr(&mut code, vd, va);
                                x64::vec_int_bin(&mut code, opc, vd, XMM15);
                            } else {
                                if vd != va {
                                    x64::movdqa_rr(&mut code, vd, va);
                                }
                                x64::vec_int_bin(&mut code, opc, vd, vb);
                            }
                        } else if has_avx2 && vsize == 2 && op == Op::UsubSat {
                            // `usub_sat(a, b) = umax(a, b) - b`: `XMM14` never aliases `vb` (`xmm0..13` or `XMM15`).
                            let va = load_vec(&mut code, a_v, XMM14)?;
                            let vb = load_vec(&mut code, b_v, XMM15)?;
                            x64::vpmaxud(&mut code, l256, XMM14, va, vb);
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xfa, vd, XMM14, vb); // vpsubd
                        } else if has_avx2 && vsize == 2 && op == Op::UaddSat {
                            // `uadd_sat(a, b) = b + umin(a, !b)`: zero overflow, zero register aliasing.
                            let vb_tmp = load_vec(&mut code, b_v, XMM14)?;
                            x64::avx_vec_int_bin_w(&mut code, l256, 0x76, XMM15, XMM15, XMM15); // all 1s
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, XMM14, vb_tmp, XMM15); // !b
                            let va = load_vec(&mut code, a_v, XMM15)?;
                            x64::vpminud(&mut code, l256, XMM14, va, XMM14); // umin(a, !b)
                            let vb = load_vec(&mut code, b_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xfe, vd, vb, XMM14); // vpaddd
                        } else {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x86-64 vector saturating op",
                            });
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Insert => {
                        let at = to_idx(at_u32(view.data, inst));
                        let vec_v = at_u32(view.extra, at);
                        let val_v = at_u32(view.extra, at + 1);
                        let lane = at_u32(view.extra, at + 2);
                        let (vd, sp) = dst_vec(inst)?;
                        let vs = load_vec(&mut code, vec_v, XMM14)?;
                        let vec_bytes: i32 = if l256 { 32 } else { 16 };
                        let lane_bytes: i32 = 1i32 << vsize;
                        let lane_off = i32_of(lane) * lane_bytes;
                        let lane_u8 = u8::try_from(lane_bytes).map_err(|_| TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "x86-64 vector insert lane width",
                        })?;
                        // Load scalar before adjusting `RSP` so any frame-relative spill load stays valid.
                        if vfp {
                            let vf = load_xmm(&mut code, val_v, vsize == 3, XMM15)?;
                            x64::alu_ri(&mut code, true, 5, RSP, vec_bytes);
                            if has_avx2 {
                                x64::vmovdqu_store(&mut code, l256, vs, RSP, 0);
                            } else {
                                x64::movdqu_store(&mut code, vs, RSP, 0);
                            }
                            x64::store_fp_disp(&mut code, vsize == 3, vf, RSP, lane_off);
                            if has_avx2 {
                                x64::vmovdqu_load(&mut code, l256, vd, RSP, 0);
                            } else {
                                x64::movdqu_load(&mut code, vd, RSP, 0);
                            }
                            x64::alu_ri(&mut code, true, 0, RSP, vec_bytes);
                        } else {
                            let rv = load_gpr(&mut code, val_v, R10)?;
                            x64::alu_ri(&mut code, true, 5, RSP, vec_bytes);
                            if has_avx2 {
                                x64::vmovdqu_store(&mut code, l256, vs, RSP, 0);
                            } else {
                                x64::movdqu_store(&mut code, vs, RSP, 0);
                            }
                            x64::store_disp(&mut code, lane_u8, rv, RSP, lane_off);
                            if has_avx2 {
                                x64::vmovdqu_load(&mut code, l256, vd, RSP, 0);
                            } else {
                                x64::movdqu_load(&mut code, vd, RSP, 0);
                            }
                            x64::alu_ri(&mut code, true, 0, RSP, vec_bytes);
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Not => {
                        let (vd, sp) = dst_vec(inst)?;
                        let va = load_vec(&mut code, at_u32(view.data, inst), XMM14)?;
                        if has_avx2 {
                            x64::avx_vec_int_bin_w(&mut code, l256, 0x76, XMM15, XMM15, XMM15); // vpcmpeqd all-1s
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, vd, va, XMM15); // vpxor
                        } else {
                            x64::vec_int_bin(&mut code, 0x76, XMM15, XMM15); // pcmpeqd all-1s
                            if vd != va {
                                x64::movdqa_rr(&mut code, vd, va);
                            }
                            x64::vec_int_bin(&mut code, 0xef, vd, XMM15); // pxor
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Neg => {
                        let (vd, sp) = dst_vec(inst)?;
                        let va = load_vec(&mut code, at_u32(view.data, inst), XMM14)?;
                        let sub_opc = match vsize {
                            0 => 0xf8u8,
                            1 => 0xf9,
                            2 => 0xfa,
                            _ => 0xfb,
                        };
                        if has_avx2 {
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xef, XMM15, XMM15, XMM15); // vpxor zero
                            x64::avx_vec_int_bin_w(&mut code, l256, sub_opc, vd, XMM15, va); // vpsub*
                        } else {
                            x64::vec_int_bin(&mut code, 0xef, XMM15, XMM15); // pxor zero
                            x64::vec_int_bin(&mut code, sub_opc, XMM15, va); // psub*
                            if vd != XMM15 {
                                x64::movdqa_rr(&mut code, vd, XMM15);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Shl | Op::Lshr | Op::Ashr => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (lhs_v, rhs_v) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                        let (vd, sp) = dst_vec(inst)?;
                        if has_avx2 && !l512 && (vsize == 2 || (vsize == 3 && op != Op::Ashr)) {
                            // AVX2 1-instruction per-lane variable shift (`vpsllvd`/`vpsrlvd`/`vpsravd`/
                            // `vpsllvq`/`vpsrlvq`), masking counts modulo lane width to match LIR semantics.
                            let vb = load_vec(&mut code, rhs_v, XMM15)?;
                            let mask = (8u64 << vsize) - 1;
                            x64::mov_imm64(&mut code, R10, mask);
                            x64::mov_gpr_to_xmm(&mut code, vsize == 3, XMM14, R10);
                            x64::avx2_vpbroadcast(&mut code, l256, vsize, XMM14, XMM14);
                            x64::avx_vec_int_bin_w(&mut code, l256, 0xdb, XMM15, vb, XMM14); // vpand
                            let va = load_vec(&mut code, lhs_v, XMM14)?;
                            let opc = match op {
                                Op::Shl => 0x47u8,
                                Op::Lshr => 0x45,
                                _ => 0x46,
                            };
                            x64::avx_vec_int_0f38_w(&mut code, l256, vsize == 3, opc, vd, va, XMM15);
                        } else {
                            // Baseline SSE2 (`!has_avx2`), `i8`/`i16`, `i64` `ashr`, or 512-bit:
                            // spill both vectors to a temporary stack scratch (no red zone needed) and
                            // shift lane-by-lane with exact modulo-width LIR semantics.
                            let va = load_vec(&mut code, lhs_v, XMM14)?;
                            let vb = load_vec(&mut code, rhs_v, XMM15)?;
                            let vec_bytes: i32 = match vw {
                                VecW::W128 => 16,
                                VecW::W256 => 32,
                                VecW::W512 => 64,
                            };
                            let lane_bytes: i32 = 1i32 << vsize;
                            let lane_u8 = u8::try_from(lane_bytes).map_err(|_| TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "x86-64 vector shift lane width",
                            })?;
                            let lane_bits: u32 = 8u32 << vsize;
                            let lanes = vec_bytes / lane_bytes;
                            let ext = match op {
                                Op::Shl => 4u8,
                                Op::Lshr => 5,
                                _ => 7,
                            };
                            x64::push_r64(&mut code, RCX);
                            x64::alu_ri(&mut code, true, 5, RSP, 2 * vec_bytes);
                            if l512 {
                                x64::avx512_vmovdqu64_store(&mut code, va, RSP, 0);
                                x64::avx512_vmovdqu64_store(&mut code, vb, RSP, vec_bytes);
                            } else if has_avx2 {
                                x64::vmovdqu_store(&mut code, l256, va, RSP, 0);
                                x64::vmovdqu_store(&mut code, l256, vb, RSP, vec_bytes);
                            } else {
                                x64::movdqu_store(&mut code, va, RSP, 0);
                                x64::movdqu_store(&mut code, vb, RSP, vec_bytes);
                            }
                            for k in 0..lanes {
                                let off = k * lane_bytes;
                                x64::load_disp(&mut code, lane_u8, R10, RSP, off);
                                x64::load_disp(&mut code, lane_u8, RCX, RSP, vec_bytes + off);
                                if lane_bits < 32 {
                                    X64EmitCtx::extend_x64(&mut code, R10, R10, lane_bits, op == Op::Ashr);
                                    x64::alu_ri(&mut code, false, 4, RCX, i32_of(u64::from(lane_bits - 1)));
                                }
                                x64::shift_cl(&mut code, lane_bits == 64, ext, R10);
                                x64::store_disp(&mut code, lane_u8, R10, RSP, off);
                            }
                            if l512 {
                                x64::avx512_vmovdqu64_load(&mut code, vd, RSP, 0);
                            } else if has_avx2 {
                                x64::vmovdqu_load(&mut code, l256, vd, RSP, 0);
                            } else {
                                x64::movdqu_load(&mut code, vd, RSP, 0);
                            }
                            x64::alu_ri(&mut code, true, 0, RSP, 2 * vec_bytes);
                            x64::pop_r64(&mut code, RCX);
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Smin | Op::Smax | Op::Umin | Op::Umax => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (vd, sp) = dst_vec(inst)?;
                        let va = load_vec(&mut code, at_u32(view.extra, at), XMM14)?;
                        let vb = load_vec(&mut code, at_u32(view.extra, at + 1), XMM15)?;
                        match (op, vsize) {
                            (Op::Smin, 2) => x64::vpminsd(&mut code, l256, vd, va, vb),
                            (Op::Smax, 2) => x64::vpmaxsd(&mut code, l256, vd, va, vb),
                            (Op::Umin, 2) => x64::vpminud(&mut code, l256, vd, va, vb),
                            (Op::Umax, 2) => x64::vpmaxud(&mut code, l256, vd, va, vb),
                            (Op::Smin, 0) => x64::avx_vec_int_0f38(&mut code, l256, 0x38, vd, va, vb),
                            (Op::Smax, 0) => x64::avx_vec_int_0f38(&mut code, l256, 0x3c, vd, va, vb),
                            (Op::Umin, 0) => x64::avx_vec_int_bin_w(&mut code, l256, 0xda, vd, va, vb),
                            (Op::Umax, 0) => x64::avx_vec_int_bin_w(&mut code, l256, 0xde, vd, va, vb),
                            (Op::Smin, 1) => x64::avx_vec_int_bin_w(&mut code, l256, 0xea, vd, va, vb),
                            (Op::Smax, 1) => x64::avx_vec_int_bin_w(&mut code, l256, 0xee, vd, va, vb),
                            (Op::Umin, 1) => x64::avx_vec_int_0f38(&mut code, l256, 0x3a, vd, va, vb),
                            (Op::Umax, 1) => x64::avx_vec_int_0f38(&mut code, l256, 0x3e, vd, va, vb),
                            _ => {
                                return Err(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "unsupported x86-64 vector min/max width",
                                });
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Select => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (cv, tv, fv) = (at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                        let (vd, sp) = dst_vec(inst)?;
                        let fvi = to_idx(fv);
                        let is_zero_splat = view.op(fvi) == Op::Splat
                            && at_opt(const_u64, to_idx(at_u32(view.data, fvi))) == Some(0);
                        if is_zero_splat {
                            let vm = load_vec(&mut code, cv, XMM14)?;
                            let vt = load_vec(&mut code, tv, XMM15)?;
                            if has_avx2 {
                                x64::avx_vec_int_bin_w(&mut code, l256, 0xdb, vd, vt, vm); // vpand
                            } else if vd == vm && vd != vt {
                                x64::vec_int_bin(&mut code, 0xdb, vd, vt);
                            } else {
                                if vd != vt {
                                    x64::movdqa_rr(&mut code, vd, vt);
                                }
                                x64::vec_int_bin(&mut code, 0xdb, vd, vm);
                            }
                        } else if has_avx2 {
                            let vm = load_vec(&mut code, cv, XMM14)?;
                            let vt = load_vec(&mut code, tv, XMM15)?;
                            let vf = match at_loc(loc_of, fvi) {
                                X64Loc::Xmm(r) => r,
                                _ => {
                                    let dst_f = if vd != vm && vd != vt { vd } else { XMM14 };
                                    load_vec(&mut code, fv, dst_f)?
                                }
                            };
                            x64::avx2_vpblendvb(&mut code, l256, vd, vf, vt, vm);
                        } else {
                            let vm = load_vec(&mut code, cv, XMM14)?;
                            let vt = load_vec(&mut code, tv, XMM15)?;
                            let vf = match at_loc(loc_of, fvi) {
                                X64Loc::Xmm(r) => r,
                                _ => load_vec(&mut code, fv, vd)?,
                            };
                            x64::movdqa_rr(&mut code, XMM14, vm);
                            x64::vec_int_bin(&mut code, 0xdf, XMM14, vf); // pandn XMM14 = (~mask) & vf
                            x64::movdqa_rr(&mut code, XMM15, vt);
                            x64::vec_int_bin(&mut code, 0xdb, XMM15, vm); // pand XMM15 = vt & mask
                            x64::movdqa_rr(&mut code, vd, XMM15);
                            x64::vec_int_bin(&mut code, 0xeb, vd, XMM14); // por
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Fma | Op::Fmuladd => {
                        let at = to_idx(at_u32(view.data, inst));
                        let (vd, sp) = dst_vec(inst)?;
                        let double = vsize == 3;
                        let fma_ops = match (op, at_fusion(fusion, inst)) {
                            (Op::Fma | Op::Fmuladd, _) if has_fma => {
                                Some((at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2)))
                            }
                            (Op::Fadd, X64Fusion::Fma { a, b, acc }) => Some((a, b, acc)),
                            _ => None,
                        };
                        if let Some((a_v, b_v, c_v)) = fma_ops {
                            let emit_vfmadd231 = |buf: &mut Vec<u8, Alloc<'a>>, dst: XReg, s1: XReg, s2: XReg| {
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
                            let b_spill = match loc_b {
                                X64Loc::VecSpill(sb) | X64Loc::Vec256Spill(sb) => Some(sb),
                                _ => None,
                            };
                            if let (Some(sb), true) = (b_spill, sp.is_some() && !matches!(loc_a, X64Loc::Xmm(_)) && !matches!(loc_c, X64Loc::Xmm(_))) {
                                let vc = load_vec(&mut code, c_v, XMM14)?;
                                if vc != vd {
                                    x64::vmovdqa_rr(&mut code, l256, vd, vc);
                                }
                                let va = load_vec(&mut code, a_v, XMM15)?;
                                x64::fma3_vfmadd231_mem_w(&mut code, l256, double, true, vd, va, frame_reg, spill_off(spill_base, sb));
                            } else {
                                let va = load_vec(&mut code, a_v, XMM14)?;
                                let vb = load_vec(&mut code, b_v, XMM15)?;
                                let vc = match loc_c {
                                    X64Loc::Xmm(r) => r,
                                    _ => {
                                        let dst_c = if vd != va && vd != vb { vd } else if va != XMM14 && vb != XMM14 { XMM14 } else { XMM15 };
                                        load_vec(&mut code, c_v, dst_c)?
                                    }
                                };
                                if vd == vc {
                                    emit_vfmadd231(&mut code, vd, va, vb);
                                } else if vd == va {
                                    x64::fma3_vfmadd213_w(&mut code, l256, double, true, vd, vb, vc);
                                } else if vd == vb {
                                    x64::fma3_vfmadd213_w(&mut code, l256, double, true, vd, va, vc);
                                } else {
                                    if has_avx2 {
                                        x64::vmovdqa_rr(&mut code, l256, vd, vc);
                                    } else {
                                        x64::movdqa_rr(&mut code, vd, vc);
                                    }
                                    emit_vfmadd231(&mut code, vd, va, vb);
                                }
                            }
                        } else if op == Op::Fmuladd {
                            let va = load_vec(&mut code, at_u32(view.extra, at), XMM14)?;
                            let vb = load_vec(&mut code, at_u32(view.extra, at + 1), XMM15)?;
                            let c_v = at_u32(view.extra, at + 2);
                            if has_avx2 {
                                x64::avx_vec_fp_bin_w(&mut code, l256, double, 0x59, XMM14, va, vb);
                                let vc = load_vec(&mut code, c_v, XMM15)?;
                                x64::avx_vec_fp_bin_w(&mut code, l256, double, 0x58, vd, XMM14, vc);
                            } else {
                                if va != XMM14 {
                                    x64::movdqa_rr(&mut code, XMM14, va);
                                }
                                x64::vec_fp_bin(&mut code, double, 0x59, XMM14, vb);
                                let vc = load_vec(&mut code, c_v, XMM15)?;
                                x64::vec_fp_bin(&mut code, double, 0x58, XMM14, vc);
                                if vd != XMM14 {
                                    x64::movdqa_rr(&mut code, vd, XMM14);
                                }
                            }
                        } else {
                            let va = load_vec(&mut code, at_u32(view.extra, at), XMM14)?;
                            let vb = load_vec(&mut code, at_u32(view.extra, at + 1), XMM15)?;
                            let opc = match op {
                                Op::Fadd => 0x58u8,
                                Op::Fmul => 0x59,
                                Op::Fsub => 0x5c,
                                Op::Fdiv => 0x5e,
                                _ => {
                                    return Err(TierError::Refused {
                                        tier: TIER,
                                        inst: Some(u32_of(inst)),
                                        what: "unsupported x86-64 vector fp op",
                                    });
                                }
                            };
                            if has_avx2 {
                                x64::avx_vec_fp_bin_w(&mut code, l256, double, opc, vd, va, vb);
                            } else if vd == vb && vd != va {
                                x64::movdqa_rr(&mut code, XMM15, vb);
                                x64::movdqa_rr(&mut code, vd, va);
                                x64::vec_fp_bin(&mut code, double, opc, vd, XMM15);
                            } else {
                                if vd != va {
                                    x64::movdqa_rr(&mut code, vd, va);
                                }
                                x64::vec_fp_bin(&mut code, double, opc, vd, vb);
                            }
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Sqrt => {
                        let (vd, sp) = dst_vec(inst)?;
                        let double = vsize == 3;
                        let va = load_vec(&mut code, at_u32(view.data, inst), XMM14)?;
                        if has_avx2 {
                            x64::avx_vec_fp_bin_w(&mut code, l256, double, 0x51, vd, 0, va); // vsqrtps/vsqrtpd
                        } else {
                            x64::vec_fp_bin(&mut code, double, 0x51, vd, va); // sqrtps/sqrtpd
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::Fneg | Op::Fabs => {
                        let (vd, sp) = dst_vec(inst)?;
                        let double = vsize == 3;
                        let va = load_vec(&mut code, at_u32(view.data, inst), XMM14)?;
                        let (mask, bit_opc) = match (op, double) {
                            (Op::Fneg, true) => (0x8000_0000_0000_0000u64, 0xefu8), // [v]pxor sign bit
                            (Op::Fneg, false) => (0x8000_0000u64, 0xefu8),
                            (Op::Fabs, true) => (0x7fff_ffff_ffff_ffffu64, 0xdbu8), // [v]pand clear sign bit
                            _ => (0x7fff_ffffu64, 0xdbu8),
                        };
                        x64::mov_imm64(&mut code, R10, mask);
                        x64::mov_gpr_to_xmm(&mut code, double, XMM15, R10);
                        if has_avx2 {
                            x64::avx2_vpbroadcast(&mut code, l256, vsize, XMM15, XMM15);
                            x64::avx_vec_int_bin_w(&mut code, l256, bit_opc, vd, va, XMM15);
                        } else {
                            if double {
                                x64::punpcklqdq(&mut code, XMM15, XMM15);
                            } else {
                                x64::pshufd(&mut code, XMM15, XMM15, 0x00);
                            }
                            if vd != va {
                                x64::movdqa_rr(&mut code, vd, va);
                            }
                            x64::vec_int_bin(&mut code, bit_opc, vd, XMM15);
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    Op::TargetIntrinsic => {
                        let at = to_idx(at_u32(view.data, inst));
                        let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
                        let (vd, sp) = dst_vec(inst)?;
                        if name == b"blaze.neon.tbl16" {
                            let tbl_v = at_u32(view.extra, at + 2);
                            let idx_v = at_u32(view.extra, at + 3);
                            // NEON `tbl16` zeroes any lane with `idx >= 16`; x86 `vpshufb` zeroes when bit 7 is set
                            // (`idx >= 128`) and masks low 4 bits otherwise. Saturating-adding `0x70` (`112`) maps:
                            // - `0..=15`    -> `0x70..=0x7f` (bit 7 = 0, low nibble unchanged -> `tbl[idx]`)
                            // - `16..=127`  -> `0x80..=0xef` (bit 7 = 1 -> `0`)
                            // - `128..=255` -> `0xf0..=0xff` (bit 7 = 1 -> `0`)
                            x64::mov_imm64(&mut code, R10, 0x70);
                            x64::mov_gpr_to_xmm(&mut code, false, XMM15, R10);
                            x64::avx2_vpbroadcast(&mut code, false, 0, XMM15, XMM15);
                            let vi = load_vec(&mut code, idx_v, XMM14)?;
                            x64::avx_vec_int_bin_w(&mut code, false, 0xdc, XMM15, vi, XMM15); // vpaddusb
                            let vt = load_vec(&mut code, tbl_v, XMM14)?;
                            x64::vpshufb_xmm(&mut code, vd, vt, XMM15);
                        } else if name == b"blaze.neon.sdot" || name == b"blaze.neon.udot" {
                            let acc_v = at_u32(view.extra, at + 2);
                            let a_v = at_u32(view.extra, at + 3);
                            let b_v = at_u32(view.extra, at + 4);
                            let signed = name == b"blaze.neon.sdot";
                            let va = load_vec(&mut code, a_v, XMM14)?;
                            if signed {
                                x64::vpmovsxbw_ymm(&mut code, XMM14, va);
                            } else {
                                x64::vpmovzxbw_ymm(&mut code, XMM14, va);
                            }
                            let vb = load_vec(&mut code, b_v, XMM15)?;
                            if signed {
                                x64::vpmovsxbw_ymm(&mut code, XMM15, vb);
                            } else {
                                x64::vpmovzxbw_ymm(&mut code, XMM15, vb);
                            }
                            // Exact 16-bit -> 32-bit pairwise multiply-add (ZERO 16-bit saturation overflow even
                            // for `(-128)*(-128)` in `sdot` or `255*255` in `udot`!), then horizontal pairwise add.
                            x64::vpmaddwd_ymm(&mut code, XMM14, XMM14, XMM15);
                            x64::avx2_vextracti128(&mut code, XMM15, XMM14, 1);
                            x64::vphaddd_xmm(&mut code, XMM14, XMM14, XMM15);
                            let vc = load_vec(&mut code, acc_v, XMM15)?;
                            x64::avx_vec_int_bin_w(&mut code, false, 0xfe, vd, vc, XMM14); // vpaddd
                        } else if name == b"llvm.x86.ssse3.pshuf.b.128" {
                            let tbl_v = at_u32(view.extra, at + 2);
                            let idx_v = at_u32(view.extra, at + 3);
                            let vt = load_vec(&mut code, tbl_v, XMM14)?;
                            let vi = load_vec(&mut code, idx_v, XMM15)?;
                            if has_avx2 {
                                x64::vpshufb_xmm(&mut code, vd, vt, vi);
                            } else if vd == vi && vd != vt {
                                x64::movdqa_rr(&mut code, XMM15, vi);
                                x64::movdqa_rr(&mut code, vd, vt);
                                x64::pshufb_xmm(&mut code, vd, XMM15);
                            } else {
                                if vd != vt {
                                    x64::movdqa_rr(&mut code, vd, vt);
                                }
                                x64::pshufb_xmm(&mut code, vd, vi);
                            }
                        } else if name == b"llvm.x86.avx2.pshuf.b" {
                            let tbl_v = at_u32(view.extra, at + 2);
                            let idx_v = at_u32(view.extra, at + 3);
                            let vt = load_vec(&mut code, tbl_v, XMM14)?;
                            let vi = load_vec(&mut code, idx_v, XMM15)?;
                            x64::vpshufb_ymm(&mut code, vd, vt, vi);
                        } else {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x86-64 vector target_intrinsic",
                            });
                        }
                        store_vec_spill(&mut code, vd, sp);
                    }
                    _ => {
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
                if let Some((_, _, vw)) = is_x64_vec_ty(st_ty, has_avx2, has_avx512) {
                    let vs = load_vec(&mut code, at_u32(view.extra, at), XMM14)?;
                    let v64 = is_vec64_ty(st_ty).is_some();
                    let emit_vst = |buf: &mut Vec<u8, Alloc<'a>>, base: XReg, off: i32| {
                        if v64 {
                            x64::store_fp_disp(buf, true, vs, base, off);
                            return;
                        }
                        match vw {
                            VecW::W512 => x64::avx512_vmovdqu64_store(buf, vs, base, off),
                            VecW::W256 => x64::vmovdqu_store(buf, true, vs, base, off),
                            VecW::W128 => {
                                if has_avx2 {
                                    x64::vmovdqu_store(buf, false, vs, base, off);
                                } else {
                                    x64::movdqu_store(buf, vs, base, off);
                                }
                            }
                        }
                    };
                    match at_fusion(fusion, inst) {
                        X64Fusion::MemRspOff { off } => emit_vst(&mut code, RSP, off),
                        X64Fusion::MemBaseOff { base, off, .. } => {
                            let rb = load_gpr(&mut code, base, R11)?;
                            emit_vst(&mut code, rb, off);
                        }
                        _ => {
                            let rb = load_gpr(&mut code, at_u32(view.extra, at + 1), R11)?;
                            let off = at_u32(view.extra, at + 2).cast_signed();
                            emit_vst(&mut code, rb, off);
                        }
                    }
                    return Ok((code, true));
                }
            }
            if op == Op::Extract {
                let at = to_idx(at_u32(view.data, inst));
                let vec_v = at_u32(view.extra, at);
                let lane = at_u32(view.extra, at + 1);
                let (vsize, vfp, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                    TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 extract" },
                )?;
                let lanes_per_128 = 16u32 >> vsize;
                let chunk128 = lane / lanes_per_128;
                let lane128 = lane % lanes_per_128;
                // Load source vector using `XMM15` so `dst_xmm`'s `XMM14` spill scratch never collides.
                let vs = load_vec(&mut code, vec_v, XMM15)?;
                let src128 = match vw {
                    VecW::W128 => vs,
                    VecW::W256 => {
                        if chunk128 == 0 {
                            vs
                        } else {
                            x64::avx2_vextracti128(&mut code, XMM15, vs, 1);
                            XMM15
                        }
                    }
                    VecW::W512 => {
                        let chunk256 = chunk128 / 2;
                        let sub128 = chunk128 % 2;
                        if chunk256 == 1 {
                            x64::avx512_vextracti64x4(&mut code, XMM15, vs, 1);
                            if sub128 == 1 {
                                x64::avx2_vextracti128(&mut code, XMM15, XMM15, 1);
                            }
                            XMM15
                        } else if sub128 == 1 {
                            x64::avx2_vextracti128(&mut code, XMM15, vs, 1);
                            XMM15
                        } else {
                            vs
                        }
                    }
                };
                if vfp {
                    let double = vsize == 3;
                    let (vd, sp) = dst_xmm(inst)?;
                    if double {
                        if lane128 == 0 {
                            if vd != src128 {
                                x64::movdqa_rr(&mut code, vd, src128);
                            }
                        } else {
                            // `0xEE`: duplicate upper 64 bits (dwords 2,3) into lower 64 bits.
                            x64::pshufd(&mut code, vd, src128, 0xee);
                        }
                    } else if lane128 == 0 {
                        if vd != src128 {
                            x64::movdqa_rr(&mut code, vd, src128);
                        }
                    } else {
                        x64::pshufd(&mut code, vd, src128, u8_of(lane128));
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                } else {
                    let (rd, sp) = dst_gpr(inst)?;
                    match vsize {
                        3 => {
                            let xmm_src = if lane128 == 0 {
                                src128
                            } else {
                                x64::pshufd(&mut code, XMM14, src128, 0xee);
                                XMM14
                            };
                            x64::mov_xmm_to_gpr(&mut code, true, rd, xmm_src);
                        }
                        2 => {
                            let xmm_src = if lane128 == 0 {
                                src128
                            } else {
                                x64::pshufd(&mut code, XMM14, src128, u8_of(lane128));
                                XMM14
                            };
                            x64::mov_xmm_to_gpr(&mut code, false, rd, xmm_src);
                        }
                        1 => {
                            let dword = lane128 / 2;
                            let xmm_src = if dword == 0 {
                                src128
                            } else {
                                x64::pshufd(&mut code, XMM14, src128, u8_of(dword));
                                XMM14
                            };
                            x64::mov_xmm_to_gpr(&mut code, false, rd, xmm_src);
                            if lane128 % 2 == 1 {
                                x64::shift_ri(&mut code, false, 5, rd, 16);
                            } else {
                                x64::movzx_w(&mut code, rd, rd);
                            }
                        }
                        _ => {
                            let dword = lane128 / 4;
                            let byte_in_dword = lane128 % 4;
                            let xmm_src = if dword == 0 {
                                src128
                            } else {
                                x64::pshufd(&mut code, XMM14, src128, u8_of(dword));
                                XMM14
                            };
                            x64::mov_xmm_to_gpr(&mut code, false, rd, xmm_src);
                            if byte_in_dword > 0 {
                                x64::shift_ri(&mut code, false, 5, rd, u8_of(byte_in_dword * 8));
                            }
                            if byte_in_dword < 3 {
                                x64::movzx_b(&mut code, rd, rd);
                            }
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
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
                    let at = to_idx(at_u32(view.data, inst));
                    let start_v = at_u32(view.extra, at);
                    let vec_v = at_u32(view.extra, at + 1);
                    let (vsize, _, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                        TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce_fadd" },
                    )?;
                    let l256 = vw == VecW::W256;
                    let double = vsize == 3;
                    let (vd, sp) = dst_xmm(inst)?;
                    let vs = load_vec(&mut code, vec_v, XMM14)?;
                    let vstart = load_xmm(&mut code, start_v, double, XMM15)?;
                    if l256 {
                        x64::avx2_vextracti128(&mut code, XMM15, vs, 1);
                        x64::avx_vec_fp_bin_w(&mut code, false, double, 0x58, XMM14, vs, XMM15);
                    } else {
                        x64::movdqa_rr(&mut code, XMM14, vs);
                    }
                    if double {
                        x64::pshufd(&mut code, XMM15, XMM14, 0x4e); // swap high/low 64b
                        x64::fp_bin(&mut code, true, 0x58, XMM14, XMM15);
                    } else {
                        x64::pshufd(&mut code, XMM15, XMM14, 0x4e);
                        x64::vec_fp_bin(&mut code, false, 0x58, XMM14, XMM15);
                        x64::pshufd(&mut code, XMM15, XMM14, 0xb1);
                        x64::fp_bin(&mut code, false, 0x58, XMM14, XMM15);
                    }
                    if vd != vstart {
                        x64::movfp_rr(&mut code, double, vd, vstart);
                    }
                    x64::fp_bin(&mut code, double, 0x58, vd, XMM14);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                } else {
                    let vec_v = at_u32(view.data, inst);
                    let (vsize, _, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                        TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce" },
                    )?;
                    let (rd, sp) = dst_gpr(inst)?;
                    let vs = load_vec(&mut code, vec_v, XMM14)?;
                    let (is_0f38, opc) = x64_reduce_int_opc(op, vsize, vw, has_avx2).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 reduce op",
                    })?;
                    let emit_red_bin = |buf: &mut Vec<u8, Alloc<'a>>, l256_w: bool, dst: XReg, a: XReg, b: XReg| {
                        if is_0f38 {
                            x64::avx_vec_int_0f38(buf, l256_w, opc, dst, a, b);
                        } else if has_avx2 || l256_w {
                            x64::avx_vec_int_bin_w(buf, l256_w, opc, dst, a, b);
                        } else {
                            if dst != a {
                                x64::movdqa_rr(buf, dst, a);
                            }
                            x64::vec_int_bin(buf, opc, dst, b);
                        }
                    };
                    match vw {
                        VecW::W512 => {
                            // 512b -> 256b -> 128b horizontal AVX-512 reduction!
                            x64::avx512_vextracti64x4(&mut code, XMM15, vs, 1);
                            emit_red_bin(&mut code, true, XMM14, vs, XMM15);
                            x64::avx2_vextracti128(&mut code, XMM15, XMM14, 1);
                            emit_red_bin(&mut code, false, XMM14, XMM14, XMM15);
                        }
                        VecW::W256 => {
                            x64::avx2_vextracti128(&mut code, XMM15, vs, 1);
                            emit_red_bin(&mut code, false, XMM14, vs, XMM15);
                        }
                        VecW::W128 => {
                            x64::movdqa_rr(&mut code, XMM14, vs);
                        }
                    }
                    let elem_bytes = 1u8 << vsize;
                    // A 64-bit vector folds its own 8 bytes: the halving starts at 4.
                    let mut step = if is_vec64_ty(ty_at(view.tys, to_idx(vec_v))).is_some() { 4u8 } else { 8u8 };
                    while step >= elem_bytes {
                        x64::movdqa_rr(&mut code, XMM15, XMM14);
                        x64::psrldq(&mut code, XMM15, step);
                        emit_red_bin(&mut code, false, XMM14, XMM14, XMM15);
                        step >>= 1;
                    }
                    x64::mov_xmm_to_gpr(&mut code, vsize == 3, rd, XMM14);
                    if vsize < 2 {
                        narrow_x64(&mut code, rd, 8 << vsize);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                return Ok((code, true));
            }
        }
    }
    Ok((code, false))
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
    ctx: &X64EmitCtx<'_, 'a>,
    mut code: Vec<u8, Alloc<'a>>,
    out: &mut Emitted<'a>,
    gpr_moves: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
    inst: usize,
    op: Op,
    ty: Ty,
    bits: u32,
) -> Result<(Vec<u8, Alloc<'a>>, bool), TierError> {
    let view = ctx.view;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let fusion = ctx.fusion;
    let loc_of = ctx.loc_of;
    let dst_loc = at_loc(loc_of, inst);

    // 1. 128-bit `Store` (`ty == Ty::NONE`, value type is `Ty::I128`).
    if op == Op::Store {
        let at = to_idx(at_u32(view.data, inst));
        let val = at_u32(view.extra, at);
        if !is_i128_ty(ty_at(view.tys, to_idx(val))) {
            return Ok((code, false));
        }
        let (base_reg, off) = match at_fusion(fusion, inst) {
            X64Fusion::MemRspOff { off } => (RSP, off),
            X64Fusion::MemBaseOff { base, off, .. } => (ctx.load_gpr(&mut code, base, R11)?, off),
            _ => {
                let rb = ctx.load_gpr(&mut code, at_u32(view.extra, at + 1), R11)?;
                let off = at_u32(view.extra, at + 2).cast_signed();
                (rb, off)
            }
        };
        let (base_reg, off, off_hi) = X64EmitCtx::pair_mem_disp(&mut code, base_reg, off);
        let r_lo = ctx.load_pair_half(&mut code, val, false, R10, 0)?;
        x64::store_disp(&mut code, 8, r_lo, base_reg, off);
        let r_hi = ctx.load_pair_half(&mut code, val, true, R10, 0)?;
        x64::store_disp(&mut code, 8, r_hi, base_reg, off_hi);
        return Ok((code, true));
    }

    // 2. `Trunc` from `Ty::I128` -> scalar int (`<= 64` bits).
    if op == Op::Trunc {
        let src_v = at_u32(view.data, inst);
        if !is_i128_ty(ty_at(view.tys, to_idx(src_v))) {
            return Ok((code, false));
        }
        let (rd, sp) = ctx.dst_gpr(inst)?;
        let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
        if rd != r_lo {
            x64::mov_rr(&mut code, true, rd, r_lo);
        }
        X64EmitCtx::narrow_x64(&mut code, rd, bits);
        if let Some(s) = sp {
            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
        }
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
        match cond {
            IntCond::Eq | IntCond::Ne => {
                let r_alo = ctx.load_pair_half(&mut code, a_v, false, R10, 0)?;
                let r_blo = ctx.load_pair_half(&mut code, b_v, false, R11, 0)?;
                x64::alu_rr(&mut code, true, 0x39, r_alo, r_blo);
                let neq = x64::jcc_rel32(&mut code, Cc::Ne);
                let r_ahi = ctx.load_pair_half(&mut code, a_v, true, R10, 0)?;
                let r_bhi = ctx.load_pair_half(&mut code, b_v, true, R11, 0)?;
                x64::alu_rr(&mut code, true, 0x39, r_ahi, r_bhi);
                let done = code.len();
                patch_rel32(&mut code, neq, done);
                x64::setcc_zext(&mut code, if cond == IntCond::Eq { Cc::E } else { Cc::Ne }, rd);
            }
            _ => {
                let r_ahi = ctx.load_pair_half(&mut code, a_v, true, R10, 0)?;
                let r_bhi = ctx.load_pair_half(&mut code, b_v, true, R11, 0)?;
                x64::alu_rr(&mut code, true, 0x39, r_ahi, r_bhi);
                let hi_cc = match cond {
                    IntCond::Ult | IntCond::Ule => Cc::B,
                    IntCond::Ugt | IntCond::Uge => Cc::A,
                    IntCond::Slt | IntCond::Sle => Cc::L,
                    IntCond::Sgt | IntCond::Sge => Cc::G,
                    _ => Cc::E,
                };
                let lo_cc = match cond {
                    IntCond::Ult | IntCond::Slt => Cc::B,
                    IntCond::Ule | IntCond::Sle => Cc::Be,
                    IntCond::Ugt | IntCond::Sgt => Cc::A,
                    IntCond::Uge | IntCond::Sge => Cc::Ae,
                    _ => Cc::E,
                };
                let to_eq = x64::jcc_rel32(&mut code, Cc::E);
                x64::setcc_zext(&mut code, hi_cc, rd);
                let to_done = x64::jmp_rel32(&mut code);
                let eq_off = code.len();
                patch_rel32(&mut code, to_eq, eq_off);
                let r_alo = ctx.load_pair_half(&mut code, a_v, false, R10, 0)?;
                let r_blo = ctx.load_pair_half(&mut code, b_v, false, R11, 0)?;
                x64::alu_rr(&mut code, true, 0x39, r_alo, r_blo);
                x64::setcc_zext(&mut code, lo_cc, rd);
                let done_off = code.len();
                patch_rel32(&mut code, to_done, done_off);
            }
        }
        if let Some(s) = sp {
            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
        }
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
        let at = to_idx(at_u32(view.data, inst));
        let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
        match op {
            Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow => {
                let is_sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
                let ra_lo = ctx.load_pair_half(&mut code, lhs, false, R10, 0)?;
                if ra_lo != R10 {
                    x64::mov_rr(&mut code, true, R10, ra_lo);
                }
                let rb_lo = ctx.load_pair_half(&mut code, rhs, false, R11, 0)?;
                x64::alu_rr(&mut code, true, if is_sub { 0x29 } else { 0x01 }, R10, rb_lo);
                let ra_hi = ctx.load_pair_half(&mut code, lhs, true, R11, 0)?;
                if ra_hi != R11 {
                    x64::mov_rr(&mut code, true, R11, ra_hi);
                }
                match at_loc(loc_of, to_idx(rhs)) {
                    X64Loc::GprPair(_, rb_hi) => {
                        if is_sub {
                            x64::sbb_rr(&mut code, R11, rb_hi);
                        } else {
                            x64::adc_rr(&mut code, R11, rb_hi);
                        }
                    }
                    X64Loc::PairSpill(_, sb_hi) => {
                        let off = spill_off(spill_base, sb_hi);
                        if is_sub {
                            x64::sbb_rm(&mut code, R11, RSP, off);
                        } else {
                            x64::adc_rm(&mut code, R11, RSP, off);
                        }
                    }
                    _ => {
                        return Err(TierError::Refused { tier: TIER, inst: Some(rhs), what: "expected x64 i128 pair" });
                    }
                }
                // `store_disp` preserves `CF` and `OF` from `adc`/`sbb`.
                x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, base_slot));
                x64::store_disp(&mut code, 8, R11, frame_reg, spill_off(spill_base, base_slot + 1));
                let cc = match op {
                    Op::UaddOverflow | Op::UsubOverflow => Cc::B,
                    _ => Cc::O,
                };
                x64::setcc_zext(&mut code, cc, R10);
                x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, base_slot + 2));
            }
            Op::UmulOverflow | Op::SmulOverflow => {
                // Save 7 scratch GPRs so `a0=RDI, a1=RSI, b0=RCX, b1=R8, sign=R9, RAX:RDX` are free.
                let saved_regs = [RAX, RCX, RDX, RDI, RSI, R8, R9];
                for &r in saved_regs.iter() {
                    x64::push_r64(&mut code, r);
                }
                let sp_adj: i32 = 56;
                let load_saved_into =
                    |buf: &mut Vec<u8, Alloc<'a>>, v: u32, hi: bool, dst: XReg| -> Result<(), TierError> {
                        match at_loc(loc_of, to_idx(v)) {
                            X64Loc::GprPair(r0, r1) => {
                                let r = if hi { r1 } else { r0 };
                                let saved_off = match r {
                                    R9 => Some(0i32),
                                    R8 => Some(8),
                                    RSI => Some(16),
                                    RDI => Some(24),
                                    RDX => Some(32),
                                    RCX => Some(40),
                                    RAX => Some(48),
                                    _ => None,
                                };
                                if let Some(off) = saved_off {
                                    x64::load_disp(buf, 8, dst, RSP, off);
                                } else if dst != r {
                                    x64::mov_rr(buf, true, dst, r);
                                }
                                Ok(())
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                let slot = if hi { s1 } else { s0 };
                                x64::load_disp(buf, 8, dst, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), slot));
                                Ok(())
                            }
                            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 i128 pair" }),
                        }
                    };
                load_saved_into(&mut code, lhs, false, RDI)?;
                load_saved_into(&mut code, lhs, true, RSI)?;
                load_saved_into(&mut code, rhs, false, RCX)?;
                load_saved_into(&mut code, rhs, true, R8)?;

                let signed = op == Op::SmulOverflow;
                if signed {
                    // `m = sign(a)` -> negate `a` iff negative (`(a ^ m) - m`).
                    x64::mov_rr(&mut code, true, R10, RSI);
                    x64::shift_ri(&mut code, true, 7, R10, 63);
                    x64::alu_rr(&mut code, true, 0x31, RDI, R10);
                    x64::alu_rr(&mut code, true, 0x31, RSI, R10);
                    x64::alu_rr(&mut code, true, 0x29, RDI, R10);
                    x64::sbb_rr(&mut code, RSI, R10);
                    // `m = sign(b)` -> negate `b` iff negative.
                    x64::mov_rr(&mut code, true, R11, R8);
                    x64::shift_ri(&mut code, true, 7, R11, 63);
                    x64::alu_rr(&mut code, true, 0x31, RCX, R11);
                    x64::alu_rr(&mut code, true, 0x31, R8, R11);
                    x64::alu_rr(&mut code, true, 0x29, RCX, R11);
                    x64::sbb_rr(&mut code, R8, R11);
                    // `R9 = sign(a) ^ sign(b)` (all-1s if signed product is negative).
                    x64::mov_rr(&mut code, true, R9, R10);
                    x64::alu_rr(&mut code, true, 0x31, R9, R11);
                }

                // Unsigned 128x128 -> `(RAX=lo, RDX=hi, R11=overflow)`.
                // 1. Both high halves non-zero (`a1 != 0 && b1 != 0`) -> overflow.
                x64::test_rr(&mut code, true, RSI, RSI);
                x64::setcc_zext(&mut code, Cc::Ne, R10);
                x64::test_rr(&mut code, true, R8, R8);
                x64::setcc_zext(&mut code, Cc::Ne, R11);
                x64::alu_rr(&mut code, true, 0x21, R11, R10);
                // 2. `a0 * b1` -> high half in `RDX` must be 0; save low half in `R8`.
                x64::mov_rr(&mut code, true, RAX, RDI);
                x64::mul_r64(&mut code, R8);
                x64::test_rr(&mut code, true, RDX, RDX);
                x64::setcc_zext(&mut code, Cc::Ne, R10);
                x64::alu_rr(&mut code, true, 0x09, R11, R10);
                x64::mov_rr(&mut code, true, R8, RAX);
                // 3. `a1 * b0` -> high half in `RDX` must be 0; add low half to `R8` with carry check.
                x64::mov_rr(&mut code, true, RAX, RSI);
                x64::mul_r64(&mut code, RCX);
                x64::test_rr(&mut code, true, RDX, RDX);
                x64::setcc_zext(&mut code, Cc::Ne, R10);
                x64::alu_rr(&mut code, true, 0x09, R11, R10);
                x64::alu_rr(&mut code, true, 0x01, R8, RAX);
                x64::setcc_zext(&mut code, Cc::B, R10);
                x64::alu_rr(&mut code, true, 0x09, R11, R10);
                // 4. `a0 * b0` -> `RAX=lo`, `RDX=(a0*b0)_hi + R8` with carry check.
                x64::mov_rr(&mut code, true, RAX, RDI);
                x64::mul_r64(&mut code, RCX);
                x64::alu_rr(&mut code, true, 0x01, RDX, R8);
                x64::setcc_zext(&mut code, Cc::B, R10);
                x64::alu_rr(&mut code, true, 0x09, R11, R10);

                if signed {
                    // Restore product sign: `RAX:RDX = (RAX:RDX ^ R9) - R9`.
                    x64::alu_rr(&mut code, true, 0x31, RAX, R9);
                    x64::alu_rr(&mut code, true, 0x31, RDX, R9);
                    x64::alu_rr(&mut code, true, 0x29, RAX, R9);
                    x64::sbb_rr(&mut code, RDX, R9);
                    // Signed overflow if result != 0 and sign(result) != expected sign (`R9`).
                    x64::mov_rr(&mut code, true, R10, RDX);
                    x64::alu_rr(&mut code, true, 0x31, R10, R9);
                    x64::shift_ri(&mut code, true, 5, R10, 63);
                    x64::mov_rr(&mut code, true, RDI, RAX);
                    x64::alu_rr(&mut code, true, 0x09, RDI, RDX);
                    x64::test_rr(&mut code, true, RDI, RDI);
                    x64::setcc_zext(&mut code, Cc::Ne, RDI);
                    x64::alu_rr(&mut code, true, 0x21, R10, RDI);
                    x64::alu_rr(&mut code, true, 0x09, R11, R10);
                }

                x64::store_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), base_slot));
                x64::store_disp(&mut code, 8, RDX, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), base_slot + 1));
                x64::store_disp(&mut code, 8, R11, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), base_slot + 2));
                for &r in saved_regs.iter().rev() {
                    x64::pop_r64(&mut code, r);
                }
            }
            _ => {}
        }
        return Ok((code, true));
    }

    if !is_i128_ty(ty) {
        return Ok((code, false));
    }

    // 4. All instructions producing a `Ty::I128` result (calls/invokes are handled by `emit_x64_fp_call_ctrl_inst`).
    match op {
        Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect => {
            return Ok((code, false));
        }
        Op::Param => {}
        Op::Uninit => {
            x64::mov_imm64(&mut code, R10, 0);
            x64::mov_imm64(&mut code, R11, 0);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Iconst | Op::IconstWide => {
            let (lo, hi) = extract_const_i128(&view, inst).unwrap_or((0, 0));
            match dst_loc {
                X64Loc::GprPair(d_lo, d_hi) => {
                    x64::mov_imm64(&mut code, d_lo, lo);
                    x64::mov_imm64(&mut code, d_hi, hi);
                }
                X64Loc::PairSpill(s0, s1) => {
                    x64::mov_imm64(&mut code, R10, lo);
                    x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s0));
                    x64::mov_imm64(&mut code, R10, hi);
                    x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s1));
                }
                _ => {}
            }
        }
        Op::Freeze => {
            let src_v = at_u32(view.data, inst);
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R11, 0)?;
            ctx.store_pair_from_scratch(&mut code, dst_loc, r_lo, r_hi);
        }
        Op::Load => {
            let (base_reg, off) = match at_fusion(fusion, inst) {
                X64Fusion::MemRspOff { off } => (RSP, off),
                X64Fusion::MemBaseOff { base, off, .. } => (ctx.load_gpr(&mut code, base, R11)?, off),
                _ => {
                    let at = to_idx(at_u32(view.data, inst));
                    let rb = ctx.load_gpr(&mut code, at_u32(view.extra, at), R11)?;
                    let off = at_u32(view.extra, at + 1).cast_signed();
                    (rb, off)
                }
            };
            let (base_reg, off, off_hi) = X64EmitCtx::pair_mem_disp(&mut code, base_reg, off);
            x64::load_disp(&mut code, 8, R10, base_reg, off);
            x64::load_disp(&mut code, 8, R11, base_reg, off_hi);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Add | Op::Sub => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            let is_sub = op == Op::Sub;
            let ra_lo = ctx.load_pair_half(&mut code, lhs, false, R10, 0)?;
            if ra_lo != R10 {
                x64::mov_rr(&mut code, true, R10, ra_lo);
            }
            let rb_lo = ctx.load_pair_half(&mut code, rhs, false, R11, 0)?;
            x64::alu_rr(&mut code, true, if is_sub { 0x29 } else { 0x01 }, R10, rb_lo);
            // `mov`/`load_disp` preserve CF from `add`/`sub`!
            let ra_hi = ctx.load_pair_half(&mut code, lhs, true, R11, 0)?;
            if ra_hi != R11 {
                x64::mov_rr(&mut code, true, R11, ra_hi);
            }
            match at_loc(loc_of, to_idx(rhs)) {
                X64Loc::GprPair(_, rb_hi) => {
                    if is_sub {
                        x64::sbb_rr(&mut code, R11, rb_hi);
                    } else {
                        x64::adc_rr(&mut code, R11, rb_hi);
                    }
                }
                X64Loc::PairSpill(_, sb_hi) => {
                    let off = spill_off(spill_base, sb_hi);
                    if is_sub {
                        x64::sbb_rm(&mut code, R11, RSP, off);
                    } else {
                        x64::adc_rm(&mut code, R11, RSP, off);
                    }
                }
                _ => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(rhs), what: "expected x64 i128 pair" });
                }
            }
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Neg => {
            let src_v = at_u32(view.data, inst);
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
            if r_lo != R10 {
                x64::mov_rr(&mut code, true, R10, r_lo);
            }
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R11, 0)?;
            if r_hi != R11 {
                x64::mov_rr(&mut code, true, R11, r_hi);
            }
            x64::neg_r(&mut code, true, R10);
            x64::adc_ri(&mut code, R11, 0);
            x64::neg_r(&mut code, true, R11);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Not => {
            let src_v = at_u32(view.data, inst);
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
            if r_lo != R10 {
                x64::mov_rr(&mut code, true, R10, r_lo);
            }
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R11, 0)?;
            if r_hi != R11 {
                x64::mov_rr(&mut code, true, R11, r_hi);
            }
            x64::not_r(&mut code, true, R10);
            x64::not_r(&mut code, true, R11);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::And | Op::Or | Op::Xor => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            let opc = match op {
                Op::And => 0x21u8,
                Op::Or => 0x09,
                _ => 0x31,
            };
            // `dst_loc` is guaranteed disjoint from live operands at `inst` (`active.end >= inst`),
            // so we write `lo` first and reuse `R10`/`R11` cleanly for `hi`.
            let ra_lo = ctx.load_pair_half(&mut code, lhs, false, R10, 0)?;
            if ra_lo != R10 {
                x64::mov_rr(&mut code, true, R10, ra_lo);
            }
            let rb_lo = ctx.load_pair_half(&mut code, rhs, false, R11, 0)?;
            x64::alu_rr(&mut code, true, opc, R10, rb_lo);
            match dst_loc {
                X64Loc::GprPair(d_lo, _) => x64::mov_rr(&mut code, true, d_lo, R10),
                X64Loc::PairSpill(s0, _) => x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s0)),
                _ => {}
            }
            let ra_hi = ctx.load_pair_half(&mut code, lhs, true, R10, 0)?;
            if ra_hi != R10 {
                x64::mov_rr(&mut code, true, R10, ra_hi);
            }
            let rb_hi = ctx.load_pair_half(&mut code, rhs, true, R11, 0)?;
            x64::alu_rr(&mut code, true, opc, R10, rb_hi);
            match dst_loc {
                X64Loc::GprPair(_, d_hi) => x64::mov_rr(&mut code, true, d_hi, R10),
                X64Loc::PairSpill(_, s1) => x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s1)),
                _ => {}
            }
        }
        Op::Mul => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            let save_rax = !matches!(dst_loc, X64Loc::GprPair(d0, d1) if d0 == RAX || d1 == RAX);
            let save_rdx = !matches!(dst_loc, X64Loc::GprPair(d0, d1) if d0 == RDX || d1 == RDX);
            if save_rax {
                x64::push_r64(&mut code, RAX);
            }
            if save_rdx {
                x64::push_r64(&mut code, RDX);
            }
            let rdx_saved = if save_rdx { Some(0i32) } else { None };
            let rax_saved = if save_rax { Some(if save_rdx { 8i32 } else { 0i32 }) } else { None };
            let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rdx { 8i32 } else { 0i32 });
            let load_saved = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, hi: bool, scratch: XReg| -> Result<XReg, TierError> {
                match at_loc(loc_of, to_idx(v)) {
                    X64Loc::GprPair(r0, r1) => {
                        let r = if hi { r1 } else { r0 };
                        if r == RAX {
                            if let Some(off) = rax_saved {
                                x64::load_disp(buf, 8, scratch, RSP, off);
                                return Ok(scratch);
                            }
                        } else if r == RDX {
                            if let Some(off) = rdx_saved {
                                x64::load_disp(buf, 8, scratch, RSP, off);
                                return Ok(scratch);
                            }
                        }
                        Ok(r)
                    }
                    X64Loc::PairSpill(s0, s1) => {
                        let slot = if hi { s1 } else { s0 };
                        x64::load_disp(buf, 8, scratch, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), slot));
                        Ok(scratch)
                    }
                    _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 i128 pair" }),
                }
            };
            // `(hi_prod:lo_prod) = a_lo * b_lo`, then `hi = hi_prod + a_lo*b_hi + a_hi*b_lo`.
            let r_alo = load_saved(&mut code, lhs, false, R10)?;
            x64::mov_rr(&mut code, true, RAX, r_alo);
            let r_blo = load_saved(&mut code, rhs, false, R11)?;
            x64::mul_r64(&mut code, r_blo);
            let r_alo2 = load_saved(&mut code, lhs, false, R10)?;
            if r_alo2 != R10 {
                x64::mov_rr(&mut code, true, R10, r_alo2);
            }
            let r_bhi = load_saved(&mut code, rhs, true, R11)?;
            x64::imul_rr(&mut code, true, R10, r_bhi);
            x64::alu_rr(&mut code, true, 0x01, RDX, R10);
            let r_ahi = load_saved(&mut code, lhs, true, R10)?;
            if r_ahi != R10 {
                x64::mov_rr(&mut code, true, R10, r_ahi);
            }
            let r_blo2 = load_saved(&mut code, rhs, false, R11)?;
            x64::imul_rr(&mut code, true, R10, r_blo2);
            x64::alu_rr(&mut code, true, 0x01, RDX, R10);
            x64::mov_rr(&mut code, true, R10, RAX);
            x64::mov_rr(&mut code, true, R11, RDX);
            if save_rdx {
                x64::pop_r64(&mut code, RDX);
            }
            if save_rax {
                x64::pop_r64(&mut code, RAX);
            }
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Shl | Op::Lshr | Op::Ashr => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            if let Some((k_lo, _)) = extract_const_i128(&view, to_idx(rhs)) {
                let sh = u8_of(k_lo & 127);
                if sh == 0 {
                    let r_lo = ctx.load_pair_half(&mut code, lhs, false, R10, 0)?;
                    let r_hi = ctx.load_pair_half(&mut code, lhs, true, R11, 0)?;
                    ctx.store_pair_from_scratch(&mut code, dst_loc, r_lo, r_hi);
                } else if sh < 64 {
                    let r_lo = ctx.load_pair_half(&mut code, lhs, false, R10, 0)?;
                    if r_lo != R10 {
                        x64::mov_rr(&mut code, true, R10, r_lo);
                    }
                    let r_hi = ctx.load_pair_half(&mut code, lhs, true, R11, 0)?;
                    if r_hi != R11 {
                        x64::mov_rr(&mut code, true, R11, r_hi);
                    }
                    match op {
                        Op::Shl => {
                            x64::shld_ri(&mut code, R11, R10, sh);
                            x64::shift_ri(&mut code, true, 4, R10, sh);
                        }
                        Op::Lshr => {
                            x64::shrd_ri(&mut code, R10, R11, sh);
                            x64::shift_ri(&mut code, true, 5, R11, sh);
                        }
                        _ => {
                            x64::shrd_ri(&mut code, R10, R11, sh);
                            x64::shift_ri(&mut code, true, 7, R11, sh);
                        }
                    }
                    ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
                } else {
                    let rem = sh - 64;
                    match op {
                        Op::Shl => {
                            let r_lo = ctx.load_pair_half(&mut code, lhs, false, R11, 0)?;
                            if r_lo != R11 {
                                x64::mov_rr(&mut code, true, R11, r_lo);
                            }
                            if rem > 0 {
                                x64::shift_ri(&mut code, true, 4, R11, rem);
                            }
                            x64::mov_imm64(&mut code, R10, 0);
                        }
                        Op::Lshr => {
                            let r_hi = ctx.load_pair_half(&mut code, lhs, true, R10, 0)?;
                            if r_hi != R10 {
                                x64::mov_rr(&mut code, true, R10, r_hi);
                            }
                            if rem > 0 {
                                x64::shift_ri(&mut code, true, 5, R10, rem);
                            }
                            x64::mov_imm64(&mut code, R11, 0);
                        }
                        _ => {
                            let r_hi = ctx.load_pair_half(&mut code, lhs, true, R10, 0)?;
                            if r_hi != R10 {
                                x64::mov_rr(&mut code, true, R10, r_hi);
                            }
                            x64::mov_rr(&mut code, true, R11, R10);
                            if rem > 0 {
                                x64::shift_ri(&mut code, true, 7, R10, rem);
                            }
                            x64::shift_ri(&mut code, true, 7, R11, 63);
                        }
                    }
                    ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
                }
            } else {
                // Dynamic shift by `rhs_lo & 127` in `CL`: `shld`/`shrd` + `test ecx, 64` + `cmovnz`!
                let save_rcx = !matches!(dst_loc, X64Loc::GprPair(d0, d1) if d0 == RCX || d1 == RCX);
                if save_rcx {
                    x64::push_r64(&mut code, RCX);
                }
                let sp_adj = if save_rcx { 8i32 } else { 0i32 };
                // Load `lhs` BEFORE touching `RCX` in case either half of `lhs` lives in `RCX`!
                let r_lo = ctx.load_pair_half(&mut code, lhs, false, R10, sp_adj)?;
                if r_lo != R10 {
                    x64::mov_rr(&mut code, true, R10, r_lo);
                }
                let r_hi = ctx.load_pair_half(&mut code, lhs, true, R11, sp_adj)?;
                if r_hi != R11 {
                    x64::mov_rr(&mut code, true, R11, r_hi);
                }
                let r_sh = ctx.load_pair_half(&mut code, rhs, false, RCX, sp_adj)?;
                if r_sh != RCX {
                    x64::mov_rr(&mut code, false, RCX, r_sh);
                }
                match op {
                    Op::Shl => {
                        x64::shld_cl(&mut code, R11, R10);
                        x64::shift_cl(&mut code, true, 4, R10);
                        x64::test_ri(&mut code, false, RCX, 64);
                        x64::cmovcc(&mut code, true, Cc::Ne, R11, R10);
                        let skip = x64::jcc_rel32(&mut code, Cc::E);
                        x64::mov_imm64(&mut code, R10, 0);
                        let done = code.len();
                        patch_rel32(&mut code, skip, done);
                    }
                    Op::Lshr => {
                        x64::shrd_cl(&mut code, R10, R11);
                        x64::shift_cl(&mut code, true, 5, R11);
                        x64::test_ri(&mut code, false, RCX, 64);
                        x64::cmovcc(&mut code, true, Cc::Ne, R10, R11);
                        let skip = x64::jcc_rel32(&mut code, Cc::E);
                        x64::mov_imm64(&mut code, R11, 0);
                        let done = code.len();
                        patch_rel32(&mut code, skip, done);
                    }
                    _ => {
                        x64::shrd_cl(&mut code, R10, R11);
                        x64::shift_cl(&mut code, true, 7, R11);
                        x64::test_ri(&mut code, false, RCX, 64);
                        x64::cmovcc(&mut code, true, Cc::Ne, R10, R11);
                        let skip = x64::jcc_rel32(&mut code, Cc::E);
                        x64::shift_ri(&mut code, true, 7, R11, 63);
                        let done = code.len();
                        patch_rel32(&mut code, skip, done);
                    }
                }
                if save_rcx {
                    x64::pop_r64(&mut code, RCX);
                }
                ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
            }
        }
        Op::Rotl | Op::Rotr => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            x64::push_r64(&mut code, RCX);
            x64::push_r64(&mut code, RAX);
            let lo = ctx.load_pair_half(&mut code, lhs, false, R10, 16)?;
            let hi = ctx.load_pair_half(&mut code, lhs, true, R11, 16)?;
            if lo != R10 {
                x64::mov_rr(&mut code, true, R10, lo);
            }
            if hi != R11 {
                x64::mov_rr(&mut code, true, R11, hi);
            }
            let count = ctx.load_pair_half(&mut code, rhs, false, RCX, 16)?;
            if count != RCX {
                x64::mov_rr(&mut code, false, RCX, count);
            }
            // SHLD/SHRD mask CL to six bits. Bit six swaps the two halves.
            x64::test_ri(&mut code, false, RCX, 64);
            let skip_swap = x64::jcc_rel32(&mut code, Cc::E);
            x64::xchg_rr(&mut code, true, R10, R11);
            let after_swap = code.len();
            patch_rel32(&mut code, skip_swap, after_swap);
            x64::mov_rr(&mut code, true, RAX, R10);
            if op == Op::Rotl {
                x64::shld_cl(&mut code, R10, R11);
                x64::shld_cl(&mut code, R11, RAX);
            } else {
                x64::shrd_cl(&mut code, R10, R11);
                x64::shrd_cl(&mut code, R11, RAX);
            }
            x64::pop_r64(&mut code, RAX);
            x64::pop_r64(&mut code, RCX);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Zext => {
            let src_v = at_u32(view.data, inst);
            let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
            let rs = ctx.load_gpr(&mut code, src_v, R10)?;
            if rs != R10 {
                x64::mov_rr(&mut code, true, R10, rs);
            }
            if src_bits < 64 {
                X64EmitCtx::narrow_x64(&mut code, R10, src_bits);
            }
            x64::mov_imm64(&mut code, R11, 0);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Sext => {
            let src_v = at_u32(view.data, inst);
            let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
            let rs = ctx.load_gpr(&mut code, src_v, R10)?;
            match src_bits {
                1 => {
                    if rs != R10 {
                        x64::mov_rr(&mut code, false, R10, rs);
                    }
                    x64::alu_ri(&mut code, false, 4, R10, 1);
                    x64::neg_r(&mut code, true, R10);
                }
                8 => x64::movsx_b(&mut code, R10, rs),
                16 => x64::movsx_w(&mut code, R10, rs),
                32 => x64::movsxd(&mut code, R10, rs),
                _ => {
                    if rs != R10 {
                        x64::mov_rr(&mut code, true, R10, rs);
                    }
                }
            }
            x64::mov_rr(&mut code, true, R11, R10);
            x64::shift_ri(&mut code, true, 7, R11, 63);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            gpr_moves.clear();
            for (v, r_lo, r_hi) in [(lhs, RDI, RSI), (rhs, RDX, RCX)] {
                match at_loc(loc_of, to_idx(v)) {
                    X64Loc::GprPair(s_lo, s_hi) => {
                        gpr_moves.push((X64Loc::Gpr(r_lo), X64Loc::Gpr(s_lo)));
                        gpr_moves.push((X64Loc::Gpr(r_hi), X64Loc::Gpr(s_hi)));
                    }
                    X64Loc::PairSpill(s0, s1) => {
                        gpr_moves.push((X64Loc::Gpr(r_lo), X64Loc::GprSpill(s0)));
                        gpr_moves.push((X64Loc::Gpr(r_hi), X64Loc::GprSpill(s1)));
                    }
                    _ => {
                        return Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 i128 pair" });
                    }
                }
            }
            emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
            // 1. Divisor-is-zero trap (`(RDX | RCX) == 0 -> ud2`).
            x64::mov_rr(&mut code, true, R10, RDX);
            x64::alu_rr(&mut code, true, 0x09, R10, RCX);
            x64::jcc_rel8(&mut code, Cc::Ne, 2);
            out.traps.push(TrapRow {
                at: u32_of(code.len()),
                kind: TrapKind::Intrinsic,
                site: None,
                held: Held::Unknown,
                subject: None,
            });
            x64::ud2(&mut code);
            // 2. Signed `i128::MIN / -1` overflow trap (`Sdiv` only; `Srem` of `MIN % -1` is 0).
            if op == Op::Sdiv {
                x64::mov_rr(&mut code, true, R10, RDX);
                x64::alu_rr(&mut code, true, 0x21, R10, RCX);
                x64::alu_ri(&mut code, true, 7, R10, -1);
                let skip_ovf = x64::jcc_rel32(&mut code, Cc::Ne);
                x64::mov_imm64(&mut code, R10, 1u64 << 63);
                x64::alu_rr(&mut code, true, 0x31, R10, RSI);
                x64::alu_rr(&mut code, true, 0x09, R10, RDI);
                x64::jcc_rel8(&mut code, Cc::Ne, 2);
                out.traps.push(TrapRow {
                    at: u32_of(code.len()),
                    kind: TrapKind::Intrinsic,
                    site: None,
                    held: Held::Unknown,
                    subject: None,
                });
                x64::ud2(&mut code);
                let ok_off = code.len();
                patch_rel32(&mut code, skip_ovf, ok_off);
            }
            let rname = match op {
                Op::Udiv => "__udivti3",
                Op::Urem => "__umodti3",
                Op::Sdiv => "__divti3",
                _ => "__modti3",
            };
            let target = resolve_x64_c_routine(rname, out);
            let call_start = u32_of(code.len());
            match ctx.call_mode {
                CallMode::DirectBl => {
                    let disp_at = u32_of(x64::call_rel32(&mut code));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                }
                CallMode::GotSlot => {
                    let disp_at = u32_of(x64::call_rip_got(&mut code));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                }
            }
            let call_len = u32_of(code.len()) - call_start;
            if ctx.has_landing {
                out.unwind.push(blaze_code::unwind::Row {
                    start: call_start,
                    len: call_len,
                    landing: 0,
                    action: blaze_code::unwind::Action::Continue,
                });
            }
            match dst_loc {
                X64Loc::GprPair(d_lo, d_hi) => {
                    gpr_moves.clear();
                    gpr_moves.push((X64Loc::Gpr(d_lo), X64Loc::Gpr(RAX)));
                    gpr_moves.push((X64Loc::Gpr(d_hi), X64Loc::Gpr(RDX)));
                    emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                }
                X64Loc::PairSpill(s0, s1) => {
                    x64::store_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s0));
                    x64::store_disp(&mut code, 8, RDX, frame_reg, spill_off(spill_base, s1));
                }
                _ => {}
            }
        }
        Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat => {
            let at = to_idx(at_u32(view.data, inst));
            let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            let is_sub = matches!(op, Op::UsubSat | Op::SsubSat);
            let ra_lo = ctx.load_pair_half(&mut code, lhs, false, R10, 0)?;
            if ra_lo != R10 {
                x64::mov_rr(&mut code, true, R10, ra_lo);
            }
            let rb_lo = ctx.load_pair_half(&mut code, rhs, false, R11, 0)?;
            x64::alu_rr(&mut code, true, if is_sub { 0x29 } else { 0x01 }, R10, rb_lo);
            let ra_hi = ctx.load_pair_half(&mut code, lhs, true, R11, 0)?;
            if ra_hi != R11 {
                x64::mov_rr(&mut code, true, R11, ra_hi);
            }
            match at_loc(loc_of, to_idx(rhs)) {
                X64Loc::GprPair(_, rb_hi) => {
                    if is_sub {
                        x64::sbb_rr(&mut code, R11, rb_hi);
                    } else {
                        x64::adc_rr(&mut code, R11, rb_hi);
                    }
                }
                X64Loc::PairSpill(_, sb_hi) => {
                    let off = spill_off(spill_base, sb_hi);
                    if is_sub {
                        x64::sbb_rm(&mut code, R11, RSP, off);
                    } else {
                        x64::adc_rm(&mut code, R11, RSP, off);
                    }
                }
                _ => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(rhs), what: "expected x64 i128 pair" });
                }
            }
            match op {
                Op::UaddSat => {
                    let done = x64::jcc_rel32(&mut code, Cc::Ae);
                    x64::mov_imm64(&mut code, R10, u64::MAX);
                    x64::mov_imm64(&mut code, R11, u64::MAX);
                    let done_off = code.len();
                    patch_rel32(&mut code, done, done_off);
                }
                Op::UsubSat => {
                    let done = x64::jcc_rel32(&mut code, Cc::Ae);
                    x64::mov_imm64(&mut code, R10, 0);
                    x64::mov_imm64(&mut code, R11, 0);
                    let done_off = code.len();
                    patch_rel32(&mut code, done, done_off);
                }
                _ => {
                    let no_ovf = x64::jcc_rel32(&mut code, Cc::No);
                    // Signed overflow: SF==1 means wrapped negative => positive overflow => i128::MAX.
                    let to_pos = x64::jcc_rel32(&mut code, Cc::S);
                    x64::mov_imm64(&mut code, R10, 0);
                    x64::mov_imm64(&mut code, R11, 1u64 << 63);
                    let to_done = x64::jmp_rel32(&mut code);
                    let pos_off = code.len();
                    patch_rel32(&mut code, to_pos, pos_off);
                    x64::mov_imm64(&mut code, R10, u64::MAX);
                    x64::mov_imm64(&mut code, R11, i64::MAX.cast_unsigned());
                    let done_off = code.len();
                    patch_rel32(&mut code, no_ovf, done_off);
                    patch_rel32(&mut code, to_done, done_off);
                }
            }
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Bswap => {
            let src_v = at_u32(view.data, inst);
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R10, 0)?;
            if r_hi != R10 {
                x64::mov_rr(&mut code, true, R10, r_hi);
            }
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R11, 0)?;
            if r_lo != R11 {
                x64::mov_rr(&mut code, true, R11, r_lo);
            }
            x64::bswap(&mut code, true, R10);
            x64::bswap(&mut code, true, R11);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Bitrev => {
            let src_v = at_u32(view.data, inst);
            x64::push_r64(&mut code, RAX);
            x64::push_r64(&mut code, RCX);
            let sp_adj: i32 = 16;
            let load_half_into =
                |buf: &mut Vec<u8, Alloc<'a>>, hi: bool, dst: XReg| -> Result<(), TierError> {
                    match at_loc(loc_of, to_idx(src_v)) {
                        X64Loc::GprPair(r0, r1) => {
                            let r = if hi { r1 } else { r0 };
                            if r == RCX {
                                x64::load_disp(buf, 8, dst, RSP, 0);
                            } else if r == RAX {
                                x64::load_disp(buf, 8, dst, RSP, 8);
                            } else if dst != r {
                                x64::mov_rr(buf, true, dst, r);
                            }
                            Ok(())
                        }
                        X64Loc::PairSpill(s0, s1) => {
                            let slot = if hi { s1 } else { s0 };
                            x64::load_disp(buf, 8, dst, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), slot));
                            Ok(())
                        }
                        _ => Err(TierError::Refused { tier: TIER, inst: Some(src_v), what: "expected x64 i128 pair" }),
                    }
                };
            load_half_into(&mut code, true, RCX)?;
            load_half_into(&mut code, false, RAX)?;
            for reg in [RCX, RAX] {
                for (mask, sh) in [
                    (0x5555_5555_5555_5555u64, 1u8),
                    (0x3333_3333_3333_3333u64, 2u8),
                    (0x0f0f_0f0f_0f0f_0f0fu64, 4u8),
                ] {
                    x64::mov_imm64(&mut code, R10, mask);
                    x64::mov_rr(&mut code, true, R11, reg);
                    x64::alu_rr(&mut code, true, 0x21, reg, R10);
                    x64::shift_ri(&mut code, true, 4, reg, sh);
                    x64::shift_ri(&mut code, true, 5, R11, sh);
                    x64::alu_rr(&mut code, true, 0x21, R11, R10);
                    x64::alu_rr(&mut code, true, 0x09, reg, R11);
                }
                x64::bswap(&mut code, true, reg);
            }
            x64::mov_rr(&mut code, true, R10, RCX);
            x64::mov_rr(&mut code, true, R11, RAX);
            x64::pop_r64(&mut code, RCX);
            x64::pop_r64(&mut code, RAX);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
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
            x64::load_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, base_slot));
            x64::load_disp(&mut code, 8, R11, frame_reg, spill_off(spill_base, base_slot + 1));
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::FptoSi | Op::FptoUi => {
            const F64_2_128: u64 = (1023 + 128) << 52;
            const F64_2_127: u64 = (1023 + 127) << 52;
            const F64_NEG_2_127: u64 = (1 << 63) | F64_2_127;
            const F64_NEG_1: u64 = (1 << 63) | (1023 << 52);
            const F32_INF: u64 = 0xff << 23;
            const F32_2_127: u64 = (127 + 127) << 23;
            const F32_NEG_2_127: u64 = (1 << 31) | F32_2_127;
            const F32_NEG_1: u64 = (1 << 31) | (127 << 23);

            let src_v = at_u32(view.data, inst);
            let double = is_fp_ty(ty_at(view.tys, to_idx(src_v))).ok_or(TierError::Refused {
                tier: TIER,
                inst: Some(u32_of(inst)),
                what: "non-fp x64 i128 fp-to-int",
            })?;
            let vs = ctx.load_xmm(&mut code, src_v, double, 0)?;
            if vs != 0 {
                x64::movfp_rr(&mut code, double, 0, vs);
            }
            let rname = match (op == Op::FptoSi, double) {
                (true, true) => "__fixdfti",
                (false, true) => "__fixunsdfti",
                (true, false) => "__fixsfti",
                (false, false) => "__fixunssfti",
            };
            let emit_call = |code: &mut Vec<u8, Alloc<'a>>, out: &mut Emitted<'a>| {
                let target = resolve_x64_c_routine(rname, out);
                let call_start = u32_of(code.len());
                match ctx.call_mode {
                    CallMode::DirectBl => {
                        let disp_at = u32_of(x64::call_rel32(code));
                        out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                    }
                    CallMode::GotSlot => {
                        let disp_at = u32_of(x64::call_rip_got(code));
                        out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                    }
                }
                let call_len = u32_of(code.len()) - call_start;
                if ctx.has_landing {
                    out.unwind.push(blaze_code::unwind::Row {
                        start: call_start,
                        len: call_len,
                        landing: 0,
                        action: blaze_code::unwind::Action::Continue,
                    });
                }
            };
            if op == Op::FptoSi {
                // NaN -> 0.
                x64::ucomis(&mut code, double, 0, 0);
                let to_zero = x64::jcc_rel32(&mut code, Cc::P);
                // x >= 2^127 (incl. +inf) -> i128::MAX.
                x64::mov_imm64(&mut code, R10, if double { F64_2_127 } else { F32_2_127 });
                x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                x64::ucomis(&mut code, double, 0, XMM14);
                let to_max = x64::jcc_rel32(&mut code, Cc::Ae);
                // x < -2^127 (incl. -inf) -> i128::MIN.
                x64::mov_imm64(&mut code, R10, if double { F64_NEG_2_127 } else { F32_NEG_2_127 });
                x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                x64::ucomis(&mut code, double, 0, XMM14);
                let to_min = x64::jcc_rel32(&mut code, Cc::B);
                emit_call(&mut code, out);
                let to_done0 = x64::jmp_rel32(&mut code);
                let zero_off = code.len();
                patch_rel32(&mut code, to_zero, zero_off);
                x64::mov_imm64(&mut code, RAX, 0);
                x64::mov_imm64(&mut code, RDX, 0);
                let to_done1 = x64::jmp_rel32(&mut code);
                let max_off = code.len();
                patch_rel32(&mut code, to_max, max_off);
                x64::mov_imm64(&mut code, RAX, u64::MAX);
                x64::mov_imm64(&mut code, RDX, u64::MAX >> 1);
                let to_done2 = x64::jmp_rel32(&mut code);
                let min_off = code.len();
                patch_rel32(&mut code, to_min, min_off);
                x64::mov_imm64(&mut code, RAX, 0);
                x64::mov_imm64(&mut code, RDX, 1u64 << 63);
                let done_off = code.len();
                patch_rel32(&mut code, to_done0, done_off);
                patch_rel32(&mut code, to_done1, done_off);
                patch_rel32(&mut code, to_done2, done_off);
            } else {
                // NaN or x <= -1.0 -> 0 (`Cc::Be` holds on CF=1 || ZF=1, covering both NaN and <= -1.0).
                x64::mov_imm64(&mut code, R10, if double { F64_NEG_1 } else { F32_NEG_1 });
                x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                x64::ucomis(&mut code, double, 0, XMM14);
                let to_zero = x64::jcc_rel32(&mut code, Cc::Be);
                // x >= 2^128 (or +inf for f32) -> u128::MAX.
                x64::mov_imm64(&mut code, R10, if double { F64_2_128 } else { F32_INF });
                x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                x64::ucomis(&mut code, double, 0, XMM14);
                let to_max = x64::jcc_rel32(&mut code, Cc::Ae);
                emit_call(&mut code, out);
                let to_done0 = x64::jmp_rel32(&mut code);
                let zero_off = code.len();
                patch_rel32(&mut code, to_zero, zero_off);
                x64::mov_imm64(&mut code, RAX, 0);
                x64::mov_imm64(&mut code, RDX, 0);
                let to_done1 = x64::jmp_rel32(&mut code);
                let max_off = code.len();
                patch_rel32(&mut code, to_max, max_off);
                x64::mov_imm64(&mut code, RAX, u64::MAX);
                x64::mov_imm64(&mut code, RDX, u64::MAX);
                let done_off = code.len();
                patch_rel32(&mut code, to_done0, done_off);
                patch_rel32(&mut code, to_done1, done_off);
            }
            match dst_loc {
                X64Loc::GprPair(d_lo, d_hi) => {
                    gpr_moves.clear();
                    gpr_moves.push((X64Loc::Gpr(d_lo), X64Loc::Gpr(RAX)));
                    gpr_moves.push((X64Loc::Gpr(d_hi), X64Loc::Gpr(RDX)));
                    emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                }
                X64Loc::PairSpill(s0, s1) => {
                    x64::store_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s0));
                    x64::store_disp(&mut code, 8, RDX, frame_reg, spill_off(spill_base, s1));
                }
                _ => {}
            }
        }
        Op::Clz => {
            let src_v = at_u32(view.data, inst);
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R10, 0)?;
            x64::test_rr(&mut code, true, r_hi, r_hi);
            let hi_zero = x64::jcc_rel32(&mut code, Cc::E);
            x64::bsr(&mut code, true, R10, r_hi);
            x64::alu_ri(&mut code, true, 6, R10, 63);
            let to_done1 = x64::jmp_rel32(&mut code);
            let hi_zero_off = code.len();
            patch_rel32(&mut code, hi_zero, hi_zero_off);
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
            x64::test_rr(&mut code, true, r_lo, r_lo);
            let lo_zero = x64::jcc_rel32(&mut code, Cc::E);
            x64::bsr(&mut code, true, R10, r_lo);
            x64::alu_ri(&mut code, true, 6, R10, 63);
            x64::alu_ri(&mut code, true, 0, R10, 64);
            let to_done2 = x64::jmp_rel32(&mut code);
            let lo_zero_off = code.len();
            patch_rel32(&mut code, lo_zero, lo_zero_off);
            x64::mov_imm64(&mut code, R10, 128);
            let done_off = code.len();
            patch_rel32(&mut code, to_done1, done_off);
            patch_rel32(&mut code, to_done2, done_off);
            x64::mov_imm64(&mut code, R11, 0);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Ctz => {
            let src_v = at_u32(view.data, inst);
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
            x64::test_rr(&mut code, true, r_lo, r_lo);
            let lo_zero = x64::jcc_rel32(&mut code, Cc::E);
            x64::bsf(&mut code, true, R10, r_lo);
            let to_done1 = x64::jmp_rel32(&mut code);
            let lo_zero_off = code.len();
            patch_rel32(&mut code, lo_zero, lo_zero_off);
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R10, 0)?;
            x64::test_rr(&mut code, true, r_hi, r_hi);
            let hi_zero = x64::jcc_rel32(&mut code, Cc::E);
            x64::bsf(&mut code, true, R10, r_hi);
            x64::alu_ri(&mut code, true, 0, R10, 64);
            let to_done2 = x64::jmp_rel32(&mut code);
            let hi_zero_off = code.len();
            patch_rel32(&mut code, hi_zero, hi_zero_off);
            x64::mov_imm64(&mut code, R10, 128);
            let done_off = code.len();
            patch_rel32(&mut code, to_done1, done_off);
            patch_rel32(&mut code, to_done2, done_off);
            x64::mov_imm64(&mut code, R11, 0);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Popcnt => {
            let src_v = at_u32(view.data, inst);
            let r_lo = ctx.load_pair_half(&mut code, src_v, false, R10, 0)?;
            x64::popcnt(&mut code, true, R10, r_lo);
            let r_hi = ctx.load_pair_half(&mut code, src_v, true, R11, 0)?;
            x64::popcnt(&mut code, true, R11, r_hi);
            x64::alu_rr(&mut code, true, 0x01, R10, R11);
            x64::mov_imm64(&mut code, R11, 0);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
            let at = to_idx(at_u32(view.data, inst));
            let (a_v, b_v) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            let (hi_cc, lo_cc) = match op {
                Op::Umin => (Cc::B, Cc::B),
                Op::Umax => (Cc::A, Cc::A),
                Op::Smin => (Cc::L, Cc::B),
                _ => (Cc::G, Cc::A),
            };
            let r_ahi = ctx.load_pair_half(&mut code, a_v, true, R10, 0)?;
            let r_bhi = ctx.load_pair_half(&mut code, b_v, true, R11, 0)?;
            x64::alu_rr(&mut code, true, 0x39, r_ahi, r_bhi);
            let pick_a_hi = x64::jcc_rel32(&mut code, hi_cc);
            let pick_b_hi = x64::jcc_rel32(&mut code, Cc::Ne);
            let r_alo = ctx.load_pair_half(&mut code, a_v, false, R10, 0)?;
            let r_blo = ctx.load_pair_half(&mut code, b_v, false, R11, 0)?;
            x64::alu_rr(&mut code, true, 0x39, r_alo, r_blo);
            let pick_a_lo = x64::jcc_rel32(&mut code, lo_cc);
            let pick_b_off = code.len();
            patch_rel32(&mut code, pick_b_hi, pick_b_off);
            let b_lo = ctx.load_pair_half(&mut code, b_v, false, R10, 0)?;
            if b_lo != R10 {
                x64::mov_rr(&mut code, true, R10, b_lo);
            }
            let b_hi = ctx.load_pair_half(&mut code, b_v, true, R11, 0)?;
            if b_hi != R11 {
                x64::mov_rr(&mut code, true, R11, b_hi);
            }
            let to_done = x64::jmp_rel32(&mut code);
            let pick_a_off = code.len();
            patch_rel32(&mut code, pick_a_hi, pick_a_off);
            patch_rel32(&mut code, pick_a_lo, pick_a_off);
            let a_lo = ctx.load_pair_half(&mut code, a_v, false, R10, 0)?;
            if a_lo != R10 {
                x64::mov_rr(&mut code, true, R10, a_lo);
            }
            let a_hi = ctx.load_pair_half(&mut code, a_v, true, R11, 0)?;
            if a_hi != R11 {
                x64::mov_rr(&mut code, true, R11, a_hi);
            }
            let done_off = code.len();
            patch_rel32(&mut code, to_done, done_off);
            ctx.store_pair_from_scratch(&mut code, dst_loc, R10, R11);
        }
        Op::Select => {
            let at = to_idx(at_u32(view.data, inst));
            let (cv, tv, fv) = (at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
            let rc = ctx.load_gpr(&mut code, cv, R10)?;
            x64::test_rr(&mut code, false, rc, rc);
            let to_false = x64::jcc_rel32(&mut code, Cc::E);
            let t_lo = ctx.load_pair_half(&mut code, tv, false, R10, 0)?;
            let t_hi = ctx.load_pair_half(&mut code, tv, true, R11, 0)?;
            ctx.store_pair_from_scratch(&mut code, dst_loc, t_lo, t_hi);
            let to_done = x64::jmp_rel32(&mut code);
            let false_off = code.len();
            patch_rel32(&mut code, to_false, false_off);
            let f_lo = ctx.load_pair_half(&mut code, fv, false, R10, 0)?;
            let f_hi = ctx.load_pair_half(&mut code, fv, true, R11, 0)?;
            ctx.store_pair_from_scratch(&mut code, dst_loc, f_lo, f_hi);
            let done_off = code.len();
            patch_rel32(&mut code, to_done, done_off);
        }
        _ => {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 i128 op" });
        }
    }
    Ok((code, true))
}

#[expect(clippy::too_many_arguments, reason = "ALU/memory opcode emission in Phase 4")]
fn emit_x64_alu_mem_inst<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    mut code: Vec<u8, Alloc<'a>>,
    out: &mut Emitted<'a>,
    gpr_moves: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
    const_writes: &mut Vec<(X64Loc, u64), Alloc<'a>>,
    inst: usize,
    op: Op,
    fp_ty: Option<bool>,
    bits: u32,
) -> Result<(Vec<u8, Alloc<'a>>, bool), TierError> {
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
    let alloc = ctx.alloc;
    let load_gpr = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| ctx.load_gpr(buf, v, scratch);
    let load_xmm = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, double: bool, scratch: XReg| ctx.load_xmm(buf, v, double, scratch);
    let dst_gpr = |i: usize| ctx.dst_gpr(i);
    let dst_xmm = |i: usize| ctx.dst_xmm(i);
    let narrow_x64 = |buf: &mut Vec<u8, Alloc<'a>>, r: XReg, b: u32| X64EmitCtx::narrow_x64(buf, r, b);
    {
        {
            match op {
                Op::Param | Op::SlotLive | Op::SlotDead | Op::Assume => {}
                Op::Null | Op::Uninit => {
                    if fp_ty.is_some() {
                        let (vd, sp) = dst_xmm(inst)?;
                        x64::mov_imm64(&mut code, R10, 0);
                        x64::mov_gpr_to_xmm(&mut code, true, vd, R10);
                        if let Some(s) = sp {
                            x64::store_fp_disp(&mut code, true, vd, frame_reg, spill_off(spill_base, s));
                        }
                    } else {
                        let (rd, sp) = dst_gpr(inst)?;
                        x64::mov_imm64(&mut code, rd, 0);
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                    }
                }
                Op::Iconst | Op::IconstWide => {
                    let (rd, sp) = dst_gpr(inst)?;
                    x64::mov_imm64(&mut code, rd, at_opt(const_u64, inst).unwrap_or(0));
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fconst => {
                    let (vd, sp) = dst_xmm(inst)?;
                    x64::mov_imm64(&mut code, R10, u64::from(at_u32(view.data, inst)));
                    x64::mov_gpr_to_xmm(&mut code, false, vd, R10);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, false, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::FconstWide => {
                    let (vd, sp) = dst_xmm(inst)?;
                    let at = to_idx(at_u32(view.data, inst));
                    let fb = u64::from(at_u32(view.extra, at)) | (u64::from(at_u32(view.extra, at + 1)) << 32);
                    x64::mov_imm64(&mut code, R10, fb);
                    x64::mov_gpr_to_xmm(&mut code, true, vd, R10);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, true, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Freeze | Op::PtrAddr | Op::Expose | Op::FromExposed => {
                    if let Some(double) = fp_ty {
                        let (vd, sp) = dst_xmm(inst)?;
                        let vs = load_xmm(&mut code, at_u32(view.data, inst), double, XMM14)?;
                        if vd != vs {
                            x64::movfp_rr(&mut code, double, vd, vs);
                        }
                        if let Some(s) = sp {
                            x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                        }
                    } else {
                        let (rd, sp) = dst_gpr(inst)?;
                        let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                        if rd != rs {
                            x64::mov_rr(&mut code, true, rd, rs);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                    }
                }
                Op::PtrWithAddr => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, at_u32(view.extra, at + 1), R10)?;
                    if rd != rs {
                        x64::mov_rr(&mut code, true, rd, rs);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::SlotAddr => {
                    let (rd, sp) = dst_gpr(inst)?;
                    x64::lea_base_disp(
                        &mut code,
                        true,
                        rd,
                        frame_reg,
                        at_i32(&slot_at, to_idx(at_u32(view.data, inst))).wrapping_add(ctx.frame_delta),
                    );
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::StackSave => {
                    let (rd, sp) = dst_gpr(inst)?;
                    x64::mov_rr(&mut code, true, rd, RSP);
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::StackRestore => {
                    let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                    x64::mov_rr(&mut code, true, RSP, rs);
                }
                Op::DynAlloca => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (size_v, align_v) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, size_v, R10)?;
                    if rs != R10 {
                        x64::mov_rr(&mut code, true, R10, rs);
                    }
                    let ra = load_gpr(&mut code, align_v, R11)?;
                    if ra != R11 {
                        x64::mov_rr(&mut code, true, R11, ra);
                    }
                    // ZST fast path: if size == 0, return max(align, 1) without moving RSP.
                    x64::test_rr(&mut code, true, R10, R10);
                    let jnz_alloc = x64::jcc_rel32(&mut code, Cc::Ne);
                    x64::alu_ri(&mut code, true, 7, R11, 1); // cmp r11, 1
                    x64::mov_imm64(&mut code, R10, 1);
                    x64::cmovcc(&mut code, true, Cc::B, R11, R10);
                    if rd != R11 {
                        x64::mov_rr(&mut code, true, rd, R11);
                    }
                    let jmp_done = x64::jmp_rel32(&mut code);

                    // Non-zero path: eff_align = max(align, 16); target = (rsp - size) & -eff_align.
                    let alloc_pos = code.len();
                    patch_rel32(&mut code, jnz_alloc, alloc_pos);
                    x64::alu_ri(&mut code, true, 7, R11, 16); // cmp r11, 16
                    let jae_al = x64::jcc_rel32(&mut code, Cc::Ae);
                    x64::mov_imm64(&mut code, R11, 16);
                    let al_ok = code.len();
                    patch_rel32(&mut code, jae_al, al_ok);
                    x64::neg_r(&mut code, true, R11); // r11 = -eff_align = !(eff_align - 1)
                    x64::neg_r(&mut code, true, R10); // r10 = -size
                    x64::alu_rr(&mut code, true, 0x01, R10, RSP); // r10 = rsp - size
                    x64::alu_rr(&mut code, true, 0x21, R10, R11); // r10 = aligned_ptr
                    // Reserve outgoing call-arg space below aligned_ptr so future calls never clobber it.
                    let out_bytes = ctx.win64_byval_base;
                    if out_bytes > 0 {
                        x64::alu_ri(&mut code, true, 5, R10, out_bytes); // r10 = final_sp = aligned_ptr - out
                    }
                    // Probe every 4 KiB guard page until (rsp - 4096) <= r10.
                    let probe_loop = code.len();
                    x64::lea_base_disp(&mut code, true, R11, RSP, -4096);
                    x64::alu_rr(&mut code, true, 0x39, R11, R10); // cmp r11, r10
                    let jbe_done = x64::jcc_rel32(&mut code, Cc::Be);
                    x64::mov_rr(&mut code, true, RSP, R11);
                    x64::alu_rr(&mut code, false, 0x31, R11, R11); // xor r11d, r11d
                    x64::store_disp(&mut code, 8, R11, RSP, 0);
                    let jmp_loop = x64::jmp_rel32(&mut code);
                    patch_rel32(&mut code, jmp_loop, probe_loop);

                    let probe_done = code.len();
                    patch_rel32(&mut code, jbe_done, probe_done);
                    x64::mov_rr(&mut code, true, RSP, R10);
                    x64::alu_rr(&mut code, false, 0x31, R11, R11);
                    x64::store_disp(&mut code, 8, R11, RSP, 0);
                    if out_bytes > 0 {
                        x64::lea_base_disp(&mut code, true, rd, R10, out_bytes);
                    } else if rd != R10 {
                        x64::mov_rr(&mut code, true, rd, R10);
                    }

                    let done_pos = code.len();
                    patch_rel32(&mut code, jmp_done, done_pos);
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::PtrAdd => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (ptr, by) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let rp = load_gpr(&mut code, ptr, R10)?;
                    if let Some(imm) = at_opt(const_u64, to_idx(by)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                        x64::lea_base_disp(&mut code, true, rd, rp, imm);
                    } else {
                        let rb = load_gpr(&mut code, by, R11)?;
                        x64::lea_sib(&mut code, true, rd, rp, rb, 0, 0);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Load => {
                    let (bytes, is_fp) = mem_bytes_of(ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 load type",
                    })?;
                    let double = bytes == 8;
                    let (dst, sp) = if is_fp { dst_xmm(inst)? } else { dst_gpr(inst)? };
                    match at_fusion(fusion, inst) {
                        X64Fusion::MemRspOff { off } => {
                            if is_fp {
                                x64::load_fp_disp(&mut code, double, dst, RSP, off);
                            } else {
                                x64::load_disp(&mut code, bytes, dst, RSP, off);
                            }
                        }
                        X64Fusion::MemBaseOff { base, off, .. } => {
                            let rb = load_gpr(&mut code, base, R11)?;
                            if is_fp {
                                x64::load_fp_disp(&mut code, double, dst, rb, off);
                            } else {
                                x64::load_disp(&mut code, bytes, dst, rb, off);
                            }
                        }
                        X64Fusion::MemSib { base, idx, scale_log2, .. } => {
                            let rb = load_gpr(&mut code, base, R10)?;
                            let ri = load_gpr(&mut code, idx, R11)?;
                            if is_fp {
                                x64::lea_sib(&mut code, true, R11, rb, ri, scale_log2, 0);
                                x64::load_fp_disp(&mut code, double, dst, R11, 0);
                            } else {
                                x64::load_sib(&mut code, bytes, dst, rb, ri, scale_log2);
                            }
                        }
                        _ => {
                            let at = to_idx(at_u32(view.data, inst));
                            let rb = load_gpr(&mut code, at_u32(view.extra, at), R11)?;
                            let off = at_u32(view.extra, at + 1).cast_signed();
                            if is_fp {
                                x64::load_fp_disp(&mut code, double, dst, rb, off);
                            } else {
                                x64::load_disp(&mut code, bytes, dst, rb, off);
                            }
                        }
                    }
                    if let Some(s) = sp {
                        if is_fp {
                            x64::store_fp_disp(&mut code, double, dst, frame_reg, spill_off(spill_base, s));
                        } else {
                            x64::store_disp(&mut code, 8, dst, frame_reg, spill_off(spill_base, s));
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
                    match at_fusion(fusion, inst) {
                        X64Fusion::MemRspOff { off } => {
                            if is_fp {
                                let rv = load_xmm(&mut code, val, double, XMM14)?;
                                x64::store_fp_disp(&mut code, double, rv, RSP, off);
                            } else {
                                let rv = load_gpr(&mut code, val, R10)?;
                                x64::store_disp(&mut code, bytes, rv, RSP, off);
                            }
                        }
                        X64Fusion::MemBaseOff { base, off, .. } => {
                            let rb = load_gpr(&mut code, base, R11)?;
                            if is_fp {
                                let rv = load_xmm(&mut code, val, double, XMM14)?;
                                x64::store_fp_disp(&mut code, double, rv, rb, off);
                            } else {
                                let rv = load_gpr(&mut code, val, R10)?;
                                x64::store_disp(&mut code, bytes, rv, rb, off);
                            }
                        }
                        X64Fusion::MemSib { base, idx, scale_log2, .. } => {
                            let rb = load_gpr(&mut code, base, R10)?;
                            let ri = load_gpr(&mut code, idx, R11)?;
                            if is_fp {
                                let rv = load_xmm(&mut code, val, double, XMM14)?;
                                x64::lea_sib(&mut code, true, R11, rb, ri, scale_log2, 0);
                                x64::store_fp_disp(&mut code, double, rv, R11, 0);
                            } else if let X64Loc::Gpr(rv) = at_loc(loc_of, to_idx(val)) {
                                // Single-instruction SIB scaled store: `mov [rb + ri*scale], rv`!
                                x64::store_sib(&mut code, bytes, rv, rb, ri, scale_log2);
                            } else {
                                x64::lea_sib(&mut code, true, R11, rb, ri, scale_log2, 0);
                                let rv = load_gpr(&mut code, val, R10)?;
                                x64::store_disp(&mut code, bytes, rv, R11, 0);
                            }
                        }
                        _ => {
                            let rb = load_gpr(&mut code, at_u32(view.extra, at + 1), R11)?;
                            let off = at_u32(view.extra, at + 2).cast_signed();
                            if is_fp {
                                let rv = load_xmm(&mut code, val, double, XMM14)?;
                                x64::store_fp_disp(&mut code, double, rv, rb, off);
                            } else {
                                let rv = load_gpr(&mut code, val, R10)?;
                                x64::store_disp(&mut code, bytes, rv, rb, off);
                            }
                        }
                    }
                }
                Op::Memcpy => {
                    let at = to_idx(at_u32(view.data, inst));
                    let dst_v = at_u32(view.extra, at);
                    let src_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    if let Some(n) = at_opt(const_u64, to_idx(len_v)).filter(|&n| n <= OPT_X64_BULK_INLINE_MOST) {
                        let orig_len = to_idx(n);
                        match orig_len {
                            0 => {}
                            1 | 2 => {
                                let bytes = u8_of(orig_len);
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                x64::load_disp(&mut code, bytes, R11, rsrc, 0);
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                x64::store_disp(&mut code, bytes, R11, rdst, 0);
                            }
                            3 => {
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                x64::load_disp(&mut code, 2, R10, rsrc, 0);
                                x64::load_disp(&mut code, 1, R11, rsrc, 2);
                                x64::mov_gpr_to_xmm(&mut code, false, XMM14, R10);
                                x64::mov_gpr_to_xmm(&mut code, false, XMM15, R11);
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                x64::mov_xmm_to_gpr(&mut code, false, R11, XMM14);
                                x64::store_disp(&mut code, 2, R11, rdst, 0);
                                x64::mov_xmm_to_gpr(&mut code, false, R11, XMM15);
                                x64::store_disp(&mut code, 1, R11, rdst, 2);
                            }
                            4 => {
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                x64::load_fp_disp(&mut code, false, XMM14, rsrc, 0);
                                x64::store_fp_disp(&mut code, false, XMM14, rdst, 0);
                            }
                            5..=7 => {
                                let tail = i32_of(orig_len - 4);
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                x64::load_fp_disp(&mut code, false, XMM14, rsrc, 0);
                                x64::store_fp_disp(&mut code, false, XMM14, rdst, 0);
                                x64::load_fp_disp(&mut code, false, XMM14, rsrc, tail);
                                x64::store_fp_disp(&mut code, false, XMM14, rdst, tail);
                            }
                            8 => {
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                x64::load_fp_disp(&mut code, true, XMM14, rsrc, 0);
                                x64::store_fp_disp(&mut code, true, XMM14, rdst, 0);
                            }
                            9..=15 => {
                                let tail = i32_of(orig_len - 8);
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                x64::load_fp_disp(&mut code, true, XMM14, rsrc, 0);
                                x64::store_fp_disp(&mut code, true, XMM14, rdst, 0);
                                x64::load_fp_disp(&mut code, true, XMM14, rsrc, tail);
                                x64::store_fp_disp(&mut code, true, XMM14, rdst, tail);
                            }
                            _ => {
                                let rdst = load_gpr(&mut code, dst_v, R10)?;
                                let rsrc = load_gpr(&mut code, src_v, R11)?;
                                let mut off = 0usize;
                                while off + 16 <= orig_len {
                                    x64::movdqu_load(&mut code, XMM14, rsrc, i32_of(off));
                                    x64::movdqu_store(&mut code, XMM14, rdst, i32_of(off));
                                    off += 16;
                                }
                                if off < orig_len {
                                    let tail = i32_of(orig_len - 16);
                                    x64::movdqu_load(&mut code, XMM14, rsrc, tail);
                                    x64::movdqu_store(&mut code, XMM14, rdst, tail);
                                }
                            }
                        }
                    } else {
                        ctx.emit_c_routine_call(&mut code, out, gpr_moves, const_writes, "memcpy", [dst_v, src_v, len_v]);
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
                                x64::vec_int_bin(&mut code, 0xef, XMM14, XMM14); // pxor xmm14, xmm14
                            } else {
                                let rv = load_gpr(&mut code, val_v, R11)?;
                                if orig_len == 1 {
                                    if rv != R11 {
                                        x64::mov_rr(&mut code, false, R11, rv);
                                    }
                                } else {
                                    x64::movzx_b(&mut code, R11, rv);
                                    x64::mov_imm64(&mut code, R10, 0x0101_0101_0101_0101);
                                    x64::imul_rr(&mut code, true, R11, R10);
                                    if orig_len >= 16 {
                                        x64::mov_gpr_to_xmm(&mut code, true, XMM14, R11);
                                        x64::punpcklqdq(&mut code, XMM14, XMM14);
                                    }
                                }
                            }
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            match orig_len {
                                1 => x64::store_disp(&mut code, 1, R11, rdst, 0),
                                2 => x64::store_disp(&mut code, 2, R11, rdst, 0),
                                3 => {
                                    x64::store_disp(&mut code, 2, R11, rdst, 0);
                                    x64::store_disp(&mut code, 1, R11, rdst, 2);
                                }
                                4 => x64::store_disp(&mut code, 4, R11, rdst, 0),
                                5..=7 => {
                                    x64::store_disp(&mut code, 4, R11, rdst, 0);
                                    x64::store_disp(&mut code, 4, R11, rdst, i32_of(orig_len - 4));
                                }
                                8 => x64::store_disp(&mut code, 8, R11, rdst, 0),
                                9..=15 => {
                                    x64::store_disp(&mut code, 8, R11, rdst, 0);
                                    x64::store_disp(&mut code, 8, R11, rdst, i32_of(orig_len - 8));
                                }
                                _ => {
                                    let mut off = 0usize;
                                    while off + 16 <= orig_len {
                                        x64::movdqu_store(&mut code, XMM14, rdst, i32_of(off));
                                        off += 16;
                                    }
                                    if off < orig_len {
                                        x64::movdqu_store(&mut code, XMM14, rdst, i32_of(orig_len - 16));
                                    }
                                }
                            }
                        }
                    } else {
                        ctx.emit_c_routine_call(&mut code, out, gpr_moves, const_writes, "memset", [dst_v, val_v, len_v]);
                    }
                }
                Op::Memcmp => {
                    let at = to_idx(at_u32(view.data, inst));
                    let a_v = at_u32(view.extra, at);
                    let b_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    let (rd, sp) = dst_gpr(inst)?;
                    match at_opt(const_u64, to_idx(len_v)) {
                        Some(0) => {
                            x64::mov_imm64(&mut code, rd, 0);
                        }
                        Some(1) => {
                            let ra = load_gpr(&mut code, a_v, R10)?;
                            x64::load_disp(&mut code, 1, R10, ra, 0);
                            let rb = load_gpr(&mut code, b_v, R11)?;
                            x64::load_disp(&mut code, 1, R11, rb, 0);
                            x64::alu_rr(&mut code, false, 0x29, R10, R11); // sub r10d, r11d
                            if rd != R10 {
                                x64::mov_rr(&mut code, false, rd, R10);
                            }
                        }
                        Some(2) => {
                            let ra = load_gpr(&mut code, a_v, R10)?;
                            x64::load_disp(&mut code, 2, R10, ra, 0);
                            x64::shift_ri(&mut code, false, 4, R10, 16);
                            x64::bswap(&mut code, false, R10);
                            let rb = load_gpr(&mut code, b_v, R11)?;
                            x64::load_disp(&mut code, 2, R11, rb, 0);
                            x64::shift_ri(&mut code, false, 4, R11, 16);
                            x64::bswap(&mut code, false, R11);
                            x64::alu_rr(&mut code, false, 0x29, R10, R11);
                            if rd != R10 {
                                x64::mov_rr(&mut code, false, rd, R10);
                            }
                        }
                        Some(4) | Some(8) => {
                            let w64 = at_opt(const_u64, to_idx(len_v)) == Some(8);
                            let bytes = if w64 { 8u8 } else { 4u8 };
                            let ra = load_gpr(&mut code, a_v, R10)?;
                            x64::load_disp(&mut code, bytes, R10, ra, 0);
                            x64::bswap(&mut code, w64, R10);
                            let rb = load_gpr(&mut code, b_v, R11)?;
                            x64::load_disp(&mut code, bytes, R11, rb, 0);
                            x64::bswap(&mut code, w64, R11);
                            x64::alu_rr(&mut code, w64, 0x39, R10, R11); // cmp big-endian unsigned
                            x64::setcc_zext(&mut code, Cc::A, R10);      // 1 if a > b
                            x64::setcc_zext(&mut code, Cc::B, R11);      // 1 if a < b
                            x64::alu_rr(&mut code, false, 0x29, R10, R11);
                            if rd != R10 {
                                x64::mov_rr(&mut code, false, rd, R10);
                            }
                        }
                        _ => {
                            ctx.emit_c_routine_call(&mut code, out, gpr_moves, const_writes, "memcmp", [a_v, b_v, len_v]);
                            if rd != RAX {
                                x64::mov_rr(&mut code, false, rd, RAX);
                            } else {
                                x64::mov_rr(&mut code, false, rd, rd);
                            }
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Memmove => {
                    // Overlap-safe inline `memmove` for constant `len <= 32 B`; external C `memmove` for larger/dynamic!
                    let at = to_idx(at_u32(view.data, inst));
                    let dst_v = at_u32(view.extra, at);
                    let src_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    let Some(orig_len) = at_opt(const_u64, to_idx(len_v))
                        .filter(|&n| n <= OPT_X64_MEMMOVE_INLINE_MOST)
                        .map(to_idx)
                    else {
                        ctx.emit_c_routine_call(&mut code, out, gpr_moves, const_writes, "memmove", [dst_v, src_v, len_v]);
                        return Ok((code, true));
                    };
                    match orig_len {
                        0 => {}
                        1 | 2 => {
                            let bytes = u8_of(orig_len);
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::load_disp(&mut code, bytes, R11, rsrc, 0);
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            x64::store_disp(&mut code, bytes, R11, rdst, 0);
                        }
                        3 => {
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::load_disp(&mut code, 2, R10, rsrc, 0);
                            x64::load_disp(&mut code, 1, R11, rsrc, 2);
                            x64::mov_gpr_to_xmm(&mut code, false, XMM14, R10);
                            x64::mov_gpr_to_xmm(&mut code, false, XMM15, R11);
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            x64::mov_xmm_to_gpr(&mut code, false, R11, XMM14);
                            x64::store_disp(&mut code, 2, R11, rdst, 0);
                            x64::mov_xmm_to_gpr(&mut code, false, R11, XMM15);
                            x64::store_disp(&mut code, 1, R11, rdst, 2);
                        }
                        4 => {
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::load_fp_disp(&mut code, false, XMM14, rsrc, 0);
                            x64::store_fp_disp(&mut code, false, XMM14, rdst, 0);
                        }
                        5..=7 => {
                            let tail = i32_of(orig_len - 4);
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::load_fp_disp(&mut code, false, XMM14, rsrc, 0);
                            x64::load_fp_disp(&mut code, false, XMM15, rsrc, tail);
                            x64::store_fp_disp(&mut code, false, XMM14, rdst, 0);
                            x64::store_fp_disp(&mut code, false, XMM15, rdst, tail);
                        }
                        8 => {
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::load_fp_disp(&mut code, true, XMM14, rsrc, 0);
                            x64::store_fp_disp(&mut code, true, XMM14, rdst, 0);
                        }
                        9..=15 => {
                            let tail = i32_of(orig_len - 8);
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::load_fp_disp(&mut code, true, XMM14, rsrc, 0);
                            x64::load_fp_disp(&mut code, true, XMM15, rsrc, tail);
                            x64::store_fp_disp(&mut code, true, XMM14, rdst, 0);
                            x64::store_fp_disp(&mut code, true, XMM15, rdst, tail);
                        }
                        16 => {
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::movdqu_load(&mut code, XMM14, rsrc, 0);
                            x64::movdqu_store(&mut code, XMM14, rdst, 0);
                        }
                        17..=23 | 25..=31 => {
                            let tail = i32_of(orig_len - 16);
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::movdqu_load(&mut code, XMM14, rsrc, 0);
                            x64::movdqu_load(&mut code, XMM15, rsrc, tail);
                            x64::movdqu_store(&mut code, XMM14, rdst, 0);
                            x64::movdqu_store(&mut code, XMM15, rdst, tail);
                        }
                        24 => {
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::movdqu_load(&mut code, XMM14, rsrc, 0);
                            x64::load_fp_disp(&mut code, true, XMM15, rsrc, 16);
                            x64::movdqu_store(&mut code, XMM14, rdst, 0);
                            x64::store_fp_disp(&mut code, true, XMM15, rdst, 16);
                        }
                        32 => {
                            let rdst = load_gpr(&mut code, dst_v, R10)?;
                            let rsrc = load_gpr(&mut code, src_v, R11)?;
                            x64::movdqu_load(&mut code, XMM14, rsrc, 0);
                            x64::movdqu_load(&mut code, XMM15, rsrc, 16);
                            x64::movdqu_store(&mut code, XMM14, rdst, 0);
                            x64::movdqu_store(&mut code, XMM15, rdst, 16);
                        }
                        _ => {}
                    }
                }
                Op::AtomicLoad => {
                    let (bytes, _) = mem_bytes_of(ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 atomic load type",
                    })?;
                    let (rd, sp) = dst_gpr(inst)?;
                    let rp = load_gpr(&mut code, at_u32(view.data, inst), R11)?;
                    // x86-64 TSO: aligned loads are acquire/seq_cst automatically!
                    x64::load_disp(&mut code, bytes, rd, rp, 0);
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::AtomicStore => {
                    let at = to_idx(at_u32(view.data, inst));
                    let val = at_u32(view.extra, at);
                    let ptr = at_u32(view.extra, at + 1);
                    let (bytes, _) = mem_bytes_of(ty_at(view.tys, to_idx(val))).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 atomic store type",
                    })?;
                    let rv = load_gpr(&mut code, val, R10)?;
                    let rp = load_gpr(&mut code, ptr, R11)?;
                    x64::store_disp(&mut code, bytes, rv, rp, 0);
                    if Flags(at_u8(view.flags, inst)).ordering() == Some(Ordering::SeqCst) {
                        x64::mfence(&mut code);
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
                    let (bytes, _) = mem_bytes_of(ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 atomic_rmw width",
                    })?;
                    let (rd, sp) = dst_gpr(inst)?;
                    match kind {
                        AtomicRmw::Add | AtomicRmw::Sub | AtomicRmw::Xchg => {
                            let rp = load_gpr(&mut code, ptr_v, R11)?;
                            let rv = load_gpr(&mut code, val_v, R10)?;
                            if rd != rv {
                                x64::mov_rr(&mut code, true, rd, rv);
                            }
                            match kind {
                                AtomicRmw::Add => x64::lock_xadd(&mut code, bytes, rp, rd),
                                AtomicRmw::Sub => {
                                    x64::neg_r(&mut code, bytes == 8, rd);
                                    x64::lock_xadd(&mut code, bytes, rp, rd);
                                }
                                _ => x64::xchg_mem(&mut code, bytes, rp, rd),
                            }
                            if bits < 64 {
                                narrow_x64(&mut code, rd, bits);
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
                                x64::push_r64(&mut code, RAX);
                            }
                            if save_rcx {
                                x64::push_r64(&mut code, RCX);
                            }
                            let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rcx { 8i32 } else { 0i32 });
                            let load_adj = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| -> Result<XReg, TierError> {
                                match at_loc(loc_of, to_idx(v)) {
                                    X64Loc::Gpr(r) => Ok(r),
                                    X64Loc::GprSpill(s) => {
                                        x64::load_disp(buf, 8, scratch, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), s));
                                        Ok(scratch)
                                    }
                                    X64Loc::None => {
                                        x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).unwrap_or(0));
                                        Ok(scratch)
                                    }
                                    _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" }),
                                }
                            };
                            let rp_tmp = load_adj(&mut code, ptr_v, R11)?;
                            if rp_tmp != R11 {
                                x64::mov_rr(&mut code, true, R11, rp_tmp);
                            }
                            let rv_tmp = load_adj(&mut code, val_v, RCX)?;
                            if rv_tmp != RCX {
                                x64::mov_rr(&mut code, true, RCX, rv_tmp);
                            }
                            match kind {
                                AtomicRmw::Max | AtomicRmw::Min => match bytes {
                                    1 => x64::movsx_b(&mut code, RCX, RCX),
                                    2 => x64::movsx_w(&mut code, RCX, RCX),
                                    4 => x64::movsxd(&mut code, RCX, RCX),
                                    _ => {}
                                },
                                AtomicRmw::Umax | AtomicRmw::Umin if bits < 64 => {
                                    narrow_x64(&mut code, RCX, bits);
                                }
                                _ => {}
                            }
                            x64::load_disp(&mut code, bytes, RAX, R11, 0);
                            let loop_head = code.len();
                            match kind {
                                AtomicRmw::And => {
                                    x64::mov_rr(&mut code, true, R10, RAX);
                                    x64::alu_rr(&mut code, true, 0x21, R10, RCX);
                                }
                                AtomicRmw::Nand => {
                                    x64::mov_rr(&mut code, true, R10, RAX);
                                    x64::alu_rr(&mut code, true, 0x21, R10, RCX);
                                    x64::not_r(&mut code, true, R10);
                                }
                                AtomicRmw::Or => {
                                    x64::mov_rr(&mut code, true, R10, RAX);
                                    x64::alu_rr(&mut code, true, 0x09, R10, RCX);
                                }
                                AtomicRmw::Xor => {
                                    x64::mov_rr(&mut code, true, R10, RAX);
                                    x64::alu_rr(&mut code, true, 0x31, R10, RCX);
                                }
                                AtomicRmw::Max | AtomicRmw::Min => {
                                    match bytes {
                                        1 => x64::movsx_b(&mut code, R10, RAX),
                                        2 => x64::movsx_w(&mut code, R10, RAX),
                                        4 => x64::movsxd(&mut code, R10, RAX),
                                        _ => x64::mov_rr(&mut code, true, R10, RAX),
                                    }
                                    x64::alu_rr(&mut code, true, 0x39, R10, RCX);
                                    let cc = if kind == AtomicRmw::Max { Cc::L } else { Cc::G };
                                    x64::cmovcc(&mut code, true, cc, R10, RCX);
                                }
                                AtomicRmw::Umax | AtomicRmw::Umin => {
                                    x64::mov_rr(&mut code, true, R10, RAX);
                                    if bits < 64 {
                                        narrow_x64(&mut code, R10, bits);
                                    }
                                    x64::alu_rr(&mut code, true, 0x39, R10, RCX);
                                    let cc = if kind == AtomicRmw::Umax { Cc::B } else { Cc::A };
                                    x64::cmovcc(&mut code, true, cc, R10, RCX);
                                }
                                _ => {}
                            }
                            x64::lock_cmpxchg(&mut code, bytes, R11, R10);
                            let retry_disp = x64::jcc_rel32(&mut code, Cc::Ne);
                            patch_rel32(&mut code, retry_disp, loop_head);
                            if bits < 64 {
                                narrow_x64(&mut code, RAX, bits);
                            }
                            x64::mov_rr(&mut code, true, R10, RAX);
                            if save_rcx {
                                x64::pop_r64(&mut code, RCX);
                            }
                            if save_rax {
                                x64::pop_r64(&mut code, RAX);
                            }
                            if rd != R10 {
                                x64::mov_rr(&mut code, true, rd, R10);
                            }
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Cmpxchg => {
                    let at = to_idx(at_u32(view.data, inst));
                    let ptr_v = at_u32(view.extra, at);
                    let exp_v = at_u32(view.extra, at + 1);
                    let new_v = at_u32(view.extra, at + 2);
                    let exp_ty = ty_at(view.tys, to_idx(exp_v));
                    let (bytes, _) = mem_bytes_of(exp_ty).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x86-64 cmpxchg width",
                    })?;
                    let vbits = exp_ty.bits(64);
                    let dst_loc = at_loc(loc_of, inst);
                    let save_rax = match dst_loc {
                        X64Loc::GprPair(d0, d1) => d0 != RAX && d1 != RAX,
                        _ => true,
                    };
                    if save_rax {
                        x64::push_r64(&mut code, RAX);
                    }
                    let sp_adj = if save_rax { 8i32 } else { 0i32 };
                    let load_adj = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| -> Result<XReg, TierError> {
                        match at_loc(loc_of, to_idx(v)) {
                            X64Loc::Gpr(r) => Ok(r),
                            X64Loc::GprSpill(s) => {
                                x64::load_disp(buf, 8, scratch, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), s));
                                Ok(scratch)
                            }
                            X64Loc::None => {
                                x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).unwrap_or(0));
                                Ok(scratch)
                            }
                            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" }),
                        }
                    };
                    let mut rp = load_adj(&mut code, ptr_v, R11)?;
                    if rp == RAX {
                        x64::mov_rr(&mut code, true, R11, RAX);
                        rp = R11;
                    }
                    let mut rn = load_adj(&mut code, new_v, R10)?;
                    if rn == RAX {
                        x64::mov_rr(&mut code, true, R10, RAX);
                        rn = R10;
                    }
                    let re = load_adj(&mut code, exp_v, RAX)?;
                    if re != RAX {
                        x64::mov_rr(&mut code, true, RAX, re);
                    }
                    x64::lock_cmpxchg(&mut code, bytes, rp, rn);
                    x64::setcc_zext(&mut code, Cc::E, R11); // R11 = ok (i1)
                    if vbits < 64 {
                        narrow_x64(&mut code, RAX, vbits);
                    }
                    x64::mov_rr(&mut code, true, R10, RAX); // R10 = old
                    if save_rax {
                        x64::pop_r64(&mut code, RAX);
                    }
                    match dst_loc {
                        X64Loc::GprPair(d_old, d_ok) => {
                            x64::mov_rr(&mut code, true, d_old, R10);
                            x64::mov_rr(&mut code, false, d_ok, R11);
                        }
                        X64Loc::PairSpill(s0, s1) => {
                            x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s0));
                            x64::store_disp(&mut code, 8, R11, frame_reg, spill_off(spill_base, s1));
                        }
                        X64Loc::None => {}
                        _ => {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unexpected x64 cmpxchg dst loc",
                            });
                        }
                    }
                }
                Op::Project => {
                    let at = to_idx(at_u32(view.data, inst));
                    let src_v = to_idx(at_u32(view.extra, at));
                    let field_idx = at_u32(view.extra, at + 1);
                    let src_loc = at_loc(loc_of, src_v);
                    if let Some(double) = fp_ty {
                        let (vd, sp) = dst_xmm(inst)?;
                        match src_loc {
                            X64Loc::XmmPair(lo, hi) => {
                                let sr = if field_idx == 0 { lo } else { hi };
                                if vd != sr {
                                    x64::movfp_rr(&mut code, double, vd, sr);
                                }
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                let slot = if field_idx == 0 { s0 } else { s1 };
                                x64::load_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, slot));
                            }
                            _ => {
                                return Err(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "unexpected x64 fp project source",
                                });
                            }
                        }
                        if let Some(s) = sp {
                            x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                        }
                    } else {
                        let (rd, sp) = dst_gpr(inst)?;
                        match src_loc {
                            X64Loc::GprPair(lo, hi) => {
                                let sr = if field_idx == 0 { lo } else { hi };
                                if rd != sr {
                                    x64::mov_rr(&mut code, true, rd, sr);
                                }
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                let slot = if field_idx == 0 { s0 } else { s1 };
                                x64::load_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, slot));
                            }
                            X64Loc::WideOvfSpill(base_slot) => {
                                x64::load_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, base_slot + 2));
                            }
                            _ => {
                                return Err(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "unexpected x64 gpr project source",
                                });
                            }
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                    }
                }
                Op::Fence => {
                    if !Flags(at_u8(view.flags, inst)).contains(Flags::SINGLE_THREAD)
                        && Flags(at_u8(view.flags, inst)).ordering() == Some(Ordering::SeqCst)
                    {
                        x64::mfence(&mut code);
                    }
                }
                Op::DataAddr => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rec = view.reference(RefId(at_u32(view.data, inst)));
                    match RefKind::from_word(rec.kind) {
                        Some(RefKind::Static) => {
                            let target = resolve_x64_outside(names, Outside::Static(rec.place), Space::Static, true, out, inst)?;
                            let disp_at = u32_of(x64::mov_rip_got(&mut code, rd));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                        }
                        Some(RefKind::Vtable) => {
                            let target = resolve_x64_outside(names, Outside::Vtable(rec.place), Space::Vtable, false, out, inst)?;
                            let disp_at = u32_of(x64::mov_rip_got(&mut code, rd));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                        }
                        Some(RefKind::Data) => {
                            // The row and every row it points to, with their words and position
                            // slots (`lir_helpers::place_data_row`, shared data-row placement).
                            let mut rows: Vec<Option<u32>, Alloc<'a>> = Vec::new_in(alloc);
                            rows.resize(view.datas.len(), None);
                            let off = i64::from(super::lir_helpers::place_data_row(rec.place, &view, names, &mut rows, out, inst, alloc)?);
                            let disp_at = u32_of(x64::lea_rip_rel(&mut code, rd));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target: OWN_RELRO, addend: off - 4 });
                        }
                        _ => return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x64 data_addr" }),
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::FuncAddr => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rec = view.reference(RefId(at_u32(view.data, inst)));
                    let target = resolve_x64_outside(names, Outside::Func(rec.place), Space::Func, true, out, inst)?;
                    let disp_at = u32_of(x64::mov_rip_got(&mut code, rd));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::TlsAddr => {
                    // System V AMD64 ELF indexed thread-local fast path + slow-path getter (`blaze-code/src/tls.rs`):
                    //   rdi = &DESC (GotPc32), r10 = DESC.root (signed offset from %fs:0),
                    //   rdx = fs:[0] + r10 (root_at), r11 = *root_at (table), rsi = INDEX (GotPc32),
                    //   fast hit: rax = table.slots[index] (`[r11 + rsi*8 + 32]`),
                    //   slow miss: call TlsGetter(rdi=desc, rsi=index, rdx=root_at) -> rax!
                    let (rd, sp) = dst_gpr(inst)?;
                    let rec = view.reference(RefId(at_u32(view.data, inst)));
                    let desc_t = resolve_x64_outside(names, Outside::TlsDesc, Space::Static, false, out, inst)?;
                    let idx_t = resolve_x64_outside(names, Outside::Tls(rec.place), Space::Tls, false, out, inst)?;
                    let getter_t = resolve_x64_outside(names, Outside::TlsGetter, Space::Func, false, out, inst)?;
                    let d_desc = u32_of(x64::mov_rip_got(&mut code, RDI));
                    out.relocs.push(Reloc { at: d_desc, in_relro: false, kind: RelocKind::GotPc32, target: desc_t, addend: -4 });
                    x64::load_disp(&mut code, 8, R10, RDI, blaze_code::tls::DESC_ROOT);
                    // Sign-extend bit 62 over the `ROOT_OWN` flag bit (bit 63).
                    x64::shift_ri(&mut code, true, 4, R10, 1);
                    x64::shift_ri(&mut code, true, 7, R10, 1);
                    x64::mov_fs_zero(&mut code, RDX);
                    x64::alu_rr(&mut code, true, 0x01, RDX, R10);
                    x64::load_disp(&mut code, 8, R11, RDX, 0);
                    let d_idx = u32_of(x64::mov_rip_got(&mut code, RSI));
                    out.relocs.push(Reloc { at: d_idx, in_relro: false, kind: RelocKind::GotPc32, target: idx_t, addend: -4 });
                    x64::test_rr(&mut code, true, R11, R11);
                    let no_table = x64::jcc_rel32(&mut code, Cc::E);
                    x64::load_disp(&mut code, 8, R10, R11, blaze_code::tls::TABLE_LEN);
                    x64::alu_rr(&mut code, true, 0x39, RSI, R10);
                    let too_short = x64::jcc_rel32(&mut code, Cc::Ae);
                    x64::load_sib_disp(&mut code, 8, RAX, R11, RSI, 3, blaze_code::tls::TABLE_SLOTS);
                    x64::test_rr(&mut code, true, RAX, RAX);
                    let found = x64::jcc_rel32(&mut code, Cc::Ne);
                    let slow_off = code.len();
                    patch_rel32(&mut code, no_table, slow_off);
                    patch_rel32(&mut code, too_short, slow_off);
                    match ctx.call_mode {
                        CallMode::DirectBl => {
                            let d_get = u32_of(x64::call_rel32(&mut code));
                            out.relocs.push(Reloc { at: d_get, in_relro: false, kind: RelocKind::Pc32, target: getter_t, addend: -4 });
                        }
                        CallMode::GotSlot => {
                            let d_get = u32_of(x64::call_rip_got(&mut code));
                            out.relocs.push(Reloc { at: d_get, in_relro: false, kind: RelocKind::GotPc32, target: getter_t, addend: -4 });
                        }
                    }
                    let done_off = code.len();
                    patch_rel32(&mut code, found, done_off);
                    if rd != RAX {
                        x64::mov_rr(&mut code, true, rd, RAX);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Neg | Op::Not => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                    let w64 = bits != 32;
                    if rd != rs {
                        x64::mov_rr(&mut code, w64, rd, rs);
                    }
                    if op == Op::Neg {
                        x64::neg_r(&mut code, w64, rd);
                    } else {
                        x64::not_r(&mut code, w64, rd);
                    }
                    if bits < 32 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Add => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let w64 = bits != 32;
                    if let X64Fusion::LeaAddScale { a, b: sb, scale_log2, .. } = at_fusion(fusion, inst) {
                        let ra = load_gpr(&mut code, a, R10)?;
                        let rb = load_gpr(&mut code, sb, R11)?;
                        x64::lea_sib(&mut code, w64, rd, ra, rb, scale_log2, 0);
                    } else {
                        let at = to_idx(at_u32(view.data, inst));
                        let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                        if let Some(imm) = at_opt(const_u64, to_idx(rhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                            let rl = load_gpr(&mut code, lhs, R10)?;
                            if rd == rl {
                                x64::alu_ri(&mut code, w64, 0, rd, imm);
                            } else {
                                x64::lea_base_disp(&mut code, w64, rd, rl, imm);
                            }
                        } else if let Some(imm) = at_opt(const_u64, to_idx(lhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                            let rr = load_gpr(&mut code, rhs, R10)?;
                            if rd == rr {
                                x64::alu_ri(&mut code, w64, 0, rd, imm);
                            } else {
                                x64::lea_base_disp(&mut code, w64, rd, rr, imm);
                            }
                        } else {
                            let rl = load_gpr(&mut code, lhs, R10)?;
                            let rr = load_gpr(&mut code, rhs, R11)?;
                            if rd != rl && rd != rr {
                                // 3-operand non-destructive `lea rd, [rl + rr]`!
                                x64::lea_sib(&mut code, w64, rd, rl, rr, 0, 0);
                            } else if rd == rl {
                                x64::alu_rr(&mut code, w64, 0x01, rd, rr);
                            } else {
                                x64::alu_rr(&mut code, w64, 0x01, rd, rl);
                            }
                        }
                        if bits < 32 {
                            narrow_x64(&mut code, rd, bits);
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Sub => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let w64 = bits != 32;
                    if let Some(imm) = at_opt(const_u64, to_idx(rhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                        let rl = load_gpr(&mut code, lhs, R10)?;
                        if rd == rl {
                            x64::alu_ri(&mut code, w64, 5, rd, imm);
                        } else if let Some(neg_imm) = imm.checked_neg() {
                            x64::lea_base_disp(&mut code, w64, rd, rl, neg_imm);
                        } else {
                            x64::mov_rr(&mut code, w64, rd, rl);
                            x64::alu_ri(&mut code, w64, 5, rd, imm);
                        }
                    } else {
                        let rl = load_gpr(&mut code, lhs, R10)?;
                        let rr = load_gpr(&mut code, rhs, R11)?;
                        if rd == rr && rd != rl {
                            x64::mov_rr(&mut code, w64, R11, rr);
                            x64::mov_rr(&mut code, w64, rd, rl);
                            x64::alu_rr(&mut code, w64, 0x29, rd, R11);
                        } else {
                            if rd != rl {
                                x64::mov_rr(&mut code, w64, rd, rl);
                            }
                            x64::alu_rr(&mut code, w64, 0x29, rd, rr);
                        }
                    }
                    if bits < 32 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Mul => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let w64 = bits != 32;
                    let imm_pair = if let Some(c) = at_opt(const_u64, to_idx(rhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                        Some((lhs, c))
                    } else if let Some(c) = at_opt(const_u64, to_idx(lhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                        Some((rhs, c))
                    } else {
                        None
                    };
                    if let Some((x, c)) = imm_pair {
                        let rx = load_gpr(&mut code, x, R10)?;
                        // 1-cycle `lea` for `*3`, `*5`, `*9`!
                        match c {
                            3 => x64::lea_sib(&mut code, w64, rd, rx, rx, 1, 0),
                            5 => x64::lea_sib(&mut code, w64, rd, rx, rx, 2, 0),
                            9 => x64::lea_sib(&mut code, w64, rd, rx, rx, 3, 0),
                            _ => x64::imul_rri(&mut code, w64, rd, rx, c),
                        }
                    } else {
                        let rl = load_gpr(&mut code, lhs, R10)?;
                        let rr = load_gpr(&mut code, rhs, R11)?;
                        if rd == rr && rd != rl {
                            x64::imul_rr(&mut code, w64, rd, rl);
                        } else {
                            if rd != rl {
                                x64::mov_rr(&mut code, w64, rd, rl);
                            }
                            x64::imul_rr(&mut code, w64, rd, rr);
                        }
                    }
                    if bits < 32 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::And | Op::Or | Op::Xor => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let w64 = bits != 32;
                    let (rr_op, ri_ext) = match op {
                        Op::And => (0x21u8, 4u8),
                        Op::Or => (0x09, 1),
                        _ => (0x31, 6),
                    };
                    let imm_pair = if let Some(c) = at_opt(const_u64, to_idx(rhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                        Some((lhs, c))
                    } else if let Some(c) = at_opt(const_u64, to_idx(lhs)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                        Some((rhs, c))
                    } else {
                        None
                    };
                    if let Some((x, c)) = imm_pair {
                        let rx = load_gpr(&mut code, x, R10)?;
                        if rd != rx {
                            x64::mov_rr(&mut code, w64, rd, rx);
                        }
                        x64::alu_ri(&mut code, w64, ri_ext, rd, c);
                    } else {
                        let rl = load_gpr(&mut code, lhs, R10)?;
                        let rr = load_gpr(&mut code, rhs, R11)?;
                        if rd == rr && rd != rl {
                            x64::alu_rr(&mut code, w64, rr_op, rd, rl);
                        } else {
                            if rd != rl {
                                x64::mov_rr(&mut code, w64, rd, rl);
                            }
                            x64::alu_rr(&mut code, w64, rr_op, rd, rr);
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let w64 = bits != 32;
                    let ext = match op {
                        Op::Rotl => 0u8,
                        Op::Rotr => 1,
                        Op::Shl => 4,
                        Op::Lshr => 5,
                        _ => 7,
                    };
                    let rl = load_gpr(&mut code, lhs, R10)?;
                    if bits < 32 {
                        // LIR: the amount is taken modulo the width. The value is widened to 64
                        // bits (sign-extended for `ashr`, replicated every `bits` for a rotate)
                        // so a 64-bit shift by `amount < bits` gives the narrow result.
                        X64EmitCtx::extend_x64(&mut code, R10, rl, bits, op == Op::Ashr);
                        if matches!(op, Op::Rotl | Op::Rotr) {
                            x64::mov_imm64(&mut code, R11, u64::MAX / (u64::MAX >> (64 - bits)));
                            x64::imul_rr(&mut code, true, R10, R11);
                        }
                        if let Some(k) = at_opt(const_u64, to_idx(rhs)) {
                            let sh = u8_of(k % u64::from(bits));
                            if sh > 0 {
                                x64::shift_ri(&mut code, true, ext, R10, sh);
                            }
                        } else {
                            let rr = load_gpr(&mut code, rhs, R11)?;
                            x64::push_r64(&mut code, RCX);
                            x64::mov_rr(&mut code, true, RCX, rr);
                            x64::alu_ri(&mut code, false, 4, RCX, bits.cast_signed() - 1);
                            x64::shift_cl(&mut code, true, ext, R10);
                            x64::pop_r64(&mut code, RCX);
                        }
                        x64::mov_rr(&mut code, true, rd, R10);
                    } else if let Some(k) = at_opt(const_u64, to_idx(rhs)) {
                        let sh = u8_of(k & u64::from(bits - 1));
                        if rd != rl {
                            x64::mov_rr(&mut code, w64, rd, rl);
                        }
                        if sh > 0 {
                            x64::shift_ri(&mut code, w64, ext, rd, sh);
                        }
                    } else if has_bmi2 && matches!(op, Op::Shl | Op::Lshr | Op::Ashr) && (bits == 64 || bits == 32) {
                        // BMI2 3-operand variable shift (`shlx`/`shrx`/`sarx`) — ZERO `rcx` clobber!
                        let rr = load_gpr(&mut code, rhs, R11)?;
                        let pp = match op {
                            Op::Shl => 1u8,
                            Op::Ashr => 2,
                            _ => 3, // Op::Lshr
                        };
                        x64::bmi2_shiftx(&mut code, w64, pp, rd, rl, rr);
                    } else {
                        // Variable shift uses `CL`: save `RCX` into `R11` if needed.
                        let rr = load_gpr(&mut code, rhs, R11)?;
                        let save_rcx = rr != RCX && rd != RCX;
                        if save_rcx {
                            x64::push_r64(&mut code, RCX);
                        }
                        if rd == RCX {
                            x64::mov_rr(&mut code, true, R10, rl);
                            x64::mov_rr(&mut code, true, RCX, rr);
                            x64::shift_cl(&mut code, w64, ext, R10);
                            x64::mov_rr(&mut code, true, rd, R10);
                        } else {
                            if rd != rl {
                                x64::mov_rr(&mut code, w64, rd, rl);
                            }
                            if rr != RCX {
                                x64::mov_rr(&mut code, true, RCX, rr);
                            }
                            x64::shift_cl(&mut code, w64, ext, rd);
                        }
                        if save_rcx {
                            x64::pop_r64(&mut code, RCX);
                        }
                    }
                    if bits < 32 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem | Op::Umulhi | Op::Smulhi => {
                    let at = to_idx(at_u32(view.data, inst));
                    let ra_v = at_u32(view.extra, at);
                    let rb_v = at_u32(view.extra, at + 1);
                    let (rd, sp) = dst_gpr(inst)?;
                    // BMI2 `mulx` fast path for `Umulhi` and Granlund–Montgomery magic `udiv`:
                    // saves ZERO `RAX` and touches ZERO `RFLAGS`!
                    if has_bmi2
                        && bits == 64
                        && (op == Op::Umulhi
                            || (op == Op::Udiv && at_opt(const_u64, to_idx(rb_v)).and_then(compute_magic_udiv64).is_some()))
                    {
                        let save_rdx = rd != RDX;
                        if save_rdx {
                            x64::push_r64(&mut code, RDX);
                        }
                        let sp_adj = if save_rdx { 8i32 } else { 0i32 };
                        let load_adj_bmi2 = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| -> Result<XReg, TierError> {
                            match at_loc(loc_of, to_idx(v)) {
                                X64Loc::Gpr(r) => Ok(r),
                                X64Loc::GprSpill(s) => {
                                    x64::load_disp(buf, 8, scratch, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), s));
                                    Ok(scratch)
                                }
                                X64Loc::None => {
                                    x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).unwrap_or(0));
                                    Ok(scratch)
                                }
                                _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" }),
                            }
                        };
                        let mut ra = load_adj_bmi2(&mut code, ra_v, R10)?;
                        if op == Op::Umulhi {
                            let rb = load_adj_bmi2(&mut code, rb_v, R11)?;
                            if ra == RDX {
                                x64::bmi2_mulx(&mut code, R10, R11, rb);
                            } else if rb == RDX {
                                x64::bmi2_mulx(&mut code, R10, R11, ra);
                            } else {
                                x64::mov_rr(&mut code, true, RDX, ra);
                                x64::bmi2_mulx(&mut code, R10, R11, rb);
                            }
                        } else {
                            let plan = at_opt(const_u64, to_idx(rb_v))
                                .and_then(compute_magic_udiv64)
                                .ok_or(TierError::Refused {
                                    tier: TIER,
                                    inst: Some(u32_of(inst)),
                                    what: "missing magic udiv64 plan",
                                })?;
                            if ra == RDX {
                                x64::mov_rr(&mut code, true, R10, RDX);
                                ra = R10;
                            }
                            match plan {
                                MagicUdiv64::CompareGe(d) => {
                                    x64::mov_imm64(&mut code, R11, d);
                                    x64::alu_rr(&mut code, true, 0x39, ra, R11);
                                    x64::setcc_zext(&mut code, Cc::Ae, R10);
                                }
                                MagicUdiv64::MulShift { magic, shift } => {
                                    x64::mov_imm64(&mut code, RDX, magic);
                                    x64::bmi2_mulx(&mut code, R10, R11, ra); // R10 = umulh(magic, ra)
                                    if shift > 0 {
                                        x64::shift_ri(&mut code, true, 5, R10, u8_of(shift));
                                    }
                                }
                                MagicUdiv64::MulAddShift { magic, post_shift } => {
                                    if ra != R10 {
                                        x64::mov_rr(&mut code, true, R10, ra);
                                    }
                                    x64::mov_imm64(&mut code, RDX, magic);
                                    x64::bmi2_mulx(&mut code, RDX, R11, R10); // RDX = q
                                    x64::alu_rr(&mut code, true, 0x29, R10, RDX); // R10 = ra - q
                                    x64::shift_ri(&mut code, true, 5, R10, 1); // >> 1
                                    x64::alu_rr(&mut code, true, 0x01, R10, RDX); // + q
                                    if post_shift > 0 {
                                        x64::shift_ri(&mut code, true, 5, R10, u8_of(post_shift));
                                    }
                                }
                            }
                        }
                        if save_rdx {
                            x64::pop_r64(&mut code, RDX);
                        }
                        if rd != R10 {
                            x64::mov_rr(&mut code, true, rd, R10);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                        return Ok((code, true));
                    }
                    // Preserve `RAX` / `RDX` across fixed-register `mul`/`div`/`idiv` instructions!
                    let save_rax = rd != RAX;
                    let save_rdx = rd != RDX;
                    if save_rax {
                        x64::push_r64(&mut code, RAX);
                    }
                    if save_rdx {
                        x64::push_r64(&mut code, RDX);
                    }
                    // Note: stack pointer shifted by `(save_rax + save_rdx) * 8`!
                    let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rdx { 8i32 } else { 0i32 });
                    let load_adj = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| -> Result<XReg, TierError> {
                        match at_loc(loc_of, to_idx(v)) {
                            X64Loc::Gpr(r) => Ok(r),
                            X64Loc::GprSpill(s) => {
                                x64::load_disp(buf, 8, scratch, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), s));
                                Ok(scratch)
                            }
                            X64Loc::None => {
                                x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).unwrap_or(0));
                                Ok(scratch)
                            }
                            _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" }),
                        }
                    };
                    let ra = load_adj(&mut code, ra_v, R10)?;
                    if op == Op::Udiv && bits == 64 {
                        if let Some(plan) = at_opt(const_u64, to_idx(rb_v)).and_then(compute_magic_udiv64) {
                            match plan {
                                MagicUdiv64::CompareGe(d) => {
                                    x64::mov_imm64(&mut code, R11, d);
                                    x64::alu_rr(&mut code, true, 0x39, ra, R11);
                                    x64::setcc_zext(&mut code, Cc::Ae, R10);
                                }
                                MagicUdiv64::MulShift { magic, shift } => {
                                    x64::mov_rr(&mut code, true, RAX, ra);
                                    x64::mov_imm64(&mut code, R11, magic);
                                    x64::mul_r64(&mut code, R11); // RDX = umulh(ra, magic)
                                    if shift > 0 {
                                        x64::shift_ri(&mut code, true, 5, RDX, u8_of(shift));
                                    }
                                    x64::mov_rr(&mut code, true, R10, RDX);
                                }
                                MagicUdiv64::MulAddShift { magic, post_shift } => {
                                    x64::mov_rr(&mut code, true, R10, ra);
                                    x64::mov_rr(&mut code, true, RAX, ra);
                                    x64::mov_imm64(&mut code, R11, magic);
                                    x64::mul_r64(&mut code, R11); // RDX = q
                                    x64::alu_rr(&mut code, true, 0x29, R10, RDX); // R10 = ra - q
                                    x64::shift_ri(&mut code, true, 5, R10, 1); // >> 1
                                    x64::alu_rr(&mut code, true, 0x01, R10, RDX); // + q
                                    if post_shift > 0 {
                                        x64::shift_ri(&mut code, true, 5, R10, u8_of(post_shift));
                                    }
                                }
                            }
                            if save_rdx {
                                x64::pop_r64(&mut code, RDX);
                            }
                            if save_rax {
                                x64::pop_r64(&mut code, RAX);
                            }
                            if rd != R10 {
                                x64::mov_rr(&mut code, true, rd, R10);
                            }
                            if let Some(s) = sp {
                                x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                            }
                            return Ok((code, true));
                        }
                    }
                    let rb = load_adj(&mut code, rb_v, R11)?;
                    x64::mov_rr(&mut code, true, R11, rb);
                    x64::mov_rr(&mut code, true, RAX, ra);
                    match op {
                        Op::Umulhi => {
                            x64::mul_r64(&mut code, R11);
                            x64::mov_rr(&mut code, true, R10, RDX);
                        }
                        Op::Smulhi => {
                            x64::imul_1op_r64(&mut code, R11);
                            x64::mov_rr(&mut code, true, R10, RDX);
                        }
                        Op::Udiv | Op::Urem => {
                            if bits < 64 {
                                narrow_x64(&mut code, RAX, bits);
                                narrow_x64(&mut code, R11, bits);
                            }
                            // Explicit divisor-is-zero trap (`test r11, r11; jnz +2; ud2`) recorded in `out.traps`.
                            x64::test_rr(&mut code, true, R11, R11);
                            x64::jcc_rel8(&mut code, Cc::Ne, 2);
                            out.traps.push(TrapRow {
                                at: u32_of(code.len()),
                                kind: TrapKind::Intrinsic,
                                site: None,
                                held: Held::Unknown,
                                subject: None,
                            });
                            x64::ud2(&mut code);
                            x64::mov_imm64(&mut code, RDX, 0);
                            x64::div_r64(&mut code, R11);
                            x64::mov_rr(&mut code, true, R10, if op == Op::Udiv { RAX } else { RDX });
                        }
                        Op::Sdiv | Op::Srem => {
                            if bits < 64 {
                                match bits {
                                    8 => {
                                        x64::movsx_b(&mut code, RAX, RAX);
                                        x64::movsx_b(&mut code, R11, R11);
                                    }
                                    16 => {
                                        x64::movsx_w(&mut code, RAX, RAX);
                                        x64::movsx_w(&mut code, R11, R11);
                                    }
                                    32 => {
                                        x64::movsxd(&mut code, RAX, RAX);
                                        x64::movsxd(&mut code, R11, R11);
                                    }
                                    _ => {}
                                }
                            }
                            // 1. Divisor-is-zero trap (`test r11, r11; jnz +2; ud2`).
                            x64::test_rr(&mut code, true, R11, R11);
                            x64::jcc_rel8(&mut code, Cc::Ne, 2);
                            out.traps.push(TrapRow {
                                at: u32_of(code.len()),
                                kind: TrapKind::Intrinsic,
                                site: None,
                                held: Held::Unknown,
                                subject: None,
                            });
                            x64::ud2(&mut code);
                            // 2. Signed `MIN / -1` overflow trap (`cmp d, -1; jne ok; cmp a, MIN; jne +2; ud2`).
                            x64::alu_ri(&mut code, true, 7, R11, -1);
                            let skip_ovf = x64::jcc_rel32(&mut code, Cc::Ne);
                            match bits {
                                8 => x64::alu_ri(&mut code, true, 7, RAX, -128),
                                16 => x64::alu_ri(&mut code, true, 7, RAX, -32768),
                                32 => x64::alu_ri(&mut code, true, 7, RAX, i32::MIN),
                                _ => {
                                    x64::mov_imm64(&mut code, RDX, 1u64 << 63);
                                    x64::alu_rr(&mut code, true, 0x39, RAX, RDX);
                                }
                            }
                            x64::jcc_rel8(&mut code, Cc::Ne, 2);
                            out.traps.push(TrapRow {
                                at: u32_of(code.len()),
                                kind: TrapKind::Intrinsic,
                                site: None,
                                held: Held::Unknown,
                                subject: None,
                            });
                            x64::ud2(&mut code);
                            let ok_off = code.len();
                            patch_rel32(&mut code, skip_ovf, ok_off);

                            x64::cqo(&mut code);
                            x64::idiv_r64(&mut code, R11);
                            x64::mov_rr(&mut code, true, R10, if op == Op::Sdiv { RAX } else { RDX });
                        }
                        _ => {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x64 div/mulhi op",
                            });
                        }
                    }
                    if save_rdx {
                        x64::pop_r64(&mut code, RDX);
                    }
                    if save_rax {
                        x64::pop_r64(&mut code, RAX);
                    }
                    if rd != R10 {
                        x64::mov_rr(&mut code, true, rd, R10);
                    }
                    if bits < 64 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (rd, sp) = dst_gpr(inst)?;
                    let rl = load_gpr(&mut code, at_u32(view.extra, at), R10)?;
                    let rr = load_gpr(&mut code, at_u32(view.extra, at + 1), R11)?;
                    let cc = match op {
                        Op::Umin => Cc::A,
                        Op::Umax => Cc::B,
                        Op::Smin => Cc::G,
                        _ => Cc::L,
                    };
                    let w64 = bits != 32;
                    x64::alu_rr(&mut code, w64, 0x39, rl, rr);
                    if rd != rl {
                        x64::mov_rr(&mut code, w64, rd, rl);
                    }
                    x64::cmovcc(&mut code, w64, cc, rd, rr);
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::UaddOverflow
                | Op::SaddOverflow
                | Op::UsubOverflow
                | Op::SsubOverflow
                | Op::UmulOverflow
                | Op::SmulOverflow => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs_v, rhs_v) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let op_bits = ty_at(view.tys, to_idx(lhs_v)).bits(64);
                    let bytes = match op_bits {
                        8 => 1u8,
                        16 => 2,
                        32 => 4,
                        _ => 8,
                    };
                    let dst_loc = at_loc(loc_of, inst);
                    match op {
                        Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow => {
                            let is_sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
                            let is_signed = matches!(op, Op::SaddOverflow | Op::SsubOverflow);
                            let ra = load_gpr(&mut code, lhs_v, R10)?;
                            let rb = load_gpr(&mut code, rhs_v, R11)?;
                            if ra != R10 {
                                x64::mov_rr(&mut code, true, R10, ra);
                            }
                            x64::alu_rr_sized(&mut code, bytes, if is_sub { 0x29 } else { 0x01 }, R10, rb);
                            x64::setcc_zext(&mut code, if is_signed { Cc::O } else { Cc::B }, R11);
                            if op_bits < 32 {
                                narrow_x64(&mut code, R10, op_bits);
                            }
                        }
                        Op::UmulOverflow => {
                            if op_bits == 64 {
                                let save_rax = match dst_loc {
                                    X64Loc::GprPair(d0, d1) => d0 != RAX && d1 != RAX,
                                    _ => true,
                                };
                                let save_rdx = match dst_loc {
                                    X64Loc::GprPair(d0, d1) => d0 != RDX && d1 != RDX,
                                    _ => true,
                                };
                                if save_rax {
                                    x64::push_r64(&mut code, RAX);
                                }
                                if save_rdx {
                                    x64::push_r64(&mut code, RDX);
                                }
                                let sp_adj = (if save_rax { 8i32 } else { 0i32 }) + (if save_rdx { 8i32 } else { 0i32 });
                                let load_adj = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| -> Result<XReg, TierError> {
                                    match at_loc(loc_of, to_idx(v)) {
                                        X64Loc::Gpr(r) => Ok(r),
                                        X64Loc::GprSpill(s) => {
                                            x64::load_disp(buf, 8, scratch, frame_reg, spill_off(spill_base.wrapping_add(if frame_reg == RBP { 0 } else { sp_adj }), s));
                                            Ok(scratch)
                                        }
                                        X64Loc::None => {
                                            x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).unwrap_or(0));
                                            Ok(scratch)
                                        }
                                        _ => Err(TierError::Refused { tier: TIER, inst: Some(v), what: "expected x64 GPR" }),
                                    }
                                };
                                let ra = load_adj(&mut code, lhs_v, R10)?;
                                let rb = load_adj(&mut code, rhs_v, R11)?;
                                x64::mov_rr(&mut code, true, R11, rb);
                                x64::mov_rr(&mut code, true, RAX, ra);
                                x64::mul_r64(&mut code, R11); // RDX:RAX = RAX * R11; CF=OF=(RDX!=0)
                                x64::setcc_zext(&mut code, Cc::B, R11);
                                x64::mov_rr(&mut code, true, R10, RAX);
                                if save_rdx {
                                    x64::pop_r64(&mut code, RDX);
                                }
                                if save_rax {
                                    x64::pop_r64(&mut code, RAX);
                                }
                            } else {
                                let ra = load_gpr(&mut code, lhs_v, R10)?;
                                let rb = load_gpr(&mut code, rhs_v, R11)?;
                                match op_bits {
                                    8 => {
                                        x64::movzx_b(&mut code, R10, ra);
                                        x64::movzx_b(&mut code, R11, rb);
                                        x64::imul_rr(&mut code, false, R10, R11);
                                        x64::alu_ri(&mut code, false, 7, R10, 0xff);
                                        x64::setcc_zext(&mut code, Cc::A, R11);
                                        x64::movzx_b(&mut code, R10, R10);
                                    }
                                    16 => {
                                        x64::movzx_w(&mut code, R10, ra);
                                        x64::movzx_w(&mut code, R11, rb);
                                        x64::imul_rr(&mut code, false, R10, R11);
                                        x64::alu_ri(&mut code, false, 7, R10, 0xffff);
                                        x64::setcc_zext(&mut code, Cc::A, R11);
                                        x64::movzx_w(&mut code, R10, R10);
                                    }
                                    _ => {
                                        // 32-bit zero-extended 64-bit product: overflow iff upper 32 bits != 0.
                                        x64::mov_rr(&mut code, false, R10, ra);
                                        x64::mov_rr(&mut code, false, R11, rb);
                                        x64::imul_rr(&mut code, true, R10, R11);
                                        x64::mov_rr(&mut code, true, R11, R10);
                                        x64::shift_ri(&mut code, true, 5, R11, 32);
                                        x64::test_rr(&mut code, false, R11, R11);
                                        x64::setcc_zext(&mut code, Cc::Ne, R11);
                                        x64::mov_rr(&mut code, false, R10, R10);
                                    }
                                }
                            }
                        }
                        Op::SmulOverflow => {
                            let ra = load_gpr(&mut code, lhs_v, R10)?;
                            let rb = load_gpr(&mut code, rhs_v, R11)?;
                            match op_bits {
                                8 => {
                                    x64::movsx_b(&mut code, R10, ra);
                                    x64::movsx_b(&mut code, R11, rb);
                                    x64::imul_rr(&mut code, false, R10, R11);
                                    x64::movsx_b(&mut code, R11, R10);
                                    x64::alu_rr(&mut code, false, 0x39, R10, R11);
                                    x64::setcc_zext(&mut code, Cc::Ne, R11);
                                    x64::movzx_b(&mut code, R10, R10);
                                }
                                16 => {
                                    x64::movsx_w(&mut code, R10, ra);
                                    x64::movsx_w(&mut code, R11, rb);
                                    x64::imul_rr(&mut code, false, R10, R11);
                                    x64::movsx_w(&mut code, R11, R10);
                                    x64::alu_rr(&mut code, false, 0x39, R10, R11);
                                    x64::setcc_zext(&mut code, Cc::Ne, R11);
                                    x64::movzx_w(&mut code, R10, R10);
                                }
                                32 | 64 => {
                                    let w64 = op_bits == 64;
                                    if ra != R10 {
                                        x64::mov_rr(&mut code, w64, R10, ra);
                                    }
                                    x64::imul_rr(&mut code, w64, R10, rb); // sets OF=CF=1 on signed overflow!
                                    x64::setcc_zext(&mut code, Cc::O, R11);
                                }
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                    match dst_loc {
                        X64Loc::GprPair(d_val, d_ovf) => {
                            x64::mov_rr(&mut code, true, d_val, R10);
                            x64::mov_rr(&mut code, false, d_ovf, R11);
                        }
                        X64Loc::PairSpill(s0, s1) => {
                            x64::store_disp(&mut code, 8, R10, frame_reg, spill_off(spill_base, s0));
                            x64::store_disp(&mut code, 8, R11, frame_reg, spill_off(spill_base, s1));
                        }
                        X64Loc::None => {}
                        _ => {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unexpected x64 overflow dst loc",
                            });
                        }
                    }
                }
                Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (lhs_v, rhs_v) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (rd, sp) = dst_gpr(inst)?;
                    let bytes = match bits {
                        8 => 1u8,
                        16 => 2,
                        32 => 4,
                        _ => 8,
                    };
                    let ra = load_gpr(&mut code, lhs_v, R10)?;
                    let rb = load_gpr(&mut code, rhs_v, R11)?;
                    if rd != ra {
                        x64::mov_rr(&mut code, true, rd, ra);
                    }
                    match op {
                        Op::UaddSat => {
                            let max_u = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
                            x64::alu_rr_sized(&mut code, bytes, 0x01, rd, rb);
                            x64::mov_imm64(&mut code, R11, max_u); // non-zero imm -> `mov`, preserves CF!
                            x64::cmovcc(&mut code, true, Cc::B, rd, R11);
                        }
                        Op::UsubSat => {
                            x64::alu_rr_sized(&mut code, bytes, 0x29, rd, rb);
                            x64::sbb_rr(&mut code, R11, R11); // CF=1 => -1, CF=0 => 0
                            x64::not_r(&mut code, true, R11); // CF=1 => 0, CF=0 => -1
                            x64::alu_rr(&mut code, true, 0x21, rd, R11);
                        }
                        Op::SaddSat | Op::SsubSat => {
                            let min_s = 1u64 << (bits - 1);
                            let max_s = min_s - 1;
                            x64::alu_rr_sized(&mut code, bytes, if op == Op::SsubSat { 0x29 } else { 0x01 }, rd, rb);
                            let skip_ovf = x64::jcc_rel32(&mut code, Cc::No);
                            // Overflow: wrapped sign (SF) is opposite true sign -> SF=1 => max_s, SF=0 => min_s!
                            x64::mov_imm64(&mut code, rd, min_s);
                            x64::mov_imm64(&mut code, R11, max_s);
                            x64::cmovcc(&mut code, true, Cc::S, rd, R11);
                            let done_off = code.len();
                            patch_rel32(&mut code, skip_ovf, done_off);
                        }
                        _ => {}
                    }
                    if bits < 64 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                    let w64 = bits != 32;
                    match op {
                        Op::Clz => {
                            if has_bmi2 {
                                x64::lzcnt(&mut code, w64, rd, rs);
                                if bits < 32 {
                                    x64::alu_ri(&mut code, true, 5, rd, i32_of(64 - bits));
                                }
                            } else {
                                // Baseline x86-64 (no LZCNT): `test r, r; jz zero; bsr dst, r; xor dst, (w-1)`.
                                let is64 = bits == 64;
                                x64::test_rr(&mut code, is64, rs, rs);
                                let to_zero = x64::jcc_rel32(&mut code, Cc::E);
                                x64::bsr(&mut code, is64, rd, rs);
                                x64::alu_ri(&mut code, is64, 6, rd, if is64 { 63 } else { 31 });
                                if bits < 32 {
                                    x64::alu_ri(&mut code, false, 5, rd, i32_of(32 - bits));
                                }
                                let to_done = x64::jmp_rel32(&mut code);
                                let zero_off = code.len();
                                patch_rel32(&mut code, to_zero, zero_off);
                                x64::mov_imm64(&mut code, rd, u64::from(bits));
                                let done_off = code.len();
                                patch_rel32(&mut code, to_done, done_off);
                            }
                        }
                        Op::Ctz => {
                            if has_bmi2 {
                                if bits < 32 {
                                    x64::mov_rr(&mut code, false, R11, rs);
                                    x64::alu_ri(&mut code, false, 1, R11, 1i32 << bits);
                                    x64::tzcnt(&mut code, false, rd, R11);
                                } else {
                                    x64::tzcnt(&mut code, w64, rd, rs);
                                }
                            } else {
                                let is64 = bits == 64;
                                x64::test_rr(&mut code, is64, rs, rs);
                                let to_zero = x64::jcc_rel32(&mut code, Cc::E);
                                x64::bsf(&mut code, is64, rd, rs);
                                let to_done = x64::jmp_rel32(&mut code);
                                let zero_off = code.len();
                                patch_rel32(&mut code, to_zero, zero_off);
                                x64::mov_imm64(&mut code, rd, u64::from(bits));
                                let done_off = code.len();
                                patch_rel32(&mut code, to_done, done_off);
                            }
                        }
                        Op::Popcnt => x64::popcnt(&mut code, w64, rd, rs),
                        Op::Bswap => {
                            if rd != rs {
                                x64::mov_rr(&mut code, w64, rd, rs);
                            }
                            if bits == 64 || bits == 32 {
                                x64::bswap(&mut code, bits == 64, rd);
                            } else if bits == 16 {
                                x64::shift_ri(&mut code, false, 1, rd, 8);
                                x64::movzx_w(&mut code, rd, rd);
                            }
                        }
                        Op::Bitrev => {
                            if rd != rs {
                                x64::mov_rr(&mut code, bits == 64, rd, rs);
                            }
                            if bits == 64 {
                                let save_rax = rd == R10;
                                let mreg = if save_rax {
                                    x64::push_r64(&mut code, RAX);
                                    RAX
                                } else {
                                    R10
                                };
                                for (mask, sh) in [
                                    (0x5555_5555_5555_5555u64, 1u8),
                                    (0x3333_3333_3333_3333u64, 2u8),
                                    (0x0f0f_0f0f_0f0f_0f0fu64, 4u8),
                                ] {
                                    x64::mov_imm64(&mut code, mreg, mask);
                                    x64::mov_rr(&mut code, true, R11, rd);
                                    x64::alu_rr(&mut code, true, 0x21, rd, mreg);
                                    x64::shift_ri(&mut code, true, 4, rd, sh);
                                    x64::shift_ri(&mut code, true, 5, R11, sh);
                                    x64::alu_rr(&mut code, true, 0x21, R11, mreg);
                                    x64::alu_rr(&mut code, true, 0x09, rd, R11);
                                }
                                if save_rax {
                                    x64::pop_r64(&mut code, RAX);
                                }
                                x64::bswap(&mut code, true, rd);
                            } else {
                                for (mask, sh) in [(0x5555_5555i32, 1u8), (0x3333_3333i32, 2u8), (0x0f0f_0f0fi32, 4u8)] {
                                    x64::mov_rr(&mut code, false, R11, rd);
                                    x64::alu_ri(&mut code, false, 4, rd, mask);
                                    x64::shift_ri(&mut code, false, 4, rd, sh);
                                    x64::shift_ri(&mut code, false, 5, R11, sh);
                                    x64::alu_ri(&mut code, false, 4, R11, mask);
                                    x64::alu_rr(&mut code, false, 0x09, rd, R11);
                                }
                                match bits {
                                    8 => x64::movzx_b(&mut code, rd, rd),
                                    16 => {
                                        x64::mov_rr(&mut code, false, R11, rd);
                                        x64::shift_ri(&mut code, false, 5, R11, 8);
                                        x64::shift_ri(&mut code, false, 4, rd, 8);
                                        x64::alu_rr(&mut code, false, 0x09, rd, R11);
                                        x64::movzx_w(&mut code, rd, rd);
                                    }
                                    _ => x64::bswap(&mut code, false, rd),
                                }
                            }
                        }
                        _ => {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x64 bitop",
                            });
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                _ => return Ok((code, false)),
            }
        }
    }
    Ok((code, true))
}

#[expect(clippy::too_many_arguments, reason = "FP, call, and control-flow opcode emission in Phase 4")]
fn emit_x64_fp_call_ctrl_inst<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    mut code: Vec<u8, Alloc<'a>>,
    out: &mut Emitted<'a>,
    patches: &mut Vec<Rel32Patch, Alloc<'a>>,
    jt_patches: &mut Vec<JumpTablePatch, Alloc<'a>>,
    guard_patches: &mut Vec<usize, Alloc<'a>>,
    gpr_moves: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
    xmm_moves: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
    const_writes: &mut Vec<(X64Loc, u64), Alloc<'a>>,
    inst: usize,
    op: Op,
    fp_ty: Option<bool>,
    bits: u32,
    next_block: Option<usize>,
) -> Result<(Vec<u8, Alloc<'a>>, usize), TierError> {
    let view = ctx.view;
    let ty = ty_at(view.tys, inst);
    let names = ctx.names;
    let call_mode = ctx.call_mode;
    let has_fma = ctx.has_fma;
    let has_sse41 = ctx.has_sse41;
    let has_ymm = ctx.has_ymm;
    let spill_base = ctx.spill_base;
    let frame_reg = ctx.frame_reg;
    let tail_calls = ctx.tail_calls;
    let const_u64 = ctx.const_u64;
    let fusion = ctx.fusion;
    let loc_of = ctx.loc_of;
    let loc = at_loc(loc_of, inst);
    let alloc = ctx.alloc;
    let load_gpr = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg| ctx.load_gpr(buf, v, scratch);
    let load_xmm = |buf: &mut Vec<u8, Alloc<'a>>, v: u32, double: bool, scratch: XReg| ctx.load_xmm(buf, v, double, scratch);
    let dst_gpr = |i: usize| ctx.dst_gpr(i);
    let dst_xmm = |i: usize| ctx.dst_xmm(i);
    let narrow_x64 = |buf: &mut Vec<u8, Alloc<'a>>, r: XReg, b: u32| X64EmitCtx::narrow_x64(buf, r, b);
    let emit_epilogue = |buf: &mut Vec<u8, Alloc<'a>>| ctx.emit_epilogue(buf);
    let emit_cmp_x64 = |buf: &mut Vec<u8, Alloc<'a>>, cond: IntCond, a: u32, bv: u32, op_ty: Ty| ctx.emit_cmp_x64(buf, cond, a, bv, op_ty);
    let emit_edge_x64 = |buf: &mut Vec<u8, Alloc<'a>>,
                         gpr_m: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
                         xmm_m: &mut Vec<(X64Loc, X64Loc), Alloc<'a>>,
                         cw: &mut Vec<(X64Loc, u64), Alloc<'a>>,
                         tb: u32,
                         astart: usize,
                         alen: usize| {
        ctx.emit_edge_x64(buf, gpr_m, xmm_m, cw, tb, astart, alen)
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
                    let (rd, sp) = dst_gpr(inst)?;
                    emit_cmp_x64(&mut code, cond, a, bv, ty_at(view.tys, to_idx(a)))?;
                    x64::setcc_zext(&mut code, cc_of(cond), rd);
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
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
                    let (rd, sp) = dst_gpr(inst)?;
                    match cond {
                        FloatCond::False => x64::mov_imm64(&mut code, rd, 0),
                        FloatCond::True => x64::mov_imm64(&mut code, rd, 1),
                        _ => {
                            let va = load_xmm(&mut code, a, double, XMM14)?;
                            let vb = load_xmm(&mut code, bv, double, XMM15)?;
                            // `ucomisd`/`ucomiss` sets ZF=PF=CF=1 on NaN; swap operands for `<`/`<=`
                            // so `A` (`CF=0 && ZF=0`) and `Ae` (`CF=0`) automatically reject NaN!
                            match cond {
                                FloatCond::Ogt => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::A, rd);
                                }
                                FloatCond::Oge => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::Ae, rd);
                                }
                                FloatCond::Olt => {
                                    x64::ucomis(&mut code, double, vb, va);
                                    x64::setcc_zext(&mut code, Cc::A, rd);
                                }
                                FloatCond::Ole => {
                                    x64::ucomis(&mut code, double, vb, va);
                                    x64::setcc_zext(&mut code, Cc::Ae, rd);
                                }
                                FloatCond::Oeq => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::E, rd);
                                    x64::setcc_zext(&mut code, Cc::Np, R11);
                                    x64::alu_rr(&mut code, false, 0x21, rd, R11);
                                }
                                FloatCond::One => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::Ne, rd);
                                    x64::setcc_zext(&mut code, Cc::Np, R11);
                                    x64::alu_rr(&mut code, false, 0x21, rd, R11);
                                }
                                FloatCond::Ord => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::Np, rd);
                                }
                                FloatCond::Uno => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::P, rd);
                                }
                                FloatCond::Ueq => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::E, rd);
                                }
                                FloatCond::Une => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::Ne, rd);
                                    x64::setcc_zext(&mut code, Cc::P, R11);
                                    x64::alu_rr(&mut code, false, 0x09, rd, R11);
                                }
                                FloatCond::Ult => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::B, rd);
                                }
                                FloatCond::Ule => {
                                    x64::ucomis(&mut code, double, va, vb);
                                    x64::setcc_zext(&mut code, Cc::Be, rd);
                                }
                                FloatCond::Ugt => {
                                    x64::ucomis(&mut code, double, vb, va);
                                    x64::setcc_zext(&mut code, Cc::B, rd);
                                }
                                FloatCond::Uge => {
                                    x64::ucomis(&mut code, double, vb, va);
                                    x64::setcc_zext(&mut code, Cc::Be, rd);
                                }
                                FloatCond::False | FloatCond::True => {}
                            }
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Select => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (t, f) = (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                    if let Some(double) = fp_ty {
                        let (vd, sp) = dst_xmm(inst)?;
                        let rc = load_gpr(&mut code, at_u32(view.extra, at), R10)?;
                        x64::test_rr(&mut code, false, rc, rc);
                        let vt = load_xmm(&mut code, t, double, XMM14)?;
                        let vf = load_xmm(&mut code, f, double, XMM15)?;
                        let to_false = x64::jcc_rel32(&mut code, Cc::E);
                        if vd != vt {
                            x64::movfp_rr(&mut code, double, vd, vt);
                        }
                        let to_done = x64::jmp_rel32(&mut code);
                        let false_off = code.len();
                        patch_rel32(&mut code, to_false, false_off);
                        if vd != vf {
                            x64::movfp_rr(&mut code, double, vd, vf);
                        }
                        let done_off = code.len();
                        patch_rel32(&mut code, to_done, done_off);
                        if let Some(s) = sp {
                            x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                        }
                    } else {
                        let (rd, sp) = dst_gpr(inst)?;
                        let cc = match at_fusion(fusion, inst) {
                            X64Fusion::CmpSelect { cond, a, b: bv, op_ty } => {
                                emit_cmp_x64(&mut code, cond, a, bv, op_ty)?;
                                cc_of(cond)
                            }
                            _ => {
                                let rc = load_gpr(&mut code, at_u32(view.extra, at), R10)?;
                                x64::test_rr(&mut code, false, rc, rc);
                                Cc::Ne
                            }
                        };
                        let rt = load_gpr(&mut code, t, R10)?;
                        let rf = load_gpr(&mut code, f, R11)?;
                        // `rd = if cc { rt } else { rf }` -> `mov rd, rf; cmovcc rd, rt`!
                        if rd == rt && rd != rf {
                            x64::cmovcc(&mut code, true, cc.invert(), rd, rf);
                        } else {
                            if rd != rf {
                                x64::mov_rr(&mut code, true, rd, rf);
                            }
                            x64::cmovcc(&mut code, true, cc, rd, rt);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                    }
                }
                Op::Zext | Op::Trunc => {
                    let src_v = at_u32(view.data, inst);
                    let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, src_v, R10)?;
                    if rd != rs {
                        x64::mov_rr(&mut code, true, rd, rs);
                    }
                    narrow_x64(&mut code, rd, bits.min(src_bits));
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Sext => {
                    let src_v = at_u32(view.data, inst);
                    let src_bits = ty_at(view.tys, to_idx(src_v)).bits(64);
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, src_v, R10)?;
                    match src_bits {
                        8 => x64::movsx_b(&mut code, rd, rs),
                        16 => x64::movsx_w(&mut code, rd, rs),
                        32 => x64::movsxd(&mut code, rd, rs),
                        64 => {
                            if rd != rs {
                                x64::mov_rr(&mut code, true, rd, rs);
                            }
                        }
                        _ => X64EmitCtx::extend_x64(&mut code, rd, rs, src_bits, true),
                    }
                    if bits < 64 {
                        narrow_x64(&mut code, rd, bits);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fpext => {
                    let (vd, sp) = dst_xmm(inst)?;
                    let vs = load_xmm(&mut code, at_u32(view.data, inst), false, XMM14)?;
                    x64::cvtss2sd(&mut code, vd, vs);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, true, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fptrunc => {
                    let (vd, sp) = dst_xmm(inst)?;
                    let vs = load_xmm(&mut code, at_u32(view.data, inst), true, XMM14)?;
                    x64::cvtsd2ss(&mut code, vd, vs);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, false, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::SitoFp => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 sitofp",
                    })?;
                    let src_v = at_u32(view.data, inst);
                    let src_ty = ty_at(view.tys, to_idx(src_v));
                    let (vd, sp) = dst_xmm(inst)?;
                    if is_i128_ty(src_ty) {
                        gpr_moves.clear();
                        match at_loc(loc_of, to_idx(src_v)) {
                            X64Loc::GprPair(s_lo, s_hi) => {
                                gpr_moves.push((X64Loc::Gpr(RDI), X64Loc::Gpr(s_lo)));
                                gpr_moves.push((X64Loc::Gpr(RSI), X64Loc::Gpr(s_hi)));
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                gpr_moves.push((X64Loc::Gpr(RDI), X64Loc::GprSpill(s0)));
                                gpr_moves.push((X64Loc::Gpr(RSI), X64Loc::GprSpill(s1)));
                            }
                            _ => {
                                return Err(TierError::Refused { tier: TIER, inst: Some(src_v), what: "expected x64 i128 pair" });
                            }
                        }
                        emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                        let target = resolve_x64_c_routine(if double { "__floattidf" } else { "__floattisf" }, out);
                        let call_start = u32_of(code.len());
                        match call_mode {
                            CallMode::DirectBl => {
                                let disp_at = u32_of(x64::call_rel32(&mut code));
                                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                            }
                            CallMode::GotSlot => {
                                let disp_at = u32_of(x64::call_rip_got(&mut code));
                                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                            }
                        }
                        let call_len = u32_of(code.len()) - call_start;
                        if ctx.has_landing {
                            out.unwind.push(blaze_code::unwind::Row {
                                start: call_start,
                                len: call_len,
                                landing: 0,
                                action: blaze_code::unwind::Action::Continue,
                            });
                        }
                        if vd != 0 {
                            x64::movfp_rr(&mut code, double, vd, 0);
                        }
                    } else {
                        let src_bits = src_ty.bits(64);
                        let rs = load_gpr(&mut code, src_v, R10)?;
                        match src_bits {
                            1 => {
                                x64::mov_rr(&mut code, false, R10, rs);
                                x64::neg_r(&mut code, false, R10);
                                x64::cvtsi2s(&mut code, double, false, vd, R10);
                            }
                            8 => {
                                x64::movsx_b(&mut code, R10, rs);
                                x64::cvtsi2s(&mut code, double, false, vd, R10);
                            }
                            16 => {
                                x64::movsx_w(&mut code, R10, rs);
                                x64::cvtsi2s(&mut code, double, false, vd, R10);
                            }
                            32 => x64::cvtsi2s(&mut code, double, false, vd, rs),
                            _ => x64::cvtsi2s(&mut code, double, true, vd, rs),
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::UitoFp => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 uitofp",
                    })?;
                    let src_v = at_u32(view.data, inst);
                    let src_ty = ty_at(view.tys, to_idx(src_v));
                    let (vd, sp) = dst_xmm(inst)?;
                    if is_i128_ty(src_ty) {
                        gpr_moves.clear();
                        match at_loc(loc_of, to_idx(src_v)) {
                            X64Loc::GprPair(s_lo, s_hi) => {
                                gpr_moves.push((X64Loc::Gpr(RDI), X64Loc::Gpr(s_lo)));
                                gpr_moves.push((X64Loc::Gpr(RSI), X64Loc::Gpr(s_hi)));
                            }
                            X64Loc::PairSpill(s0, s1) => {
                                gpr_moves.push((X64Loc::Gpr(RDI), X64Loc::GprSpill(s0)));
                                gpr_moves.push((X64Loc::Gpr(RSI), X64Loc::GprSpill(s1)));
                            }
                            _ => {
                                return Err(TierError::Refused { tier: TIER, inst: Some(src_v), what: "expected x64 i128 pair" });
                            }
                        }
                        emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                        let target = resolve_x64_c_routine(if double { "__floatuntidf" } else { "__floatuntisf" }, out);
                        let call_start = u32_of(code.len());
                        match call_mode {
                            CallMode::DirectBl => {
                                let disp_at = u32_of(x64::call_rel32(&mut code));
                                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                            }
                            CallMode::GotSlot => {
                                let disp_at = u32_of(x64::call_rip_got(&mut code));
                                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                            }
                        }
                        let call_len = u32_of(code.len()) - call_start;
                        if ctx.has_landing {
                            out.unwind.push(blaze_code::unwind::Row {
                                start: call_start,
                                len: call_len,
                                landing: 0,
                                action: blaze_code::unwind::Action::Continue,
                            });
                        }
                        if vd != 0 {
                            x64::movfp_rr(&mut code, double, vd, 0);
                        }
                    } else {
                        let src_bits = src_ty.bits(64);
                        let rs = load_gpr(&mut code, src_v, R10)?;
                        if src_bits <= 32 {
                            // Zero-extended <=32-bit unsigned value always fits in positive i64!
                            x64::mov_rr(&mut code, false, R10, rs);
                            if src_bits < 32 {
                                narrow_x64(&mut code, R10, src_bits);
                            }
                            x64::cvtsi2s(&mut code, double, true, vd, R10);
                        } else {
                            // Exact 64-bit unsigned -> float handling high bit (sticky LSB prevents double-rounding):
                            x64::test_rr(&mut code, true, rs, rs);
                            let to_hi = x64::jcc_rel32(&mut code, Cc::S);
                            x64::cvtsi2s(&mut code, double, true, vd, rs);
                            let to_done = x64::jmp_rel32(&mut code);
                            let hi_off = code.len();
                            patch_rel32(&mut code, to_hi, hi_off);
                            if rs != R10 {
                                x64::mov_rr(&mut code, true, R10, rs);
                            }
                            x64::mov_rr(&mut code, true, R11, R10);
                            x64::shift_ri(&mut code, true, 5, R10, 1); // x >> 1
                            x64::alu_ri(&mut code, false, 4, R11, 1);  // x & 1 (sticky)
                            x64::alu_rr(&mut code, true, 0x09, R10, R11);
                            x64::cvtsi2s(&mut code, double, true, vd, R10);
                            x64::fp_bin(&mut code, double, 0x58, vd, vd); // * 2.0
                            let done_off = code.len();
                            patch_rel32(&mut code, to_done, done_off);
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::FptoSi => {
                    let src_v = at_u32(view.data, inst);
                    let double = is_fp_ty(ty_at(view.tys, to_idx(src_v))).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 fptosi",
                    })?;
                    let (rd, sp) = dst_gpr(inst)?;
                    let vs = load_xmm(&mut code, src_v, double, XMM14)?;
                    let in_range = Flags(at_u8(view.flags, inst)).contains(Flags::IN_RANGE);
                    if in_range {
                        x64::cvtts2si(&mut code, double, bits == 64, rd, vs);
                        if bits < 64 {
                            narrow_x64(&mut code, rd, bits);
                        }
                    } else {
                        // Rust saturating `as`: NaN -> 0, out-of-range -> [MIN_T, MAX_T].
                        x64::cvtts2si(&mut code, double, true, rd, vs);
                        x64::mov_imm64(&mut code, R11, 1u64 << 63); // i64::MIN / integer indefinite
                        x64::alu_rr(&mut code, true, 0x39, rd, R11);
                        let to_in_i64 = x64::jcc_rel32(&mut code, Cc::Ne);
                        // Slow path: `rd == i64::MIN` (either NaN, >= 2^63, or <= -2^63).
                        x64::ucomis(&mut code, double, vs, vs);
                        let to_nan = x64::jcc_rel32(&mut code, Cc::P);
                        // Not NaN: check sign bit of `vs`! Positive => +overflow (MAX_T); negative => MIN_T.
                        x64::mov_xmm_to_gpr(&mut code, double, R10, vs);
                        x64::test_rr(&mut code, double, R10, R10);
                        let to_neg = x64::jcc_rel32(&mut code, Cc::S);
                        let max_s: u64 = (1u64 << (bits - 1)) - 1;
                        let min_s: u64 = if bits == 64 { 1u64 << 63 } else { (1u64 << (bits - 1)) };
                        x64::mov_imm64(&mut code, rd, max_s);
                        let to_done_pos = x64::jmp_rel32(&mut code);
                        let neg_off = code.len();
                        patch_rel32(&mut code, to_neg, neg_off);
                        x64::mov_imm64(&mut code, rd, min_s);
                        let to_done_neg = x64::jmp_rel32(&mut code);
                        let nan_off = code.len();
                        patch_rel32(&mut code, to_nan, nan_off);
                        x64::mov_imm64(&mut code, rd, 0);
                        let to_done_nan = x64::jmp_rel32(&mut code);

                        let in_i64_off = code.len();
                        patch_rel32(&mut code, to_in_i64, in_i64_off);
                        if bits < 64 {
                            let min_clamped = 0u64.wrapping_sub(1u64 << (bits - 1));
                            x64::mov_imm64(&mut code, R11, min_clamped);
                            x64::alu_rr(&mut code, true, 0x39, rd, R11);
                            x64::cmovcc(&mut code, true, Cc::L, rd, R11);
                            x64::mov_imm64(&mut code, R11, max_s);
                            x64::alu_rr(&mut code, true, 0x39, rd, R11);
                            x64::cmovcc(&mut code, true, Cc::G, rd, R11);
                            narrow_x64(&mut code, rd, bits);
                        }
                        let done_off = code.len();
                        patch_rel32(&mut code, to_done_pos, done_off);
                        patch_rel32(&mut code, to_done_neg, done_off);
                        patch_rel32(&mut code, to_done_nan, done_off);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::FptoUi => {
                    let src_v = at_u32(view.data, inst);
                    let double = is_fp_ty(ty_at(view.tys, to_idx(src_v))).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 fptoui",
                    })?;
                    let (rd, sp) = dst_gpr(inst)?;
                    let vs = load_xmm(&mut code, src_v, double, XMM14)?;
                    let in_range = Flags(at_u8(view.flags, inst)).contains(Flags::IN_RANGE);
                    if bits < 64 {
                        if in_range {
                            x64::cvtts2si(&mut code, double, true, rd, vs);
                            narrow_x64(&mut code, rd, bits);
                        } else {
                            let max_u = (1u64 << bits) - 1;
                            let upper_bits: u64 = match (double, bits) {
                                (false, 8) => 0x4380_0000,                  // 256.0f32
                                (false, 16) => 0x4780_0000,                 // 65536.0f32
                                (false, _) => 0x4f80_0000,                  // 2^32 f32
                                (true, 8) => 0x4070_0000_0000_0000,         // 256.0f64
                                (true, 16) => 0x40f0_0000_0000_0000,        // 65536.0f64
                                (true, _) => 0x41f0_0000_0000_0000,         // 2^32 f64
                            };
                            x64::fp_bitwise(&mut code, double, 0x57, XMM15, XMM15); // 0.0
                            x64::ucomis(&mut code, double, vs, XMM15);
                            let to_zero = x64::jcc_rel32(&mut code, Cc::Be); // <= 0.0 or NaN!
                            x64::mov_imm64(&mut code, R10, upper_bits);
                            x64::mov_gpr_to_xmm(&mut code, double, XMM15, R10);
                            x64::ucomis(&mut code, double, vs, XMM15);
                            let to_max = x64::jcc_rel32(&mut code, Cc::Ae); // >= 2^bits or +Inf
                            x64::cvtts2si(&mut code, double, true, rd, vs);
                            let to_done0 = x64::jmp_rel32(&mut code);
                            let zero_off = code.len();
                            patch_rel32(&mut code, to_zero, zero_off);
                            x64::mov_imm64(&mut code, rd, 0);
                            let to_done1 = x64::jmp_rel32(&mut code);
                            let max_off = code.len();
                            patch_rel32(&mut code, to_max, max_off);
                            x64::mov_imm64(&mut code, rd, max_u);
                            let done_off = code.len();
                            patch_rel32(&mut code, to_done0, done_off);
                            patch_rel32(&mut code, to_done1, done_off);
                        }
                    } else {
                        let two63_bits: u64 = if double { 0x43e0_0000_0000_0000 } else { 0x5f00_0000 };
                        let two64_bits: u64 = if double { 0x43f0_0000_0000_0000 } else { 0x5f80_0000 };
                        let mut patch_zero = None;
                        let mut patch_max = None;
                        if !in_range {
                            x64::fp_bitwise(&mut code, double, 0x57, XMM15, XMM15);
                            x64::ucomis(&mut code, double, vs, XMM15);
                            patch_zero = Some(x64::jcc_rel32(&mut code, Cc::Be)); // <= 0.0 or NaN
                            x64::mov_imm64(&mut code, R10, two64_bits);
                            x64::mov_gpr_to_xmm(&mut code, double, XMM15, R10);
                            x64::ucomis(&mut code, double, vs, XMM15);
                            patch_max = Some(x64::jcc_rel32(&mut code, Cc::Ae)); // >= 2^64 or +Inf
                        }
                        x64::mov_imm64(&mut code, R10, two63_bits);
                        x64::mov_gpr_to_xmm(&mut code, double, XMM15, R10);
                        x64::ucomis(&mut code, double, vs, XMM15);
                        let to_hi = x64::jcc_rel32(&mut code, Cc::Ae);
                        x64::cvtts2si(&mut code, double, true, rd, vs);
                        let to_done_lo = x64::jmp_rel32(&mut code);
                        let hi_off = code.len();
                        patch_rel32(&mut code, to_hi, hi_off);
                        if vs != XMM14 {
                            x64::movfp_rr(&mut code, double, XMM14, vs);
                        }
                        x64::fp_bin(&mut code, double, 0x5c, XMM14, XMM15); // vs - 2^63
                        x64::cvtts2si(&mut code, double, true, rd, XMM14);
                        x64::mov_imm64(&mut code, R11, 1u64 << 63);
                        x64::alu_rr(&mut code, true, 0x31, rd, R11); // + 2^63
                        let to_done_hi = x64::jmp_rel32(&mut code);
                        let mut to_done_zero = None;
                        if let Some(pz) = patch_zero {
                            let zoff = code.len();
                            patch_rel32(&mut code, pz, zoff);
                            x64::mov_imm64(&mut code, rd, 0);
                            to_done_zero = Some(x64::jmp_rel32(&mut code));
                        }
                        if let Some(pm) = patch_max {
                            let moff = code.len();
                            patch_rel32(&mut code, pm, moff);
                            x64::mov_imm64(&mut code, rd, u64::MAX);
                        }
                        let done_off = code.len();
                        patch_rel32(&mut code, to_done_lo, done_off);
                        patch_rel32(&mut code, to_done_hi, done_off);
                        if let Some(dz) = to_done_zero {
                            patch_rel32(&mut code, dz, done_off);
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fneg | Op::Fabs | Op::Sqrt => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 unary fp op",
                    })?;
                    let (vd, sp) = dst_xmm(inst)?;
                    let vs = load_xmm(&mut code, at_u32(view.data, inst), double, XMM14)?;
                    match op {
                        Op::Sqrt => x64::sqrts(&mut code, double, vd, vs),
                        Op::Fneg => {
                            let sign_bit = if double { 1u64 << 63 } else { 0x8000_0000 };
                            x64::mov_imm64(&mut code, R10, sign_bit);
                            x64::mov_gpr_to_xmm(&mut code, double, XMM15, R10);
                            if vd != vs {
                                x64::movfp_rr(&mut code, double, vd, vs);
                            }
                            x64::fp_bitwise(&mut code, double, 0x57, vd, XMM15); // xorps/xorpd
                        }
                        _ => {
                            let abs_mask = if double { 0x7fff_ffff_ffff_ffff } else { 0x7fff_ffff };
                            x64::mov_imm64(&mut code, R10, abs_mask);
                            x64::mov_gpr_to_xmm(&mut code, double, XMM15, R10);
                            if vd != vs {
                                x64::movfp_rr(&mut code, double, vd, vs);
                            }
                            x64::fp_bitwise(&mut code, double, 0x54, vd, XMM15); // andps/andpd
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 round op",
                    })?;
                    let (vd, sp) = dst_xmm(inst)?;
                    let vs = load_xmm(&mut code, at_u32(view.data, inst), double, XMM14)?;
                    if has_sse41 {
                        let imm8 = match op {
                            Op::Nearest => 0x08u8,
                            Op::Floor => 0x09,
                            Op::Ceil => 0x0a,
                            _ => 0x0b, // Ftrunc
                        };
                        x64::rounds(&mut code, double, vd, vs, imm8);
                    } else {
                        // Exact baseline SSE2 rounding sequence (handles NaN, Inf, |x| >= 2^23 / 2^52, and -0.0!).
                        let abs_mask = if double { 0x7fff_ffff_ffff_ffffu64 } else { 0x7fff_ffffu64 };
                        let sign_mask = if double { 1u64 << 63 } else { 0x8000_0000u64 };
                        let int_limit = if double { 0x4330_0000_0000_0000u64 } else { 0x4b00_0000u64 };
                        let one_bits = if double { 0x3ff0_0000_0000_0000u64 } else { 0x3f80_0000u64 };
                        if vs != XMM14 {
                            x64::movfp_rr(&mut code, double, XMM14, vs);
                        }
                        x64::mov_xmm_to_gpr(&mut code, double, R10, XMM14);
                        x64::mov_rr(&mut code, true, R11, R10);
                        if double {
                            x64::mov_imm64(&mut code, R10, abs_mask);
                            x64::alu_rr(&mut code, true, 0x21, R11, R10);
                            x64::mov_imm64(&mut code, R10, int_limit);
                            x64::alu_rr(&mut code, true, 0x39, R11, R10);
                        } else {
                            x64::alu_ri(&mut code, false, 4, R11, 0x7fff_ffff);
                            x64::alu_ri(&mut code, false, 7, R11, 0x4b00_0000);
                        }
                        let to_unchanged = x64::jcc_rel32(&mut code, Cc::Ae);
                        // Convert to int and back into XMM15.
                        if op == Op::Nearest {
                            x64::cvts2si(&mut code, double, double, R11, XMM14);
                        } else {
                            x64::cvtts2si(&mut code, double, double, R11, XMM14);
                        }
                        x64::cvtsi2s(&mut code, double, double, XMM15, R11);
                        // Preserve sign of -0.0: OR original sign bit into XMM15.
                        x64::mov_xmm_to_gpr(&mut code, double, R10, XMM14);
                        x64::mov_imm64(&mut code, R11, sign_mask);
                        x64::alu_rr(&mut code, double, 0x21, R10, R11);
                        x64::mov_xmm_to_gpr(&mut code, double, R11, XMM15);
                        x64::alu_rr(&mut code, double, 0x09, R11, R10);
                        x64::mov_gpr_to_xmm(&mut code, double, XMM15, R11);
                        if op == Op::Floor {
                            // If x < trunc(x), subtract 1.0.
                            x64::ucomis(&mut code, double, XMM15, XMM14);
                            let skip_adj = x64::jcc_rel32(&mut code, Cc::Be); // skip if trunc <= x
                            x64::mov_imm64(&mut code, R10, one_bits);
                            x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                            x64::fp_bin(&mut code, double, 0x5c, XMM15, XMM14);
                            let adj_done = code.len();
                            patch_rel32(&mut code, skip_adj, adj_done);
                        } else if op == Op::Ceil {
                            // If x > trunc(x), add 1.0.
                            x64::ucomis(&mut code, double, XMM14, XMM15);
                            let skip_adj = x64::jcc_rel32(&mut code, Cc::Be); // skip if x <= trunc
                            x64::mov_imm64(&mut code, R10, one_bits);
                            x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                            x64::fp_bin(&mut code, double, 0x58, XMM15, XMM14);
                            let adj_done = code.len();
                            patch_rel32(&mut code, skip_adj, adj_done);
                        }
                        if vd != XMM15 {
                            x64::movfp_rr(&mut code, double, vd, XMM15);
                        }
                        let to_done = x64::jmp_rel32(&mut code);
                        let unch_off = code.len();
                        patch_rel32(&mut code, to_unchanged, unch_off);
                        if vd != XMM14 {
                            x64::movfp_rr(&mut code, double, vd, XMM14);
                        }
                        let done_off = code.len();
                        patch_rel32(&mut code, to_done, done_off);
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fround => {
                    // Round half away from zero (`round`/`roundf`; no SSE4.1 rounding mode is it), exact
                    // on baseline SSE2: t = trunc(x) carrying x's sign (round(-0.3) is -0.0), d = x - t,
                    // exact as t and x share a sign and |t| <= |x| < 2^52 (2^23 for f32), then
                    // t + copysign(1, x) when |d| >= 0.5. NaN, +-Inf and |x| >= 2^52 (2^23) are
                    // integral already (or NaN) and pass through unchanged.
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 round op",
                    })?;
                    let (vd, sp) = dst_xmm(inst)?;
                    let vs = load_xmm(&mut code, at_u32(view.data, inst), double, XMM14)?;
                    let abs_mask = if double { 0x7fff_ffff_ffff_ffffu64 } else { 0x7fff_ffffu64 };
                    let sign_mask = if double { 1u64 << 63 } else { 0x8000_0000u64 };
                    let int_limit = if double { 0x4330_0000_0000_0000u64 } else { 0x4b00_0000u64 };
                    let half_bits = if double { 0x3fe0_0000_0000_0000u64 } else { 0x3f00_0000u64 };
                    let one_bits = if double { 0x3ff0_0000_0000_0000u64 } else { 0x3f80_0000u64 };
                    if vs != XMM14 {
                        x64::movfp_rr(&mut code, double, XMM14, vs);
                    }
                    // |x| >= the first float with no fraction bits (or NaN/Inf): unchanged.
                    x64::mov_xmm_to_gpr(&mut code, double, R10, XMM14);
                    x64::mov_rr(&mut code, true, R11, R10);
                    if double {
                        x64::mov_imm64(&mut code, R10, abs_mask);
                        x64::alu_rr(&mut code, true, 0x21, R11, R10);
                        x64::mov_imm64(&mut code, R10, int_limit);
                        x64::alu_rr(&mut code, true, 0x39, R11, R10);
                    } else {
                        x64::alu_ri(&mut code, false, 4, R11, 0x7fff_ffff);
                        x64::alu_ri(&mut code, false, 7, R11, 0x4b00_0000);
                    }
                    let to_unchanged = x64::jcc_rel32(&mut code, Cc::Ae);
                    // XMM15 = trunc(x), with x's sign bit ORed in (keeps -0.0).
                    x64::cvtts2si(&mut code, double, double, R11, XMM14);
                    x64::cvtsi2s(&mut code, double, double, XMM15, R11);
                    x64::mov_xmm_to_gpr(&mut code, double, R10, XMM14);
                    x64::mov_imm64(&mut code, R11, sign_mask);
                    x64::alu_rr(&mut code, double, 0x21, R10, R11);
                    x64::mov_xmm_to_gpr(&mut code, double, R11, XMM15);
                    x64::alu_rr(&mut code, double, 0x09, R11, R10);
                    x64::mov_gpr_to_xmm(&mut code, double, XMM15, R11);
                    // XMM14 = d = x - t; |d| < 0.5 keeps t (finite, so its bits order as its value).
                    x64::fp_bin(&mut code, double, 0x5c, XMM14, XMM15);
                    x64::mov_xmm_to_gpr(&mut code, double, R11, XMM14);
                    if double {
                        x64::mov_imm64(&mut code, R10, abs_mask);
                        x64::alu_rr(&mut code, true, 0x21, R11, R10);
                        x64::mov_imm64(&mut code, R10, half_bits);
                        x64::alu_rr(&mut code, true, 0x39, R11, R10);
                    } else {
                        x64::alu_ri(&mut code, false, 4, R11, 0x7fff_ffff);
                        x64::alu_ri(&mut code, false, 7, R11, 0x3f00_0000);
                    }
                    let skip_adj = x64::jcc_rel32(&mut code, Cc::B);
                    // t += copysign(1.0, t): t carries x's sign.
                    x64::mov_xmm_to_gpr(&mut code, double, R10, XMM15);
                    x64::mov_imm64(&mut code, R11, sign_mask);
                    x64::alu_rr(&mut code, double, 0x21, R10, R11);
                    x64::mov_imm64(&mut code, R11, one_bits);
                    x64::alu_rr(&mut code, double, 0x09, R10, R11);
                    x64::mov_gpr_to_xmm(&mut code, double, XMM14, R10);
                    x64::fp_bin(&mut code, double, 0x58, XMM15, XMM14);
                    let adj_done = code.len();
                    patch_rel32(&mut code, skip_adj, adj_done);
                    if vd != XMM15 {
                        x64::movfp_rr(&mut code, double, vd, XMM15);
                    }
                    let to_done = x64::jmp_rel32(&mut code);
                    let unch_off = code.len();
                    patch_rel32(&mut code, to_unchanged, unch_off);
                    if vd != XMM14 {
                        x64::movfp_rr(&mut code, double, vd, XMM14);
                    }
                    let done_off = code.len();
                    patch_rel32(&mut code, to_done, done_off);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fcopysign => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 fcopysign",
                    })?;
                    let at = to_idx(at_u32(view.data, inst));
                    let (vd, sp) = dst_xmm(inst)?;
                    let vmag = load_xmm(&mut code, at_u32(view.extra, at), double, XMM14)?;
                    let vsgn = load_xmm(&mut code, at_u32(view.extra, at + 1), double, XMM15)?;
                    x64::mov_xmm_to_gpr(&mut code, double, R10, vmag);
                    x64::mov_xmm_to_gpr(&mut code, double, R11, vsgn);
                    let top_shift = if double { 63u8 } else { 31u8 };
                    x64::shift_ri(&mut code, double, 4, R10, 1);         // clear sign bit
                    x64::shift_ri(&mut code, double, 5, R10, 1);
                    x64::shift_ri(&mut code, double, 5, R11, top_shift); // isolate sign bit
                    x64::shift_ri(&mut code, double, 4, R11, top_shift);
                    x64::alu_rr(&mut code, double, 0x09, R10, R11);      // combine mag | sign
                    x64::mov_gpr_to_xmm(&mut code, double, vd, R10);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::FminNum | Op::FmaxNum => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x64 fmin/fmax",
                    })?;
                    let at = to_idx(at_u32(view.data, inst));
                    let (vd, sp) = dst_xmm(inst)?;
                    let va = load_xmm(&mut code, at_u32(view.extra, at), double, XMM14)?;
                    let vb = load_xmm(&mut code, at_u32(view.extra, at + 1), double, XMM15)?;
                    let opc = if op == Op::FminNum { 0x5du8 } else { 0x5fu8 };
                    // IEEE 754-2008 minNum/maxNum: if `b` is NaN -> return `a`;
                    // otherwise `minss/d(a, b)` / `maxss/d(a, b)` (which returns `b` if `a` is NaN!).
                    x64::ucomis(&mut code, double, vb, vb);
                    let to_b_nan = x64::jcc_rel32(&mut code, Cc::P);
                    if vd == vb && vd != va {
                        x64::movfp_rr(&mut code, double, XMM15, vb);
                        x64::movfp_rr(&mut code, double, vd, va);
                        x64::fp_bin(&mut code, double, opc, vd, XMM15);
                    } else {
                        if vd != va {
                            x64::movfp_rr(&mut code, double, vd, va);
                        }
                        x64::fp_bin(&mut code, double, opc, vd, vb);
                    }
                    let to_done = x64::jmp_rel32(&mut code);
                    let b_nan_off = code.len();
                    patch_rel32(&mut code, to_b_nan, b_nan_off);
                    if vd != va {
                        x64::movfp_rr(&mut code, double, vd, va);
                    }
                    let done_off = code.len();
                    patch_rel32(&mut code, to_done, done_off);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Fma | Op::Fmuladd => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x86-64 fp op",
                    })?;
                    let (vd, sp) = dst_xmm(inst)?;
                    let at = to_idx(at_u32(view.data, inst));
                    let fma_ops = match (op, at_fusion(fusion, inst)) {
                        (Op::Fma | Op::Fmuladd, _) if has_fma => {
                            Some((at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2)))
                        }
                        (Op::Fadd, X64Fusion::Fma { a, b, acc }) => Some((a, b, acc)),
                        _ => None,
                    };
                    if let Some((a_v, b_v, c_v)) = fma_ops {
                        let loc_a = at_loc(loc_of, to_idx(a_v));
                        let loc_b = at_loc(loc_of, to_idx(b_v));
                        let loc_c = at_loc(loc_of, to_idx(c_v));
                        if let (X64Loc::XmmSpill(sb), true) = (loc_b, sp.is_some() && !matches!(loc_a, X64Loc::Xmm(_)) && !matches!(loc_c, X64Loc::Xmm(_))) {
                            let vc = load_xmm(&mut code, c_v, double, XMM14)?;
                            if vc != vd {
                                x64::movfp_rr(&mut code, double, vd, vc);
                            }
                            let va = load_xmm(&mut code, a_v, double, XMM15)?;
                            x64::fma3_vfmadd231_mem(&mut code, double, false, vd, va, frame_reg, spill_off(spill_base, sb));
                        } else {
                            let va = load_xmm(&mut code, a_v, double, XMM14)?;
                            let vb = load_xmm(&mut code, b_v, double, XMM15)?;
                            let vc = match loc_c {
                                X64Loc::Xmm(r) => r,
                                _ => {
                                    let dst_c = if vd != va && vd != vb { vd } else if va != XMM14 && vb != XMM14 { XMM14 } else { XMM15 };
                                    load_xmm(&mut code, c_v, double, dst_c)?
                                }
                            };
                            if vd == vc {
                                x64::fma3_vfmadd231(&mut code, double, false, vd, va, vb);
                            } else if vd == va {
                                x64::fma3_vfmadd213(&mut code, double, false, vd, vb, vc);
                            } else if vd == vb {
                                x64::fma3_vfmadd213(&mut code, double, false, vd, va, vc);
                            } else {
                                x64::movfp_rr(&mut code, double, vd, vc);
                                x64::fma3_vfmadd231(&mut code, double, false, vd, va, vb);
                            }
                        }
                    } else if op == Op::Fmuladd {
                        let va = load_xmm(&mut code, at_u32(view.extra, at), double, XMM14)?;
                        let vb = load_xmm(&mut code, at_u32(view.extra, at + 1), double, XMM15)?;
                        if va != XMM14 {
                            x64::movfp_rr(&mut code, double, XMM14, va);
                        }
                        x64::fp_bin(&mut code, double, 0x59, XMM14, vb);
                        let vc = load_xmm(&mut code, at_u32(view.extra, at + 2), double, XMM15)?;
                        x64::fp_bin(&mut code, double, 0x58, XMM14, vc);
                        if vd != XMM14 {
                            x64::movfp_rr(&mut code, double, vd, XMM14);
                        }
                    } else {
                        let va = load_xmm(&mut code, at_u32(view.extra, at), double, XMM14)?;
                        let vb = load_xmm(&mut code, at_u32(view.extra, at + 1), double, XMM15)?;
                        let opc = match op {
                            Op::Fadd => 0x58u8,
                            Op::Fmul => 0x59,
                            Op::Fsub => 0x5c,
                            _ => 0x5e,
                        };
                        if vd == vb && vd != va {
                            x64::movfp_rr(&mut code, double, XMM15, vb);
                            x64::movfp_rr(&mut code, double, vd, va);
                            x64::fp_bin(&mut code, double, opc, vd, XMM15);
                        } else {
                            if vd != va {
                                x64::movfp_rr(&mut code, double, vd, va);
                            }
                            x64::fp_bin(&mut code, double, opc, vd, vb);
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Frem => {
                    let double = fp_ty.ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "non-fp x86-64 frem",
                    })?;
                    let at = to_idx(at_u32(view.data, inst));
                    let (a_v, b_v) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let (vd, sp) = dst_xmm(inst)?;
                    xmm_moves.clear();
                    xmm_moves.push((X64Loc::Xmm(0), at_loc(loc_of, to_idx(a_v))));
                    xmm_moves.push((X64Loc::Xmm(1), at_loc(loc_of, to_idx(b_v))));
                    emit_parallel_x64_xmm(&mut code, xmm_moves, frame_reg, spill_base, has_ymm);
                    let target = resolve_x64_c_routine(if double { "fmod" } else { "fmodf" }, out);
                    let call_start = u32_of(code.len());
                    match call_mode {
                        CallMode::DirectBl => {
                            let disp_at = u32_of(x64::call_rel32(&mut code));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                        }
                        CallMode::GotSlot => {
                            let disp_at = u32_of(x64::call_rip_got(&mut code));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                        }
                    }
                    let call_len = u32_of(code.len()) - call_start;
                    if ctx.has_landing {
                        out.unwind.push(blaze_code::unwind::Row {
                            start: call_start,
                            len: call_len,
                            landing: 0,
                            action: blaze_code::unwind::Action::Continue,
                        });
                    }
                    if vd != 0 {
                        x64::movfp_rr(&mut code, double, vd, 0);
                    }
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, double, vd, frame_reg, spill_off(spill_base, s));
                    }
                }
                Op::Bitcast => {
                    let src_v = at_u32(view.data, inst);
                    let src_fp = is_fp_ty(ty_at(view.tys, to_idx(src_v)));
                    match (src_fp, fp_ty) {
                        (Some(d), None) => {
                            let (rd, sp) = dst_gpr(inst)?;
                            let vs = load_xmm(&mut code, src_v, d, XMM14)?;
                            x64::mov_xmm_to_gpr(&mut code, d, rd, vs);
                            if let Some(s) = sp {
                                x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                            }
                        }
                        (None, Some(d)) => {
                            let (vd, sp) = dst_xmm(inst)?;
                            let rs = load_gpr(&mut code, src_v, R10)?;
                            x64::mov_gpr_to_xmm(&mut code, d, vd, rs);
                            if let Some(s) = sp {
                                x64::store_fp_disp(&mut code, d, vd, frame_reg, spill_off(spill_base, s));
                            }
                        }
                        _ => {
                            let (rd, sp) = dst_gpr(inst)?;
                            let rs = load_gpr(&mut code, src_v, R10)?;
                            if rd != rs {
                                x64::mov_rr(&mut code, true, rd, rs);
                            }
                            if let Some(s) = sp {
                                x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                            }
                        }
                    }
                }
                Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect | Op::Invoke | Op::InvokeIndirect => {
                    let at = to_idx(at_u32(view.data, inst));
                    let sig_id = SigId(at_u32(view.extra, at + 1));
                    let call_sig = view.sig(sig_id);
                    let call_abi = Conv::from_byte(call_sig.conv).and_then(X64Abi::of_conv).ok_or(TierError::Refused {
                        tier: TIER,
                        inst: Some(u32_of(inst)),
                        what: "unsupported x64 call convention",
                    })?;
                    let is_invoke = matches!(op, Op::Invoke | Op::InvokeIndirect);
                    let args_at = if is_invoke { at + 5 } else { at + 3 };
                    let argc = to_idx(at_u32(view.extra, args_at - 1));
                    let is_direct = matches!(op, Op::Call | Op::TailCall | Op::Invoke);
                    let is_explicit_tail = matches!(op, Op::TailCall | Op::TailCallIndirect);
                    let is_tail = !is_invoke && (is_explicit_tail || at_bool(&tail_calls, inst));
                    if is_tail && let Some(disp) = ctx.stack_guard_disp {
                        // R11 also carries an indirect tail target after argument moves.
                        guard_patches.push(stack_protect::emit_x86_64_epilogue_check(&mut code, disp, LINUX_X86_64_CANARY_OFFSET));
                    }
                    let direct_target = if is_direct {
                        let rec = view.reference(RefId(at_u32(view.extra, at)));
                        Some(resolve_x64_outside(names, Outside::Func(rec.place), Space::Func, true, out, inst)?)
                    } else {
                        None
                    };
                    gpr_moves.clear();
                    xmm_moves.clear();
                    const_writes.clear();
                    let mut remat: Vec<(XReg, u32), Alloc<'a>> = Vec::new_in(alloc);
                    if !is_direct {
                        let cv = at_u32(view.extra, at);
                        gpr_moves.push((X64Loc::Gpr(R11), at_loc(loc_of, to_idx(cv))));
                    }
                    let out_stack_base = call_abi.shadow_bytes();
                    let (mut gk, mut fk, mut sb) = (0usize, 0usize, 0u32);
                    let mut win64_byval_cur = 0u64;
                    let mut win64_byval_reg_leas: Vec<(XReg, i32), Alloc<'a>> = Vec::new_in(alloc);
                    // First pass: copy `byval` aggregates and store stacked outgoing args before register moves!
                    for k in 0..argc {
                        let av = at_u32(view.extra, args_at + k);
                        let avi = to_idx(av);
                        let arg_ty = ty_at(view.tys, avi);
                        let synth = ParamRec { facts: 0, ty: arg_ty.0, ext: 0, kind: 0 };
                        let param_rec = call_sig.params.get(k).unwrap_or(&synth);
                        match next_x64_arg(&view, call_abi, k, param_rec, &mut gk, &mut fk, &mut sb) {
                            X64ArgLoc::Gpr(reg) => {
                                let dst = X64Loc::Gpr(reg);
                                let src = at_loc(loc_of, avi);
                                if src == X64Loc::None {
                                    remat.push((reg, av));
                                } else {
                                    gpr_moves.push((dst, src));
                                }
                            }
                            X64ArgLoc::GprPair(r_lo, r_hi) => match at_loc(loc_of, avi) {
                                X64Loc::GprPair(s_lo, s_hi) => {
                                    gpr_moves.push((X64Loc::Gpr(r_lo), X64Loc::Gpr(s_lo)));
                                    gpr_moves.push((X64Loc::Gpr(r_hi), X64Loc::Gpr(s_hi)));
                                }
                                X64Loc::PairSpill(s0, s1) => {
                                    gpr_moves.push((X64Loc::Gpr(r_lo), X64Loc::GprSpill(s0)));
                                    gpr_moves.push((X64Loc::Gpr(r_hi), X64Loc::GprSpill(s1)));
                                }
                                _ => {}
                            },
                            X64ArgLoc::Xmm(reg) => {
                                xmm_moves.push((X64Loc::Xmm(reg), at_loc(loc_of, avi)));
                            }
                            X64ArgLoc::Stack(stack_off) => {
                                let off = out_stack_base.wrapping_add(i32_of(stack_off));
                                if let Some(double) = is_fp_ty(arg_ty) {
                                    let vx = load_xmm(&mut code, av, double, XMM14)?;
                                    x64::store_fp_disp(&mut code, double, vx, RSP, off);
                                } else {
                                    let rx = load_gpr(&mut code, av, R10)?;
                                    x64::store_disp(&mut code, 8, rx, RSP, off);
                                }
                            }
                            X64ArgLoc::StackPair(stack_off) => {
                                let off = out_stack_base.wrapping_add(i32_of(stack_off));
                                let r_lo = ctx.load_pair_half(&mut code, av, false, R10, 0)?;
                                x64::store_disp(&mut code, 8, r_lo, RSP, off);
                                let r_hi = ctx.load_pair_half(&mut code, av, true, R10, 0)?;
                                x64::store_disp(&mut code, 8, r_hi, RSP, off.wrapping_add(8));
                            }
                            X64ArgLoc::SysVByval { stack_off, size } => {
                                let off = out_stack_base.wrapping_add(i32_of(stack_off));
                                let src_r = load_gpr(&mut code, av, R11)?;
                                X64EmitCtx::emit_byval_copy(&mut code, off, src_r, size);
                            }
                            X64ArgLoc::Win64ByvalGpr { reg, size, align } => {
                                let a = (1u64 << align.min(12)).max(16);
                                win64_byval_cur = win64_byval_cur.next_multiple_of(a);
                                let copy_off = ctx.win64_byval_base.wrapping_add(i32_of(win64_byval_cur));
                                win64_byval_cur = win64_byval_cur.saturating_add(u64::from(size));
                                let src_r = load_gpr(&mut code, av, R11)?;
                                X64EmitCtx::emit_byval_copy(&mut code, copy_off, src_r, size);
                                win64_byval_reg_leas.push((reg, copy_off));
                            }
                            X64ArgLoc::Win64ByvalStack { stack_off, size, align } => {
                                let a = (1u64 << align.min(12)).max(16);
                                win64_byval_cur = win64_byval_cur.next_multiple_of(a);
                                let copy_off = ctx.win64_byval_base.wrapping_add(i32_of(win64_byval_cur));
                                win64_byval_cur = win64_byval_cur.saturating_add(u64::from(size));
                                let src_r = load_gpr(&mut code, av, R11)?;
                                X64EmitCtx::emit_byval_copy(&mut code, copy_off, src_r, size);
                                let ptr_off = out_stack_base.wrapping_add(i32_of(stack_off));
                                x64::lea_base_disp(&mut code, true, R10, RSP, copy_off);
                                x64::store_disp(&mut code, 8, R10, RSP, ptr_off);
                            }
                        }
                    }
                    emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                    emit_parallel_x64_xmm(&mut code, xmm_moves, frame_reg, spill_base, has_ymm);
                    for &(reg, v) in remat.iter() {
                        ctx.remat_gpr(&mut code, v, reg)?;
                    }
                    for &(reg, copy_off) in win64_byval_reg_leas.iter() {
                        x64::lea_base_disp(&mut code, true, reg, RSP, copy_off);
                    }
                    if call_abi == X64Abi::SysV64
                        && view.sigs.get(sig_id.index()).is_some_and(|s| s.bits & blaze_lir::func::SigRec::VARIADIC != 0)
                    {
                        // System V: `al` is an upper bound of the vector registers used.
                        x64::mov_imm64(&mut code, RAX, u64::from(u32_of(fk)));
                    }
                    if is_tail {
                        emit_epilogue(&mut code);
                        if let Some(target) = direct_target {
                            match call_mode {
                                CallMode::DirectBl => {
                                    let disp_at = u32_of(x64::jmp_rel32(&mut code));
                                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                                }
                                CallMode::GotSlot => {
                                    let disp_at = u32_of(x64::jmp_rip_got(&mut code));
                                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                                }
                            }
                        } else {
                            x64::jmp_r64(&mut code, R11);
                        }
                        return Ok((code, if is_explicit_tail { 1 } else { 2 }));
                    }
                    let call_start = u32_of(code.len());
                    if let Some(target) = direct_target {
                        match call_mode {
                            CallMode::DirectBl => {
                                let disp_at = u32_of(x64::call_rel32(&mut code));
                                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                            }
                            CallMode::GotSlot => {
                                let disp_at = u32_of(x64::call_rip_got(&mut code));
                                out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                            }
                        }
                    } else {
                        x64::call_r64(&mut code, R11);
                    }
                    let call_len = u32_of(code.len()) - call_start;
                    if is_invoke {
                        // The row lands on the unwind block, by its number until the blocks'
                        // offsets are known (`emit_x64_body` step 6).
                        let unwind_b = at_u32(view.extra, at + 3);
                        let action = landing_action(view.block_kind(Block(unwind_b)))?;
                        out.unwind.push(blaze_code::unwind::Row { start: call_start, len: call_len, landing: unwind_b, action });
                    } else if ctx.has_landing {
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
                        if is_i128_ty(ty) {
                            match loc {
                                X64Loc::GprPair(d_lo, d_hi) => {
                                    gpr_moves.clear();
                                    gpr_moves.push((X64Loc::Gpr(d_lo), X64Loc::Gpr(RAX)));
                                    gpr_moves.push((X64Loc::Gpr(d_hi), X64Loc::Gpr(RDX)));
                                    emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                                }
                                X64Loc::PairSpill(s0, s1) => {
                                    x64::store_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s0));
                                    x64::store_disp(&mut code, 8, RDX, frame_reg, spill_off(spill_base, s1));
                                }
                                _ => {}
                            }
                        } else if classify_x64_pair(&view, ty).is_some() {
                            let members = view.members(ty);
                            let t0 = Ty(members[0]);
                            let t1 = Ty(members[1]);
                            let fp0 = is_fp_ty(t0);
                            let fp1 = is_fp_ty(t1);
                            match loc {
                                X64Loc::GprPair(d0, d1) => {
                                    gpr_moves.clear();
                                    gpr_moves.push((X64Loc::Gpr(d0), X64Loc::Gpr(RAX)));
                                    gpr_moves.push((X64Loc::Gpr(d1), X64Loc::Gpr(RDX)));
                                    emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                                    if t0.bits(64) < 64 {
                                        narrow_x64(&mut code, d0, t0.bits(64));
                                    }
                                    if t1.bits(64) < 64 {
                                        narrow_x64(&mut code, d1, t1.bits(64));
                                    }
                                }
                                X64Loc::XmmPair(d0, d1) => {
                                    xmm_moves.clear();
                                    xmm_moves.push((X64Loc::Xmm(d0), X64Loc::Xmm(0)));
                                    xmm_moves.push((X64Loc::Xmm(d1), X64Loc::Xmm(1)));
                                    emit_parallel_x64_xmm(&mut code, xmm_moves, frame_reg, spill_base, has_ymm);
                                }
                                X64Loc::PairSpill(s0, s1) => {
                                    let (mut gr, mut fr) = (0usize, 0usize);
                                    for (mty, mfp, slot) in [(t0, fp0, s0), (t1, fp1, s1)] {
                                        if let Some(d) = mfp {
                                            let sr = if fr == 0 { 0u8 } else { 1u8 };
                                            fr += 1;
                                            x64::store_fp_disp(&mut code, d, sr, frame_reg, spill_off(spill_base, slot));
                                        } else {
                                            let sr = if gr == 0 { RAX } else { RDX };
                                            gr += 1;
                                            if mty.bits(64) < 64 {
                                                narrow_x64(&mut code, sr, mty.bits(64));
                                            }
                                            x64::store_disp(&mut code, 8, sr, frame_reg, spill_off(spill_base, slot));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        } else if let Some(double) = fp_ty {
                            match loc {
                                X64Loc::Xmm(d) if d != 0 => x64::movfp_rr(&mut code, double, d, 0),
                                X64Loc::XmmSpill(s) => x64::store_fp_disp(&mut code, double, 0, frame_reg, spill_off(spill_base, s)),
                                _ => {}
                            }
                        } else {
                            match loc {
                                X64Loc::Gpr(d) => {
                                    if d != RAX {
                                        x64::mov_rr(&mut code, true, d, RAX);
                                    }
                                    if bits < 64 {
                                        narrow_x64(&mut code, d, bits);
                                    }
                                }
                                X64Loc::GprSpill(s) => {
                                    if bits < 64 {
                                        narrow_x64(&mut code, RAX, bits);
                                    }
                                    x64::store_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s));
                                }
                                _ => {}
                            }
                        }
                    }
                    if is_invoke {
                        let normal = at_u32(view.extra, at + 2);
                        if next_block != Some(to_idx(normal)) {
                            let disp_at = x64::jmp_rel32(&mut code);
                            patches.push(Rel32Patch { disp_at, target_block: normal });
                        }
                    }
                }
                Op::Resume => {
                    // `_Unwind_Resume(exception)`: it does not return. Its call is a row of its
                    // own, as the unwinder looks the call up.
                    let exc = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                    if exc != RDI {
                        x64::mov_rr(&mut code, true, RDI, exc);
                    }
                    let target = resolve_x64_c_routine("_Unwind_Resume", out);
                    let call_start = u32_of(code.len());
                    match call_mode {
                        CallMode::DirectBl => {
                            let disp_at = u32_of(x64::call_rel32(&mut code));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                        }
                        CallMode::GotSlot => {
                            let disp_at = u32_of(x64::call_rip_got(&mut code));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                        }
                    }
                    out.unwind.push(blaze_code::unwind::Row {
                        start: call_start,
                        len: u32_of(code.len()) - call_start,
                        landing: 0,
                        action: blaze_code::unwind::Action::Continue,
                    });
                    x64::ud2(&mut code);
                }
                Op::Jump => {
                    let at = to_idx(at_u32(view.data, inst));
                    let tb = at_u32(view.extra, at);
                    let argc = to_idx(at_u32(view.extra, at + 1));
                    emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, tb, at + 2, argc)?;
                    if next_block != Some(to_idx(tb)) {
                        let disp_at = x64::jmp_rel32(&mut code);
                        patches.push(Rel32Patch { disp_at, target_block: tb });
                    }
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
                        X64Fusion::CmpBr { cond, a, b: bv, op_ty } => {
                            emit_cmp_x64(&mut code, cond, a, bv, op_ty)?;
                            cc_of(cond)
                        }
                        X64Fusion::TestImmBr { val, mask_imm, w64, on_nonzero, .. } => {
                            let rv = load_gpr(&mut code, val, R10)?;
                            let imm = trunc_u32(at_opt(const_u64, to_idx(mask_imm)).ok_or(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "missing test imm32 mask",
                            })?);
                            x64::test_ri(&mut code, w64, rv, imm);
                            if on_nonzero { Cc::Ne } else { Cc::E }
                        }
                        _ => {
                            let rc = load_gpr(&mut code, cv, R10)?;
                            x64::test_rr(&mut code, false, rc, rc);
                            Cc::Ne
                        }
                    };
                    if then_argc == 0 && else_argc == 0 {
                        if next_block == Some(to_idx(else_b)) {
                            let d = x64::jcc_rel32(&mut code, cc);
                            patches.push(Rel32Patch { disp_at: d, target_block: then_b });
                        } else if next_block == Some(to_idx(then_b)) {
                            let d = x64::jcc_rel32(&mut code, cc.invert());
                            patches.push(Rel32Patch { disp_at: d, target_block: else_b });
                        } else {
                            let d1 = x64::jcc_rel32(&mut code, cc);
                            patches.push(Rel32Patch { disp_at: d1, target_block: then_b });
                            let d2 = x64::jmp_rel32(&mut code);
                            patches.push(Rel32Patch { disp_at: d2, target_block: else_b });
                        }
                    } else {
                        let skip_then = x64::jcc_rel32(&mut code, cc.invert());
                        emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, then_b, at + 3, then_argc)?;
                        let jmp_t = x64::jmp_rel32(&mut code);
                        patches.push(Rel32Patch { disp_at: jmp_t, target_block: then_b });
                        let else_off = code.len();
                        patch_rel32(&mut code, skip_then, else_off);
                        emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, else_b, else_at + 2, else_argc)?;
                        if next_block != Some(to_idx(else_b)) {
                            let jmp_e = x64::jmp_rel32(&mut code);
                            patches.push(Rel32Patch { disp_at: jmp_e, target_block: else_b });
                        }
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

                    // Check if all case targets have zero edge arguments so we can emit an O(1) PIC jump table!
                    let mut all_cases_zero_args = true;
                    if !wide {
                        let mut pos = cases_at + 1;
                        for _ in 0..num_cases {
                            pos += width_words;
                            let case_argc = to_idx(at_u32(view.extra, pos + 1));
                            if case_argc != 0 {
                                all_cases_zero_args = false;
                                break;
                            }
                            pos += 2 + case_argc;
                        }
                    }

                    if !wide
                        && all_cases_zero_args
                        && let Some((min_v, span)) = dense_switch_plan(&view, inst)
                    {
                        // Dense O(1) PIC jump table:
                        //   r10 = scrutinee - min_v
                        //   cmp r10, span - 1; ja default
                        //   lea r11, [rip + table]
                        //   movsxd r10, dword ptr [r11 + r10*4]
                        //   add r10, r11
                        //   jmp r10
                        let rscrut = load_gpr(&mut code, scrutinee, R10)?;
                        if rscrut != R10 {
                            x64::mov_rr(&mut code, true, R10, rscrut);
                        }
                        if scrut_bits < 64 {
                            narrow_x64(&mut code, R10, scrut_bits);
                        }
                        if min_v != 0 {
                            if let Ok(imm) = i32::try_from(min_v.cast_signed()) {
                                x64::alu_ri(&mut code, true, 5, R10, imm);
                            } else {
                                x64::mov_imm64(&mut code, R11, min_v);
                                x64::alu_rr(&mut code, true, 0x29, R10, R11);
                            }
                        }
                        x64::alu_ri(&mut code, true, 7, R10, i32_of(span - 1));
                        let ja_default = x64::jcc_rel32(&mut code, Cc::A);
                        let lea_disp = x64::lea_rip_rel(&mut code, R11);
                        x64::movsxd_sib(&mut code, R10, R11, R10, 2);
                        x64::alu_rr(&mut code, true, 0x01, R10, R11);
                        x64::jmp_r64(&mut code, R10);

                        let default_stub_off = if default_argc > 0 {
                            let stub = code.len();
                            patch_rel32(&mut code, ja_default, stub);
                            emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, default_block, at + 3, default_argc)?;
                            let dj = x64::jmp_rel32(&mut code);
                            patches.push(Rel32Patch { disp_at: dj, target_block: default_block });
                            Some(stub)
                        } else {
                            patches.push(Rel32Patch { disp_at: ja_default, target_block: default_block });
                            None
                        };

                        let table_base = code.len();
                        patch_rel32(&mut code, lea_disp, table_base);
                        let mut targets: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(span, alloc);
                        let mut is_default_slot: Vec<bool, Alloc<'a>> = Vec::with_capacity_in(span, alloc);
                        for _ in 0..span {
                            targets.push(default_block);
                            is_default_slot.push(true);
                        }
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
                            set_at(&mut targets, slot, case_block);
                            set_at(&mut is_default_slot, slot, false);
                        }
                        for slot in 0..span {
                            let entry_at = code.len();
                            code.extend_from_slice(&0i32.to_le_bytes());
                            let target_off = if at_bool(&is_default_slot, slot) { default_stub_off } else { None };
                            jt_patches.push(JumpTablePatch {
                                entry_at,
                                table_base,
                                target_block: at_u32(&targets, slot),
                                target_off,
                            });
                        }
                    } else {
                        // Sparse switch: linear compare-and-branch chain.
                        let w64 = wide || scrut_bits == 64;
                        let cmp_word = |buf: &mut Vec<u8, Alloc<'a>>, reg: XReg, value: u64| {
                            if value == 0 {
                                x64::test_rr(buf, w64, reg, reg);
                            } else if let Ok(imm) = i32::try_from(value.cast_signed()) {
                                x64::alu_ri(buf, w64, 7, reg, imm);
                            } else {
                                x64::mov_imm64(buf, R11, value);
                                x64::alu_rr(buf, w64, 0x39, reg, R11);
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
                                let lo = ctx.load_pair_half(&mut code, scrutinee, false, R10, 0)?;
                                cmp_word(&mut code, lo, case_val);
                                let skip = x64::jcc_rel32(&mut code, Cc::Ne);
                                let hi = ctx.load_pair_half(&mut code, scrutinee, true, R10, 0)?;
                                cmp_word(&mut code, hi, high);
                                Some(skip)
                            } else {
                                let rscrut = load_gpr(&mut code, scrutinee, R10)?;
                                cmp_word(&mut code, rscrut, case_val);
                                None
                            };
                            if case_argc == 0 {
                                let d = x64::jcc_rel32(&mut code, Cc::E);
                                patches.push(Rel32Patch { disp_at: d, target_block: case_block });
                            } else {
                                let skip = x64::jcc_rel32(&mut code, Cc::Ne);
                                emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, case_block, case_args_start, case_argc)?;
                                let d = x64::jmp_rel32(&mut code);
                                patches.push(Rel32Patch { disp_at: d, target_block: case_block });
                                let after = code.len();
                                patch_rel32(&mut code, skip, after);
                            }
                            if let Some(skip) = low_mismatch {
                                let after = code.len();
                                patch_rel32(&mut code, skip, after);
                            }
                        }
                        emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, default_block, at + 3, default_argc)?;
                        if next_block != Some(to_idx(default_block)) {
                            let d = x64::jmp_rel32(&mut code);
                            patches.push(Rel32Patch { disp_at: d, target_block: default_block });
                        }
                    }
                }
                Op::Return => {
                    let at = to_idx(at_u32(view.data, inst));
                    let retc = to_idx(at_u32(view.extra, at));
                    if retc == 0 {
                        // SysV64 and Win64 both require returning the hidden `sret` pointer in `RAX`!
                        if let Some(sp_inst) = ctx.sret_param {
                            match at_loc(loc_of, sp_inst) {
                                X64Loc::Gpr(s) if s != RAX => x64::mov_rr(&mut code, true, RAX, s),
                                X64Loc::GprSpill(s) => x64::load_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s)),
                                _ => {}
                            }
                        }
                    } else if retc == 2 {
                        gpr_moves.clear();
                        xmm_moves.clear();
                        let mut remat: Vec<(XReg, u32), Alloc<'a>> = Vec::new_in(alloc);
                        let (mut gr, mut fr) = (0usize, 0usize);
                        for ridx in 0..2usize {
                            let rv = at_u32(view.extra, at + 1 + ridx);
                            let rvi = to_idx(rv);
                            let rty = ty_at(view.tys, rvi);
                            let src = at_loc(loc_of, rvi);
                            if is_fp_ty(rty).is_some() {
                                let dst = X64Loc::Xmm(if fr == 0 { 0 } else { 1 });
                                fr += 1;
                                xmm_moves.push((dst, src));
                            } else {
                                let reg = if gr == 0 { RAX } else { RDX };
                                gr += 1;
                                if src == X64Loc::None {
                                    remat.push((reg, rv));
                                } else {
                                    gpr_moves.push((X64Loc::Gpr(reg), src));
                                }
                            }
                        }
                        emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                        emit_parallel_x64_xmm(&mut code, xmm_moves, frame_reg, spill_base, has_ymm);
                        for &(reg, v) in remat.iter() {
                            ctx.remat_gpr(&mut code, v, reg)?;
                        }
                    } else if retc == 1 {
                        let rv = at_u32(view.extra, at + 1);
                        let rvi = to_idx(rv);
                        let rty = ty_at(view.tys, rvi);
                        if is_i128_ty(rty) {
                            gpr_moves.clear();
                            match at_loc(loc_of, rvi) {
                                X64Loc::GprPair(s_lo, s_hi) => {
                                    gpr_moves.push((X64Loc::Gpr(RAX), X64Loc::Gpr(s_lo)));
                                    gpr_moves.push((X64Loc::Gpr(RDX), X64Loc::Gpr(s_hi)));
                                }
                                X64Loc::PairSpill(s0, s1) => {
                                    gpr_moves.push((X64Loc::Gpr(RAX), X64Loc::GprSpill(s0)));
                                    gpr_moves.push((X64Loc::Gpr(RDX), X64Loc::GprSpill(s1)));
                                }
                                _ => {}
                            }
                            emit_parallel_x64_gpr(&mut code, gpr_moves, frame_reg, spill_base);
                        } else if let Some(double) = is_fp_ty(rty) {
                            match at_loc(loc_of, rvi) {
                                X64Loc::Xmm(s) if s != 0 => x64::movfp_rr(&mut code, double, 0, s),
                                X64Loc::XmmSpill(s) => x64::load_fp_disp(&mut code, double, 0, frame_reg, spill_off(spill_base, s)),
                                _ => {}
                            }
                        } else {
                            match at_loc(loc_of, rvi) {
                                X64Loc::Gpr(s) if s != RAX => x64::mov_rr(&mut code, true, RAX, s),
                                X64Loc::GprSpill(s) => x64::load_disp(&mut code, 8, RAX, frame_reg, spill_off(spill_base, s)),
                                X64Loc::None => ctx.remat_gpr(&mut code, rv, RAX)?,
                                _ => {}
                            }
                        }
                    }
                    if let Some(disp) = ctx.stack_guard_disp {
                        guard_patches.push(stack_protect::emit_x86_64_epilogue_check(&mut code, disp, LINUX_X86_64_CANARY_OFFSET));
                    }
                    emit_epilogue(&mut code);
                    x64::ret(&mut code);
                }
                Op::TargetIntrinsic => {
                    let at = to_idx(at_u32(view.data, inst));
                    let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
                    if name == b"blaze.prefetch.r1" {
                        let ptr_v = at_u32(view.extra, at + 2);
                        let rptr = load_gpr(&mut code, ptr_v, R10)?;
                        x64::prefetcht0(&mut code, rptr, 0);
                    } else if name == b"blaze.va_start_sysv64" {
                        // psABI §3.5.7: `{ gp_offset: u32, fp_offset: u32, overflow_arg_area, reg_save_area }`.
                        let Some(va) = ctx.va_start else {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "`blaze.va_start_sysv64` outside a SysV64 C-variadic definition",
                            });
                        };
                        let rdst = load_gpr(&mut code, at_u32(view.extra, at + 2), R10)?;
                        x64::mov_imm64(&mut code, R11, u64::from(va.gp_offset));
                        x64::store_disp(&mut code, 4, R11, rdst, 0);
                        x64::mov_imm64(&mut code, R11, u64::from(va.fp_offset));
                        x64::store_disp(&mut code, 4, R11, rdst, 4);
                        x64::lea_base_disp(&mut code, true, R11, RBP, va.overflow_rbp);
                        x64::store_disp(&mut code, 8, R11, rdst, 8);
                        x64::lea_base_disp(&mut code, true, R11, RBP, va.save_rbp);
                        x64::store_disp(&mut code, 8, R11, rdst, 16);
                    } else if name == b"llvm.x86.sse2.pause" {
                        code.extend_from_slice(&[0xF3, 0x90]);
                    } else if name == b"llvm.x86.xgetbv" {
                        let (rd, sp) = dst_gpr(inst)?;
                        let xcr_v = at_u32(view.extra, at + 2);
                        let rxcr = load_gpr(&mut code, xcr_v, R10)?;
                        if rxcr != R10 {
                            x64::mov_rr(&mut code, false, R10, rxcr);
                        }
                        x64::push_r64(&mut code, RAX);
                        x64::push_r64(&mut code, RCX);
                        x64::push_r64(&mut code, RDX);
                        x64::mov_rr(&mut code, false, RCX, R10);
                        // `xgetbv`: reads XCR[ECX] into EDX:EAX.
                        code.extend_from_slice(&[0x0F, 0x01, 0xD0]);
                        x64::shift_ri(&mut code, true, 4, RDX, 32);
                        x64::mov_rr(&mut code, false, R10, RAX);
                        x64::alu_rr(&mut code, true, 0x09, R10, RDX);
                        x64::pop_r64(&mut code, RDX);
                        x64::pop_r64(&mut code, RCX);
                        x64::pop_r64(&mut code, RAX);
                        if rd != R10 {
                            x64::mov_rr(&mut code, true, rd, R10);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                    } else if let Some((data_bytes, is64)) = match name {
                        b"llvm.x86.sse42.crc32.32.8" => Some((1u8, false)),
                        b"llvm.x86.sse42.crc32.32.16" => Some((2u8, false)),
                        b"llvm.x86.sse42.crc32.32.32" => Some((4u8, false)),
                        b"llvm.x86.sse42.crc32.64.64" => Some((8u8, true)),
                        _ => None,
                    } {
                        let (rd, sp) = dst_gpr(inst)?;
                        let crc_v = at_u32(view.extra, at + 2);
                        let data_v = at_u32(view.extra, at + 3);
                        let rcrc = load_gpr(&mut code, crc_v, R10)?;
                        let rdata = load_gpr(&mut code, data_v, R11)?;
                        if rcrc != R10 {
                            x64::mov_rr(&mut code, is64, R10, rcrc);
                        }
                        x64::crc32_rr(&mut code, data_bytes, R10, rdata);
                        if rd != R10 {
                            x64::mov_rr(&mut code, is64, rd, R10);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, frame_reg, spill_off(spill_base, s));
                        }
                    } else {
                        return Err(TierError::Refused {
                            tier: TIER,
                            inst: Some(u32_of(inst)),
                            what: "unsupported x86-64 target_intrinsic",
                        });
                    }
                }
                Op::Trap | Op::Unreachable => x64::ud2(&mut code),
                _ => return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: op.name() }),
            }
        }
    }
    Ok((code, 1))
}

#[cfg(test)]
mod tests {
    use blaze_code::record::Symbol;
    use blaze_lir::{
        AtomicRmw, Flags, Op, Ordering, Scalar, Ty,
        builder::{Builder, Facts, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, ParamKind, RefKind, SlotKind},
    };
    use blaze_own::Alloc;
    use blaze_tier::{Machine, Named, Names, Outside, RoutinePlaces};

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

    struct NoNames;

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
    fn emits_fma3_for_vector_fma_and_mul_add_for_fmuladd_without_fma() {
        let alloc = test_alloc();
        for (elem, lanes, double, l256) in [
            (Scalar::F32, 4u32, false, false),
            (Scalar::F64, 2, true, false),
            (Scalar::F32, 8, false, true),
            (Scalar::F64, 4, true, true),
        ] {
            let vty = Ty::vector(elem, lanes).expect("valid vector fp type");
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
            let func = b.finish_checked().expect("vector Fma LIR builds");

            let emitted = emit_opt_x64(
                func.view(),
                &NoNames,
                CallMode::DirectBl,
                Machine::AVX2 | Machine::FMA,
                alloc,
            )
            .expect("x86-64 FMA3 emits");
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
        let v4f32 = Ty::vector(Scalar::F32, 4).expect("v4f32");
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
        let func = b.finish_checked().expect("vector Fmuladd LIR builds");

        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
            .expect("Op::Fmuladd without Machine::FMA lowers to vmulps + vaddps");
        assert!(has_vex3(&emitted.code, 1, false, false, 0x59), "expected vmulps");
        assert!(has_vex3(&emitted.code, 1, false, false, 0x58), "expected vaddps");
        assert!(!has_vex3(&emitted.code, 2, false, false, 0xb8), "must not emit FMA3 without Machine::FMA");
    }

    #[test]
    fn emits_x86_xgetbv_target_intrinsic() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let xcr = b.param(Ty::I32);
        let intr_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I64)]);
        let intr_id = b.intrinsic("llvm.x86.xgetbv", intr_sig);
        let val = b.target_intrinsic(intr_id, &[xcr]);
        b.ret(&[val]);
        let func = b.finish_checked().expect("xgetbv LIR builds");

        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
            .expect("llvm.x86.xgetbv emits on x86-64");
        assert!(
            emitted.code.windows(3).any(|w| w == [0x0F, 0x01, 0xD0]),
            "expected xgetbv opcode 0F 01 D0 in {:02x?}",
            emitted.code.as_slice()
        );
    }

    /// A SysV64 C-variadic definition keeps a 176-byte register save area: its prologue stores
    /// all six argument GPRs and all eight argument XMMs `rbp`-relative before any named
    /// parameter moves, and `blaze.va_start_sysv64` fills the `va_list`. `blaze.va_start_sysv64`
    /// outside such a definition, and a Win64 variadic definition, are refused by name.
    #[test]
    fn emits_sysv64_c_variadic_definition_register_save_area() {
        let alloc = test_alloc();
        let build = |conv: Conv, variadic: Variadic| {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(conv, variadic, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let va_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let va_start = b.intrinsic("blaze.va_start_sysv64", va_sig);
            let slot = b.slot(24, 3, blaze_lir::func::SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I64);
            let va = b.slot_addr(slot);
            let _ = b.target_intrinsic(va_start, &[va]);
            let area = b.load(Ty::I64, Flags::NONE, va, 16, MemAttrs::aligned(3));
            let r = b.binary(Op::Add, Flags::NONE, a, area);
            b.ret(&[r]);
            b.finish_checked().expect("variadic LIR builds")
        };

        let func = build(Conv::C, Variadic::Yes);
        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
            .unwrap_or_else(|e| panic!("a SysV64 C-variadic definition emits: {e:?}"));
        let code = emitted.code.as_slice();
        // `movdqu [rbp + disp], xmmN` (N < 8: no REX): `F3 0F 7F` with rm = rbp, mod 01 or 10.
        let xmm_saves = code
            .windows(4)
            .filter(|w| w[..3] == [0xf3, 0x0f, 0x7f] && w[3] & 7 == 5 && matches!(w[3] >> 6, 1 | 2))
            .count();
        assert_eq!(xmm_saves, 8, "all eight argument XMMs saved rbp-relative: {code:02x?}");
        // `mov [rbp + disp], r64`: `REX.W(R) 89` with rm = rbp; rdi, rsi, rdx, rcx then r8, r9.
        let gpr_saves: usize = [(0x48u8, 7u8), (0x48, 6), (0x48, 2), (0x48, 1), (0x4c, 0), (0x4c, 1)]
            .iter()
            .filter(|&&(rex, reg)| {
                code.windows(3).any(|w| w[0] == rex && w[1] == 0x89 && w[2] & 7 == 5 && (w[2] >> 3) & 7 == reg && matches!(w[2] >> 6, 1 | 2))
            })
            .count();
        assert_eq!(gpr_saves, 6, "all six argument GPRs saved rbp-relative: {code:02x?}");
        assert!(emitted.unwind_frame.is_some(), "a C-variadic definition keeps a frame");

        let not_variadic = build(Conv::C, Variadic::No);
        let refused = emit_opt_x64(not_variadic.view(), &NoNames, CallMode::DirectBl, 0, alloc);
        assert!(
            matches!(refused, Err(blaze_tier::TierError::Refused { what, .. }) if what.contains("va_start_sysv64")),
            "va_start outside a C-variadic definition is refused by name: {:?}",
            refused.as_ref().err()
        );
        let win64 = build(Conv::Win64, Variadic::Yes);
        let refused = emit_opt_x64(win64.view(), &NoNames, CallMode::DirectBl, 0, alloc);
        assert!(
            matches!(refused, Err(blaze_tier::TierError::Refused { what: "variadic Win64 signature", .. })),
            "a Win64 C-variadic definition is refused by name: {:?}",
            refused.as_ref().err()
        );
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
            let func = b.finish_checked().expect("crc32 LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .unwrap_or_else(|e| panic!("{name} emits on x86-64: {e}"));
            assert!(
                emitted.code.windows(3).any(|w| w == [0x0f, 0x38, opc]),
                "{name}: expected crc32 opcode 0F 38 {opc:02x} in {:02x?}",
                emitted.code.as_slice()
            );
        }

        // `llvm.x86.avx2.pshuf.b` emits `vpshufb ymm` (VEX.256.66.0F38 00) + `vzeroupper`.
        let v32 = Ty::vector(Scalar::I8, 32).expect("v32i8");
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
        let func = b.finish_checked().expect("avx2 pshufb LIR builds");
        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
            .expect("llvm.x86.avx2.pshuf.b emits with AVX2");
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
            let vty = Ty::vector(scalar, lanes).expect("vec ty");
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
                let func = b.finish_checked().expect("vec shift LIR builds");

                if !avx2_only {
                    let sse2 = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                        .expect("baseline SSE2 vector shift/not/neg emits");
                    assert!(!sse2.code.is_empty());
                }
                let avx2 = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
                    .expect("AVX2 vector shift/not/neg emits");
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
            let vty = Ty::vector(Scalar::I32, lanes).expect("vNi32");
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
                let func = b.finish_checked().expect("vector min/max LIR builds");

                let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
                    .expect("vector min/max emits");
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
        let func = b.finish_checked().expect("prefetch LIR builds");

        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
            .expect("blaze.prefetch.r1 emits on baseline x86-64");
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
        let v16i8 = Ty::vector(Scalar::I8, 16).expect("v16i8");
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
        let func = b.finish_checked().expect("tbl16 LIR builds");

        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
            .expect("blaze.neon.tbl16 emits with AVX2");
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
        let v16i8 = Ty::vector(Scalar::I8, 16).expect("v16i8");
        let v4i32 = Ty::vector(Scalar::I32, 4).expect("v4i32");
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
            let func = b.finish_checked().expect("sdot/udot LIR builds");

            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
                .expect("blaze.neon.sdot/udot emits with AVX2");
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
            let vty = Ty::vector(scalar, lanes).expect("vector ty");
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
                let func = b.finish_checked().expect("extract LIR builds");

                let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .expect("baseline SSE2 Op::Extract must emit cleanly");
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
                    _ => false,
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
            let vty = Ty::vector(scalar, lanes).expect("avx2 vec ty");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(ret_ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v = b.load(vty, Flags::NONE, p, 0, MemAttrs::aligned(0));
            let elem = b.extract(v, lane);
            b.ret(&[elem]);
            let func = b.finish_checked().expect("avx2 extract LIR builds");

            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
                .expect("AVX2 256-bit Op::Extract must emit cleanly");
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
            let len_c = b.iconst(Ty::I64, n as u128);
            b.bulk(Op::Memmove, Flags::NONE, dst, src, len_c, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = b.finish_checked().expect("x64 small memmove LIR builds");

            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("x64 small const memmove must emit cleanly");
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
        let func = b.finish_checked().expect("x64 large memmove LIR builds");
        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
            .expect("x64 large memmove lowers to external memmove call");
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
            (Op::Srem, Ty::I32, 2),
            (Op::Sdiv, Ty::I8, 2),
            (Op::Srem, Ty::I16, 2),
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
            let func = b.finish_checked().expect("div/rem LIR builds");

            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("div/rem emits cleanly");
            assert_eq!(
                emitted.traps.len(),
                expected_traps,
                "{op:?} ({ty:?}) expected {expected_traps} trap rows, got {}",
                emitted.traps.len()
            );
            for trap in &emitted.traps {
                let off = usize::try_from(trap.at).expect("trap offset fits usize");
                assert_eq!(
                    emitted.code.get(off..off + 2),
                    Some(&[0x0f, 0x0b][..]),
                    "{op:?} trap row at {off} must point directly at ud2 (0F 0B)"
                );
            }
        }
    }

    #[test]
    fn feature_gates_clz_bsr_baseline_vs_lzcnt_bmi2() {
        let alloc = test_alloc();
        for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let r = b.unary(Op::Clz, Flags::NONE, x);
            b.ret(&[r]);
            let func = b.finish_checked().expect("clz LIR builds");

            // Baseline (`features == 0`): MUST emit `bsr` (`0F BD` NOT preceded by `0xF3`) + `xor`, NEVER `lzcnt`!
            let base = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("baseline clz emits");
            let has_lzcnt = base.code.windows(4).any(|w| {
                (w[0] == 0xf3 && w[1] == 0x0f && w[2] == 0xbd)
                    || (w[0] == 0xf3 && (w[1] & 0xf0) == 0x40 && w[2] == 0x0f && w[3] == 0xbd)
            });
            let has_bsr = base.code.windows(2).any(|w| w == [0x0f, 0xbd]) && !has_lzcnt;
            assert!(!has_lzcnt, "baseline Clz ({ty:?}) MUST NOT emit lzcnt (F3 0F BD)");
            assert!(has_bsr, "baseline Clz ({ty:?}) must emit bsr (0F BD)");

            // BMI2 (`Machine::BMI2`): emits `lzcnt` (`F3 [REX] 0F BD`).
            let bmi2 = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::BMI2, alloc)
                .expect("bmi2 clz emits");
            let bmi2_has_lzcnt = bmi2.code.windows(4).any(|w| {
                (w[0] == 0xf3 && w[1] == 0x0f && w[2] == 0xbd)
                    || (w[0] == 0xf3 && (w[1] & 0xf0) == 0x40 && w[2] == 0x0f && w[3] == 0xbd)
            });
            assert!(bmi2_has_lzcnt, "BMI2 Clz ({ty:?}) must emit lzcnt (F3 [REX] 0F BD)");
        }
    }

    #[test]
    fn enforces_arch_aware_tail_call_limits_sysv64_6_gpr_vs_win64_4_slots() {
        let alloc = test_alloc();
        let build_tail_candidate = |conv: Conv, n_args: usize| {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let mut params = blaze_own::Vec::with_capacity_in(n_args, alloc);
            for _ in 0..n_args {
                params.push(Param::of(Ty::I64));
            }
            let sig = b.sig(conv, Variadic::No, &params, &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut args = blaze_own::Vec::with_capacity_in(n_args, alloc);
            for _ in 0..n_args {
                args.push(b.param(Ty::I64));
            }
            let res = b.call(Flags::NONE, callee, sig, &args);
            b.ret(&[res]);
            b.finish_checked().expect("tail candidate LIR builds")
        };

        // SysV64: 6 GPRs -> tail-calls (`jmp rel32` 0xE9); 7 GPRs -> normal `call rel32` (0xE8)!
        let sysv6 = build_tail_candidate(Conv::SysV64, 6);
        let e6 = emit_opt_x64(sysv6.view(), &OneCName("callee6"), CallMode::DirectBl, 0, alloc)
            .expect("SysV64 6-arg TCO emits");
        assert_eq!(e6.relocs.len(), 1);
        let op6 = e6.code[usize::try_from(e6.relocs[0].at).expect("at") - 1];
        assert_eq!(op6, 0xe9, "SysV64 6 GPR args must tail-call via jmp rel32 (0xE9)");

        let sysv7 = build_tail_candidate(Conv::SysV64, 7);
        let e7 = emit_opt_x64(sysv7.view(), &OneCName("callee7"), CallMode::DirectBl, 0, alloc)
            .expect("SysV64 7-arg non-TCO emits");
        assert_eq!(e7.relocs.len(), 1);
        let op7 = e7.code[usize::try_from(e7.relocs[0].at).expect("at") - 1];
        assert_eq!(op7, 0xe8, "SysV64 7 GPR args MUST NOT tail-call (must emit call rel32 0xE8)");

        // Win64: 4 positional args -> tail-calls (`0xE9`); 5 positional args -> normal `call rel32` (`0xE8`)!
        let win4 = build_tail_candidate(Conv::Win64, 4);
        let ew4 = emit_opt_x64(win4.view(), &OneCName("win4"), CallMode::DirectBl, 0, alloc)
            .expect("Win64 4-arg TCO emits");
        assert_eq!(ew4.relocs.len(), 1);
        let opw4 = ew4.code[usize::try_from(ew4.relocs[0].at).expect("at") - 1];
        assert_eq!(opw4, 0xe9, "Win64 4 positional args must tail-call via jmp rel32 (0xE9)");

        let win5 = build_tail_candidate(Conv::Win64, 5);
        let ew5 = emit_opt_x64(win5.view(), &OneCName("win5"), CallMode::DirectBl, 0, alloc)
            .expect("Win64 5-arg non-TCO emits");
        assert_eq!(ew5.relocs.len(), 1);
        let opw5 = ew5.code[usize::try_from(ew5.relocs[0].at).expect("at") - 1];
        assert_eq!(opw5, 0xe8, "Win64 5 positional args MUST NOT tail-call (must emit call rel32 0xE8)");
    }

    #[test]
    fn emits_all_six_fp_int_conversions_and_core_fp_ops() {
        let alloc = test_alloc();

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
            let func = b.finish_checked().expect("conv LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("conversion emits on baseline x86-64");
            assert!(
                has_sse_op(&emitted.code, prefix, opc),
                "{op:?} ({src_ty:?} -> {dst_ty:?}) missing expected SSE op {prefix:02x} [REX] 0f {opc:02x}"
            );
        }

        // 2. Unary FP ops: Fneg, Fabs, Sqrt, Floor, Ceil, Ftrunc, Nearest, Fround (both baseline SSE2 and SSE4.1!).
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
                let func = b.finish_checked().expect("unary fp LIR builds");

                let base = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .expect("baseline unary FP emits");
                assert_eq!(base.code.last().copied(), Some(0xc3));
                if matches!(op, Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest) {
                    assert!(
                        !base.code.windows(3).any(|w| w == [0x0f, 0x3a, 0x0a] || w == [0x0f, 0x3a, 0x0b]),
                        "baseline SSE2 {op:?} must not emit SSE4.1 roundss/roundsd"
                    );
                    let sse41 = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::AVX2, alloc)
                        .expect("SSE4.1 round emits");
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
                let func = b.finish_checked().expect("binary fp LIR builds");
                let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .expect("binary FP emits");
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
                let func = b.finish_checked().expect("overflow LIR builds");
                let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .expect("overflow + project emits");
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
                let func = b.finish_checked().expect("sat LIR builds");
                let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .expect("sat op emits");
                assert_eq!(emitted.code.last().copied(), Some(0xc3));
            }
        }
        for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(ty);
            let r = b.unary(Op::Bitrev, Flags::NONE, x);
            b.ret(&[r]);
            let func = b.finish_checked().expect("bitrev LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("bitrev emits");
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
            let func = b.finish_checked().expect("dense switch LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("dense switch emits");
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
            let func = b.finish_checked().expect("sparse switch LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("sparse switch emits");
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
            let func = b.finish_checked().expect("cmpxchg LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("cmpxchg emits cleanly");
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
                let func = b.finish_checked().expect("atomic_rmw LIR builds");
                let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                    .expect("atomic_rmw emits cleanly");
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
            let func = b.finish_checked().expect("inline bulk LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("inline bulk emits");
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
            let func = b.finish_checked().expect("dynamic bulk LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("dynamic bulk emits external call");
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
            let func = b.finish_checked().expect("inline memcmp LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("inline 8B memcmp emits");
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
            let func = b.finish_checked().expect("dynamic memcmp LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("dynamic memcmp emits");
            assert_eq!(emitted.relocs.len(), 1);
            assert_eq!(emitted.targets[0].symbol, Symbol::of_name("memcmp"));
        }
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
            let func = b.finish_checked().expect("SysV64 8-GPR LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("SysV64 >6 GPR stacked args must emit");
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
            let func = b.finish_checked().expect("SysV64 FP pair return LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("SysV64 2-value FP return emits");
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
            let func = b.finish_checked().expect("SysV64 sret LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("SysV64 sret emits");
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
            let func = b.finish_checked().expect("Win64 full ABI LIR builds");

            let emitted = emit_opt_x64(func.view(), &OneCName("win64_callee"), CallMode::DirectBl, 0, alloc)
                .expect("Win64 full ABI emits cleanly");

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
            let func = b.finish_checked().expect("Win64 sret LIR builds");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("Win64 sret emits");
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
            let func = b.finish_checked().expect("i128 add LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 add emits");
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
            let func = b.finish_checked().expect("i128 sub LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 sub emits");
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
            let func = b.finish_checked().expect("i128 mul LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 mul emits");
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
            let func = b.finish_checked().expect("i128 kitchen-sink LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 bitwise/shift/cast/mem/stack emits");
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
            let func = b.finish_checked().expect("i128 icmp LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 icmp emits");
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
            let func = b.finish_checked().expect("i128 div/rem LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, 0, alloc)
                .expect("i128 div/rem emits");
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
                        _ => None,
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
            b.resume(exc);
            let func = b.finish_checked().expect("i128 invoke LIR");
            let emitted = emit_opt_x64(func.view(), &CalleeNames, CallMode::GotSlot, 0, alloc)
                .expect("i128 invoke emits");
            assert!(!emitted.unwind.is_empty(), "i128 invoke must record unwind row");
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
            let func = b.finish_checked().expect("i128 binary LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 sat/minmax emits");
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
            let func = b.finish_checked().expect("i128 unary LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
                .expect("i128 bitop emits");
            assert_eq!(emitted.code.last().copied(), Some(0xc3));
        }
    }

    #[test]
    fn emits_sysv64_tls_addr_with_fs_zero_and_got_pc32_relocs() {
        let alloc = test_alloc();

        struct TlsNames;
        impl Names for TlsNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::TlsDesc => Some(Named::Symbol(Symbol::of_name("tls_desc"))),
                    Outside::Tls(0) => Some(Named::Symbol(Symbol::of_name("my_tls_var"))),
                    Outside::TlsGetter => Some(Named::Symbol(Symbol::of_name("tls_getter"))),
                    _ => None,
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
        let func = b.finish_checked().expect("tls_addr LIR");

        for (mode, expected_getter_kind) in [
            (CallMode::DirectBl, blaze_tier::RelocKind::Pc32),
            (CallMode::GotSlot, blaze_tier::RelocKind::GotPc32),
        ] {
            let emitted = emit_opt_x64(func.view(), &TlsNames, mode, 0, alloc)
                .expect("SysV64 Op::TlsAddr emits cleanly");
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
            let func = b.finish_checked().expect("SysV64 byval LIR");

            let emitted = emit_opt_x64(func.view(), &OneCName("byval_callee"), CallMode::DirectBl, 0, alloc)
                .expect("SysV64 byval caller + callee emits");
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
            let func = b.finish_checked().expect("Win64 byval LIR");

            let emitted = emit_opt_x64(func.view(), &OneCName("win64_byval_callee"), CallMode::DirectBl, 0, alloc)
                .expect("Win64 byval caller emits");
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
            let func = b.finish_checked().expect("leaf LIR");
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc).expect("leaf emits");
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
            let func = b.finish_checked().expect("framed LIR");
            let emitted = emit_opt_x64(func.view(), &OneCName("ping"), CallMode::DirectBl, 0, alloc)
                .expect("framed caller emits");
            assert!(emitted.code.starts_with(&[0x55, 0x48, 0x89, 0xe5]), "must emit push rbp; mov rbp, rsp");
            let uf = emitted.unwind_frame.expect("framed function must populate unwind_frame");
            assert_eq!(uf.x_pairs, 0b00111, "must record rbx (bit 0), r12 (bit 1), r13 (bit 2) in x_pairs");
            assert_eq!(uf.d_pairs, 0);
            assert!(uf.word().is_ok(), "unwind_frame must encode to a valid Frame word");
            // 3 callee-save pushes (24B) + 8B alignment padding = 32B below saved rbp (16B-aligned!).
            assert_eq!(emitted.frame, 32, "emitted.frame must equal total bytes below saved rbp");
            assert_eq!(emitted.frame % 16, 0, "emitted.frame must keep RSP 16-byte aligned");
            // And the record must seal cleanly into `bzcode10`!
            let sealed = blaze_tier::record::seal(emitted).expect("framed x86-64 record must seal cleanly");
            assert!(sealed.record().unwind_frame.is_some());
        }
    }

    #[test]
    fn emits_x64_bpg2_branch_weights_flip_emitted_block_order() {
        use blaze_own::testing::TestHeap;

        use super::{emit_opt_x64_with_bpg2, emit_opt_x64_with_pgo};
        use super::super::bolt::{Bpg2BodyKey, Bpg2Profile, BranchEntropyEntry};

        // Symmetric side-effecting diamond with distinct 32-bit immediates
        // (`0x1357_2469` in `arm_a` storing to `[ptr + 0]` vs `0x2469_1357` in `arm_b` storing to
        // `[ptr + 8]`): flipping `BPG2` branch weights on `entry`'s `Op::Br` must flip which arm
        // is emitted first in the x86-64 machine code (Rule 23: test the cause directly).
        let alloc = test_alloc();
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

        let func = b.finish_checked().expect("bpg2 x64 diamond LIR builds");
        let view = func.view();
        let entry_br = u32::try_from(view.terminator(entry)).expect("entry br fits u32");
        let sym = Symbol::of_name("x86_64::bpg2_diamond");

        let prof_favor_a = Bpg2Profile::new_in(
            &[BranchEntropyEntry {
                body: sym.0,
                br_inst: entry_br,
                taken: 9_950,
                not_taken: 50,
                mispredicts: 10,
            }],
            &[],
            TestHeap,
        );
        let prof_favor_b = Bpg2Profile::new_in(
            &[BranchEntropyEntry {
                body: sym.0,
                br_inst: entry_br,
                taken: 50,
                not_taken: 9_950,
                mispredicts: 10,
            }],
            &[],
            TestHeap,
        );

        let em_a = emit_opt_x64_with_bpg2(
            view,
            &NoNames,
            CallMode::DirectBl,
            0,
            Some((prof_favor_a.as_view(), Bpg2BodyKey::from(sym))),
            alloc,
        )
        .expect("x64 emit favoring arm_a succeeds");
        let em_b = emit_opt_x64_with_bpg2(
            view,
            &NoNames,
            CallMode::DirectBl,
            0,
            Some((prof_favor_b.as_view(), Bpg2BodyKey::from(sym))),
            alloc,
        )
        .expect("x64 emit favoring arm_b succeeds");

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
        let em_cb = emit_opt_x64_with_pgo(
            view,
            &NoNames,
            CallMode::DirectBl,
            0,
            Some(&cb_favor_b),
            alloc,
        )
        .expect("x64 emit_with_pgo succeeds");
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

            let func = b.finish_verified().expect("x86-64 fast_mode loop LIR verifies");

            let (em_fast, st_fast) = emit_opt_x64_with_stats(
                func.view(),
                &NoNames,
                CallMode::GotSlot,
                Machine::X64_LEVEL,
                true,
                alloc,
            )
            .expect("x86-64 fast_mode emit must succeed");
            let (em_opt, st_opt) = emit_opt_x64_with_stats(
                func.view(),
                &NoNames,
                CallMode::GotSlot,
                Machine::X64_LEVEL,
                false,
                alloc,
            )
            .expect("x86-64 opt emit must succeed");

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
        let func = b.finish_verified().expect("i128 scaled ptr_add LIR verifies");
        let em = emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, alloc)
            .expect("x86-64 opt emit must handle i128 scaled ptr_add without skipping ptr_add");
        assert!(blaze_tier::record::seal(em).is_ok());

        // 2. `vec64` (`<2 x i32>`, scale 3) and `vec128` (`<4 x i32>`, scale 4) scaled `ptr_add`.
        for (vty, shift_bits, align_log2) in [
            (Ty::vector(Scalar::I32, 2).expect("v2i32"), 3u128, 3u8),
            (Ty::vector(Scalar::I32, 4).expect("v4i32"), 4u128, 4u8),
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
            let vfunc = vb.finish_verified().expect("vector scaled ptr_add LIR verifies");
            let vem = emit_opt_x64(vfunc.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, alloc)
                .expect("x86-64 opt emit must handle vector scaled ptr_add without skipping ptr_add");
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
            let func = b.finish_verified().expect("i128 overflow LIR verifies");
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
                let func = b.finish_verified().expect("i128 conv + frem LIR verifies");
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
                    _ => None,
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
        let func = b.finish_verified().expect("naked x64 LIR verifies");

        for (mode, want_kind) in [
            (CallMode::DirectBl, blaze_tier::RelocKind::Pc32),
            (CallMode::GotSlot, blaze_tier::RelocKind::GotPc32),
        ] {
            let em = emit_opt_x64(func.view(), &OneSym, mode, Machine::X64_LEVEL, alloc)
                .expect("naked x86-64 fn must emit bare instructions without prologue");
            assert!(em.is_x86_64);
            assert!(em.unwind.is_empty(), "naked fn emits no unwind rows");
            // First instruction must be `test rdi, rdi` (`48 85 ff`), never `push rbp` (`55`).
            assert_eq!(&em.code[..3], &[0x48, 0x85, 0xff]);
            assert_eq!(em.relocs.len(), 1);
            assert_eq!(em.relocs[0].kind, want_kind);
            assert_eq!(em.relocs[0].addend, -4);
            assert_eq!(em.targets.len(), 1);
            assert_eq!(
                em.targets[0],
                blaze_code::record::Target { space: blaze_code::record::Space::Func, symbol: Symbol([0x42; 32]) }
            );

            let em_c = emit_opt_x64(func.view(), &OneCName("blaze_naked_callee"), mode, Machine::X64_LEVEL, alloc)
                .expect("naked x86-64 fn with C sym emits");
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
            let src_ty = Ty::vector(src_s, lanes).expect("src vec");
            let dst_ty = Ty::vector(dst_s, lanes).expect("dst vec");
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
            let func = b.finish_verified().expect("widen LIR verifies");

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
        let v4i64 = Ty::vector(Scalar::I64, 4).expect("v4i64");
        let v4i32 = Ty::vector(Scalar::I32, 4).expect("v4i32");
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
        let func = b.finish_verified().expect("trunc LIR verifies");
        emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
            .expect("AVX2 Trunc v4i64->v4i32 must emit cleanly");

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
            let src_ty = Ty::vector(src_s, lanes).expect("src vec64");
            let dst_ty = Ty::vector(dst_s, lanes).expect("dst vec");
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
            let func = b.finish_verified().expect("widen64 LIR verifies");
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
            let vty = Ty::vector(scalar, lanes).expect("sat vec ty");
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
            let func = b.finish_verified().expect("sat LIR verifies");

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
            let vty = Ty::vector(Scalar::I32, lanes).expect("v32");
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
                let func = b.finish_verified().expect("i32 sat LIR verifies");
                let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                    .unwrap_or_else(|e| panic!("AVX2 {op:?} {vty:?} failed: {e:?}"));
                assert!(has_vex3(&em.code, 2, false, l256, want_0f38));
                assert!(blaze_tier::record::seal(em).is_ok());
            }
        }

        // Exact `blaze_lex::utf8::first_invalid_avx2` combination: `llvm.x86.avx2.pshuf.b` + `<32 x i8> UsubSat`.
        {
            let v32 = Ty::vector(Scalar::I8, 32).expect("v32i8");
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
            b.ret(&[]);
            let func = b.finish_verified().expect("utf8 avx2 pattern verifies");
            let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                .expect("vpshufb + UsubSat <32 x i8> must emit cleanly");
            assert!(has_vex3(&em.code, 2, false, true, 0x00), "expected vpshufb ymm");
            assert!(has_vex3(&em.code, 1, false, true, 0xd8), "expected vpsubusb ymm");
            assert!(blaze_tier::record::seal(em).is_ok());
        }

        // 2. Vector `Op::Insert` across 128-bit & 256-bit int & FP lanes.
        for (scalar, lanes, lane) in [
            (Scalar::I8, 16u32, 13u32),
            (Scalar::I32, 4, 2),
            (Scalar::I64, 4, 3),
            (Scalar::F32, 4, 1),
            (Scalar::F64, 4, 2),
        ] {
            let vty = Ty::vector(scalar, lanes).expect("insert vec");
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
            let func = b.finish_verified().expect("insert LIR verifies");
            let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                .unwrap_or_else(|e| panic!("Op::Insert {vty:?} lane {lane} failed: {e:?}"));
            assert!(blaze_tier::record::seal(em).is_ok());
        }

        // 3. Vector FP `Fdiv`, `Sqrt`, `Fneg`, `Fabs` on 128-bit & 256-bit `f32`/`f64`.
        for (scalar, lanes, l256) in [(Scalar::F32, 4u32, false), (Scalar::F64, 2, false), (Scalar::F32, 8, true), (Scalar::F64, 4, true)] {
            let vty = Ty::vector(scalar, lanes).expect("fp vec");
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
            let func = b.finish_verified().expect("vec fp LIR verifies");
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
            let vty = Ty::vector(scalar, lanes).expect("red vec");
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
                let func = b.finish_verified().expect("reduce LIR verifies");
                let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, Machine::X64_LEVEL, alloc)
                    .unwrap_or_else(|e| panic!("AVX2 {op:?} {vty:?} failed: {e:?}"));
                assert!(blaze_tier::record::seal(em).is_ok());
            }
        }

        // 5. `x64_lanes_needed` regression: scalar `TargetIntrinsic` (`llvm.x86.sse2.pause`) in the same
        //    function as an unsupported vector op (`Op::ReduceMul`) MUST still legalize cleanly via Optimizer.
        {
            use blaze_tier::Tier as _;
            let v4 = Ty::vector(Scalar::I32, 4).expect("v4i32");
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let psig = b.sig(Conv::C, Variadic::No, &[], &[]);
            let pause = b.intrinsic("llvm.x86.sse2.pause", psig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pin = b.param(Ty::PTR);
            b.target_intrinsic(pause, &[]);
            let v = b.load(v4, Flags::NONE, pin, 0, MemAttrs::aligned(0));
            let prod = b.convert(Op::ReduceMul, Flags::NONE, Ty::I32, v);
            b.ret(&[prod]);
            let func = b.finish_verified().expect("scalar intrinsic + reduce_mul verifies");
            let x64_mach = Machine { arch: crate::Arch::X86_64, os: blaze_tier::Os::Linux, features: Machine::X64_LEVEL };
            assert!(
                crate::opt::x64_lanes_needed(&func.view(), x64_mach),
                "scalar TargetIntrinsic must NOT disable x64_lanes_needed for unsupported ReduceMul"
            );
            let em = crate::opt::Optimizer::standalone()
                .emit(func.verified(), &NoNames, x64_mach, alloc)
                .expect("Optimizer must legalize ReduceMul despite scalar pause TargetIntrinsic");
            assert!(blaze_tier::record::seal(em).is_ok());
        }
    }

    #[test]
    fn stack_restore_and_unused_dyn_alloca_are_emitted_by_exhaustive_side_effect_classifier() {
        let alloc = test_alloc();
        // Causal regression: `Op::StackRestore` returns `Ty::NONE` (`X64Loc::None`) and was
        // previously skipped silently because `has_side_effect` omitted `Op::StackRestore` / `Op::DynAlloca`.
        assert!(super::x64_op_has_side_effect(Op::StackRestore));
        assert!(super::x64_op_has_side_effect(Op::DynAlloca));
        assert!(super::x64_op_has_side_effect(Op::Frem));
        assert!(!super::x64_op_has_side_effect(Op::Add));

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let saved = b.stack_save();
        b.stack_restore(saved);
        b.ret(&[]);
        let func = b.finish_verified().expect("stack_save + stack_restore LIR verifies");
        let em = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc)
            .expect("x86-64 must emit stack_save + stack_restore");
        // `mov rsp, <reg>` is `[0x48 | 0x4c, 0x89, modrm]` with `(modrm & 0xc7) == 0xc4`.
        let has_mov_rsp_from_reg = em.code.windows(3).any(|w| {
            (w[0] == 0x48 || w[0] == 0x4c) && w[1] == 0x89 && (w[2] & 0xc7) == 0xc4
        });
        assert!(
            has_mov_rsp_from_reg,
            "Op::StackRestore must emit `mov rsp, <saved>` (not be skipped as dead X64Loc::None)"
        );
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
        let func2 = b2.finish_verified().expect("unused dyn_alloca + stack_restore verifies");
        let em2 = emit_opt_x64(func2.view(), &NoNames, CallMode::DirectBl, 0, alloc)
            .expect("x86-64 must emit unused dyn_alloca + stack_restore");
        assert!(em2.code.len() > em.code.len(), "unused DynAlloca must still be emitted");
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

        let func = b.finish_verified().expect("nested loop + call LIR verifies");
        let em = emit_opt_x64(func.view(), &OneCName("helper_fn"), CallMode::DirectBl, 0, alloc)
            .expect("nested loop + call x86-64 emit must succeed");
        // Live values `n` and `bias` cross the inner-loop call and must save callee-saved GPRs!
        let unwind = em.unwind_frame.expect("nested loop with call must emit unwind frame");
        assert_ne!(unwind.x_pairs, 0, "values live across loop call must allocate callee-saved GPRs");
        assert!(blaze_tier::record::seal(em).is_ok());
    }
}
