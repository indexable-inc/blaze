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
use blaze_code::record::{OWN_RELRO, Space, Symbol, Target};
use blaze_lir::{
    AtomicRmw, Block, Flags, FloatCond, IntCond, Op, Ordering, Ty, View,
    func::{BlockKind, Conv, IntrinsicId, ParamKind, RefId, RefKind, SigId},
};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, Vec, soa, with_brand};
use blaze_tier::{Emitted, Named, Names, Outside, Reloc, RelocKind, TierError, TierName};

use super::CallMode;
use super::enc_x64::{
    self as x64, Cc, R8, R9, R10, R11, R12, R13, R14, R15, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP, XReg,
};
use super::layout::compute_block_layout;
use super::regalloc::{self, is_fp_ty, is_vec128_ty, is_vec256_ty, is_vec512_ty, is_vec_mask_ty};
use super::release_opts::{MagicUdiv64, compute_magic_udiv64, detect_tail_calls};

/// `asm!` blocks (x86_64/asm.rs).
mod asm;

const TIER: TierName = TierName::Optimizer;

/// System V AMD64 integer argument registers (`rdi, rsi, rdx, rcx, r8, r9`).
const SYSV_ARG_GPR: [XReg; 6] = [RDI, RSI, RDX, RCX, R8, R9];
/// System V AMD64 FP argument registers (`xmm0..xmm7`).
const SYSV_ARG_FP: [XReg; 8] = [0, 1, 2, 3, 4, 5, 6, 7];

/// Caller-saved allocatable GPRs (`r10`/`r11` permanently reserved as scratch/cycle-breakers).
const CALLER_SAVED_X64: &[XReg] = &[R8, R9, RDI, RSI, RAX, RDX, RCX];
/// Callee-saved allocatable GPRs (`rbx, r12..r15`).
const CALLEE_SAVED_X64: &[XReg] = &[RBX, R12, R13, R14, R15];
/// Caller-saved allocatable XMMs (`xmm14`/`xmm15` permanently reserved as FP scratch).
const CALLER_SAVED_XMM: &[XReg] = &[8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7];

const XMM14: XReg = 14;
const XMM15: XReg = 15;
/// Maximum byte length for x86-64 `Optimizer`'s inline overlap-safe `Op::Memmove`.
const OPT_X64_MEMMOVE_INLINE_MOST: u64 = 32;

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
fn i64_of<T>(n: T) -> i64
where
    i64: TryFrom<T>,
{
    i64::try_from(n).unwrap_or(i64::MAX)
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
    /// A call's two results: spill slots `s` and `s + 1`, member 0 and member 1.
    PairSpill(u32),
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
/// The two members of a call's compound result (`rax`/`rdx` for integers and pointers,
/// `xmm0`/`xmm1` for floats, each class in order), or `None` for any other value.
fn x64_pair_call(view: &View<'_>, inst: usize) -> Option<[Ty; 2]> {
    if !matches!(view.op(inst), Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect) {
        return None;
    }
    match view.members(ty_at(view.tys, inst)) {
        &[a, b] => {
            let (a, b) = (Ty(a), Ty(b));
            (is_supported_x64_scalar(a) && is_supported_x64_scalar(b) && a != Ty::NONE && b != Ty::NONE).then_some([a, b])
        }
        _ => None,
    }
}

/// How many of a call's arguments go on the stack (System V: past 6 integer and 8 vector
/// registers, each in an 8-byte slot, in argument order).
fn x64_stack_args(view: &View<'_>, inst: usize) -> usize {
    let at = to_idx(at_u32(view.data, inst));
    let args_at = if matches!(view.op(inst), Op::Invoke | Op::InvokeIndirect) { at + 5 } else { at + 3 };
    let argc = to_idx(at_u32(view.extra, args_at - 1));
    let (mut g, mut f, mut s) = (0usize, 0usize, 0usize);
    for k in 0..argc {
        let v = to_idx(at_u32(view.extra, args_at + k));
        if is_fp_ty(ty_at(view.tys, v)).is_some() {
            if f < SYSV_ARG_FP.len() { f += 1 } else { s += 1 }
        } else if g < SYSV_ARG_GPR.len() {
            g += 1;
        } else {
            s += 1;
        }
    }
    s
}

fn u64_of_usize(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

fn is_x64_overflow(op: Op) -> bool {
    matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow)
}

/// What an invoke's row does when its unwind block is of `kind`.
fn landing_action(kind: BlockKind) -> Result<blaze_code::unwind::Action, TierError> {
    match kind {
        BlockKind::Cleanup => Ok(blaze_code::unwind::Action::Cleanup),
        BlockKind::Catch => Ok(blaze_code::unwind::Action::Catch),
        BlockKind::Terminate => Ok(blaze_code::unwind::Action::Terminate),
        BlockKind::Normal | BlockKind::Cold => Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 invoke unwinding to a block that is not a landing block" }),
    }
}

/// The bulk operation at `inst` is a call of its C routine: every `memcpy`, `memset`, `memcmp`,
/// and a `memmove` whose length is not a constant within [`OPT_X64_MEMMOVE_INLINE_MOST`].
fn x64_bulk_calls(view: &View<'_>, inst: usize) -> bool {
    match view.op(inst) {
        Op::Memcpy | Op::Memset | Op::Memcmp => true,
        Op::Memmove => {
            let len_v = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 2));
            !extract_const_u64(view, len_v).is_some_and(|n| n <= OPT_X64_MEMMOVE_INLINE_MOST)
        }
        _ => false,
    }
}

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

fn check_x64_sig(view: &View<'_>, sig_id: SigId, inst: Option<u32>) -> Result<(), TierError> {
    let Some(rec) = view.sigs.get(sig_id.index()) else {
        return Err(TierError::Refused { tier: TIER, inst, what: "missing signature" });
    };
    if Conv::from_byte(rec.conv) != Some(Conv::C) {
        return Err(TierError::Refused { tier: TIER, inst, what: "non-C x86-64 signature" });
    }
    // A call may be variadic (`al` says how many vector registers it passes); a function's own
    // signature may not (its `va_list` is not built here).
    if inst.is_none() && rec.bits & blaze_lir::func::SigRec::VARIADIC != 0 {
        return Err(TierError::Refused { tier: TIER, inst, what: "variadic x86-64 function" });
    }
    let sig = view.sig(sig_id);
    // Past 6 integer and 8 vector registers, parameters are on the stack (`x64_stack_args`).
    for p in sig.params {
        if !matches!(ParamKind::from_byte(p.kind), Some(ParamKind::Value | ParamKind::Sret)) {
            return Err(TierError::Refused { tier: TIER, inst, what: "byval parameter on x86-64" });
        }
        let ty = Ty(p.ty);
        if !is_supported_x64_scalar(ty) || ty == Ty::NONE {
            return Err(TierError::Refused { tier: TIER, inst, what: "unsupported x86-64 param type" });
        }
    }
    if sig.rets.len() > 2 {
        return Err(TierError::Refused { tier: TIER, inst, what: "x86-64 return > 2 values" });
    }
    for r in sig.rets {
        let ty = Ty(r.ty);
        if ParamKind::from_byte(r.kind) != Some(ParamKind::Value) || !is_supported_x64_scalar(ty) || ty == Ty::NONE {
            return Err(TierError::Refused { tier: TIER, inst, what: "unsupported x86-64 return type" });
        }
        // The function's own two results go out in rax/rdx (`Op::Return`).
        if inst.is_none() && sig.rets.len() == 2 && is_fp_ty(ty).is_some() {
            return Err(TierError::Refused { tier: TIER, inst, what: "x86-64 function returning two values with a float among them" });
        }
    }
    Ok(())
}

#[inline]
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
/// the 8 bytes its register holds past its lanes: only load, store, shuffle, extract and the
/// integer reduces are built for one (`emit_x64` takes a function with any other to its lanes).
pub(super) fn x64_vec64_unbuilt(view: &View<'_>, inst: usize) -> bool {
    let op = view.op(inst);
    let mut takes = false;
    view.each_value(inst, |v| takes |= is_vec64_ty(ty_at(view.tys, to_idx(v))).is_some());
    (is_vec64_ty(ty_at(view.tys, inst)).is_some() && !matches!(op, Op::Load | Op::Shuffle | Op::Uninit | Op::Freeze))
        || (takes && !matches!(op, Op::Store | Op::Shuffle | Op::Extract | Op::ReduceAdd | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmax))
}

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
    check_x64_sig(view, SigId(view.head.sig), None)?;
    for inst in 0..view.len() {
        let ty = ty_at(view.tys, inst);
        let vec_ty = is_x64_vec_ty(ty, has_avx2, has_avx512);
        let mask_ty = is_vec_mask_ty(ty);
        let op = view.op(inst);
        if is_x64_overflow(op) {
            let a = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst))));
            let at = ty_at(view.tys, a);
            if !(at.is_scalar() && at.is_int() && at.bits(64) <= 64) {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 overflow op wider than 64 bits" });
            }
        } else if op == Op::Cmpxchg {
            let e = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1));
            let et = ty_at(view.tys, e);
            if is_fp_ty(et).is_some() || mem_bytes_of(et).is_none() {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 cmpxchg of other than an integer or pointer" });
            }
        } else if x64_pair_call(view, inst).is_some() {
        } else if let Some(checked) = asm::check(view, inst) {
            checked?;
        } else if op == Op::Project {
            let at = to_idx(at_u32(view.data, inst));
            let src = to_idx(at_u32(view.extra, at));
            let sop = view.op(src);
            if !(is_x64_overflow(sop) || sop == Op::Cmpxchg || x64_pair_call(view, src).is_some()) || at_u32(view.extra, at + 1) > 1 {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 project of other than an overflow op's or a cmpxchg's pair" });
            }
        } else if !is_supported_x64_scalar(ty) && vec_ty.is_none() && mask_ty.is_none() {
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
                | Op::UaddSat
                | Op::SaddSat
                | Op::UsubSat
                | Op::SsubSat
                | Op::UaddOverflow
                | Op::SaddOverflow
                | Op::UsubOverflow
                | Op::SsubOverflow
                | Op::UmulOverflow
                | Op::SmulOverflow
                | Op::Project
                | Op::Cmpxchg
                | Op::Switch
                | Op::Invoke
                | Op::InvokeIndirect
                | Op::Resume
                | Op::TlsAddr
                | Op::Memcpy
                | Op::Memset
                | Op::Memcmp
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
                | Op::Umin
                | Op::Umax
                | Op::Smin
                | Op::Smax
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
                | Op::Fadd
                | Op::Fsub
                | Op::Fmul
                | Op::Fdiv
                | Op::Fma
                | Op::Fmuladd
                | Op::Bitcast
                | Op::SlotAddr
                | Op::SlotLive
                | Op::SlotDead
                | Op::PtrAdd
                | Op::PtrAddr
                | Op::Expose
                | Op::FromExposed
                | Op::PtrWithAddr
                | Op::Load
                | Op::Store
                | Op::Memmove
                | Op::AtomicLoad
                | Op::AtomicStore
                | Op::AtomicRmw
                | Op::Fence
                | Op::DataAddr
                | Op::FuncAddr
                | Op::Jump
                | Op::Br
                | Op::Return
                | Op::Trap
                | Op::Unreachable
                | Op::Splat
                | Op::Extract
                | Op::Shuffle
                | Op::Bitmask
                | Op::ReduceAdd
                | Op::ReduceAnd
                | Op::ReduceOr
                | Op::ReduceXor
                | Op::ReduceUmax
                | Op::ReduceFadd
                | Op::Call
                | Op::CallIndirect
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
        if let Some((vsize, vfp, vw)) = vec_ty {
            let vok = if vw == VecW::W512 {
                !vfp && vsize >= 2
                    && matches!(
                        op,
                        Op::Param | Op::Load | Op::Uninit | Op::Freeze | Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor
                            | Op::Splat
                    )
                    && (op != Op::Splat || extract_const_u64(view, to_idx(at_u32(view.data, inst))) == Some(0))
            } else {
                match op {
                    Op::Param | Op::Load | Op::Splat | Op::Uninit | Op::Freeze => true,
                    // A compare's mask holds each lane all ones or zero, as wide as the compared
                    // vector's lane: sign-extended to an integer vector of that width it is the
                    // same bits.
                    // A vector of the same width: the same register bits.
                    Op::Bitcast => is_x64_vec_ty(ty_at(view.tys, to_idx(at_u32(view.data, inst))), has_avx2, has_avx512)
                        .is_some_and(|(_, _, from)| from == vw),
                    Op::Sext => {
                        let src = to_idx(at_u32(view.data, inst));
                        !vfp && x64_mask_lanes(view, src, has_avx2, has_avx512).is_some_and(|(bits, _)| bits == ty.elem().bits(64))
                    }
                    // Through the red zone: both operands and the result fit its 128 bytes.
                    Op::Shuffle => {
                        let a = view.operands(inst).value();
                        is_x64_vec_ty(ty_at(view.tys, to_idx(a.0)), has_avx2, has_avx512).is_some_and(|(_, _, aw)| aw != VecW::W512)
                    }
                    Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor => !vfp,
                    Op::Mul => !vfp && (vsize == 1 || (has_avx2 && vsize == 2)), // pmullw / vpmulld
                    Op::Smin | Op::Smax | Op::Umin | Op::Umax => !vfp && has_avx2 && vsize <= 2,
                    Op::Fadd | Op::Fsub | Op::Fmul => vfp,
                    Op::Fma => vfp && has_fma,
                    Op::Fmuladd => vfp,
                    Op::Select => {
                        let at = to_idx(at_u32(view.data, inst));
                        is_vec_mask_ty(ty_at(view.tys, to_idx(at_u32(view.extra, at)))).is_some()
                    }
                    Op::TargetIntrinsic if vw == VecW::W128 && has_avx2 => {
                        let at = to_idx(at_u32(view.data, inst));
                        let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
                        let argc = to_idx(at_u32(view.extra, at + 1));
                        (name == b"blaze.neon.tbl16" && argc == 2 && !vfp && vsize == 0)
                            || ((name == b"blaze.neon.sdot" || name == b"blaze.neon.udot")
                                && argc == 3
                                && !vfp
                                && vsize == 2)
                    }
                    _ => false,
                }
            };
            if !vok {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 vector op" });
            }
        }
        if op == Op::TargetIntrinsic {
            let at = to_idx(at_u32(view.data, inst));
            let name = view.intrinsic_name(IntrinsicId(at_u32(view.extra, at)));
            let argc = to_idx(at_u32(view.extra, at + 1));
            let tok = if name == b"llvm.x86.sse2.pause" {
                argc == 0 && ty == Ty::NONE
            } else if name == b"blaze.prefetch.r1" && argc == 1 && ty == Ty::NONE {
                let arg_ty = ty_at(view.tys, to_idx(at_u32(view.extra, at + 2)));
                is_supported_x64_scalar(arg_ty) && is_fp_ty(arg_ty).is_none() && arg_ty != Ty::NONE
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
        if matches!(op, Op::ReduceAdd | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmax | Op::ReduceFadd) {
            let src_v = if op == Op::ReduceFadd {
                to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1))
            } else {
                to_idx(at_u32(view.data, inst))
            };
            let Some((vsize, vfp, vw)) = is_x64_vec_ty(ty_at(view.tys, src_v), has_avx2, has_avx512) else {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce" });
            };
            if (op == Op::ReduceFadd) != vfp || (op == Op::ReduceUmax && vsize != 0) || (vw == VecW::W512 && (vfp || vsize < 2)) {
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
        if matches!(op, Op::Memmove | Op::Memcpy | Op::Memset | Op::Memcmp) && flags.contains(Flags::VOLATILE) {
            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "volatile x86-64 bulk memory operation" });
        }
        if matches!(op, Op::AtomicRmw) {
            let at = to_idx(at_u32(view.data, inst));
            if AtomicRmw::from_word(at_u32(view.extra, at)).is_none() || is_fp_ty(ty).is_some() || mem_bytes_of(ty).is_none() {
                return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 atomic_rmw of other than an integer or pointer" });
            }
        }
        if matches!(op, Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect | Op::Invoke | Op::InvokeIndirect) {
            let at = to_idx(at_u32(view.data, inst));
            let sig_id = SigId(at_u32(view.extra, at + 1));
            check_x64_sig(view, sig_id, Some(u32_of(inst)))?;
            if matches!(op, Op::TailCall | Op::TailCallIndirect) {
                let sig = view.sig(sig_id);
                let func_sig = view.sig(SigId(view.head.sig));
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
            x64::load_disp(buf, 8, d, RSP, spill_off(spill_base, s));
        }
        (X64Loc::GprSpill(d), X64Loc::Gpr(s)) => {
            x64::store_disp(buf, 8, s, RSP, spill_off(spill_base, d));
        }
        (X64Loc::GprSpill(d), X64Loc::GprSpill(s)) => {
            x64::load_disp(buf, 8, R11, RSP, spill_off(spill_base, s));
            x64::store_disp(buf, 8, R11, RSP, spill_off(spill_base, d));
        }
        _ => {}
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
                X64Loc::GprSpill(s) => x64::load_disp(buf, 8, R10, RSP, spill_off(spill_base, s)),
                _ => {}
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
            x64::load_fp_disp(buf, true, d, RSP, spill_off(spill_base, s));
        }
        (X64Loc::XmmSpill(d), X64Loc::Xmm(s)) => {
            x64::store_fp_disp(buf, true, s, RSP, spill_off(spill_base, d));
        }
        (X64Loc::XmmSpill(d), X64Loc::XmmSpill(s)) => {
            x64::load_fp_disp(buf, true, XMM15, RSP, spill_off(spill_base, s));
            x64::store_fp_disp(buf, true, XMM15, RSP, spill_off(spill_base, d));
        }
        (X64Loc::Xmm(d), X64Loc::VecSpill(s)) => {
            x64::movdqu_load(buf, d, RSP, spill_off(spill_base, s));
        }
        (X64Loc::VecSpill(d), X64Loc::Xmm(s)) => {
            x64::movdqu_store(buf, s, RSP, spill_off(spill_base, d));
        }
        (X64Loc::VecSpill(d), X64Loc::VecSpill(s)) => {
            x64::movdqu_load(buf, XMM15, RSP, spill_off(spill_base, s));
            x64::movdqu_store(buf, XMM15, RSP, spill_off(spill_base, d));
        }
        (X64Loc::Xmm(d), X64Loc::Vec256Spill(s)) => {
            x64::vmovdqu_load(buf, true, d, RSP, spill_off(spill_base, s));
        }
        (X64Loc::Vec256Spill(d), X64Loc::Xmm(s)) => {
            x64::vmovdqu_store(buf, true, s, RSP, spill_off(spill_base, d));
        }
        (X64Loc::Vec256Spill(d), X64Loc::Vec256Spill(s)) => {
            x64::vmovdqu_load(buf, true, XMM15, RSP, spill_off(spill_base, s));
            x64::vmovdqu_store(buf, true, XMM15, RSP, spill_off(spill_base, d));
        }
        (X64Loc::Xmm(d), X64Loc::Vec512Spill(s)) => {
            x64::avx512_vmovdqu64_load(buf, d, RSP, spill_off(spill_base, s));
        }
        (X64Loc::Vec512Spill(d), X64Loc::Xmm(s)) => {
            x64::avx512_vmovdqu64_store(buf, s, RSP, spill_off(spill_base, d));
        }
        (X64Loc::Vec512Spill(d), X64Loc::Vec512Spill(s)) => {
            x64::avx512_vmovdqu64_load(buf, XMM15, RSP, spill_off(spill_base, s));
            x64::avx512_vmovdqu64_store(buf, XMM15, RSP, spill_off(spill_base, d));
        }
        _ => {}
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
                X64Loc::XmmSpill(s) => x64::load_fp_disp(buf, true, XMM14, RSP, spill_off(spill_base, s)),
                X64Loc::VecSpill(s) => x64::movdqu_load(buf, XMM14, RSP, spill_off(spill_base, s)),
                X64Loc::Vec256Spill(s) => x64::vmovdqu_load(buf, true, XMM14, RSP, spill_off(spill_base, s)),
                X64Loc::Vec512Spill(s) => x64::avx512_vmovdqu64_load(buf, XMM14, RSP, spill_off(spill_base, s)),
                _ => {}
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
struct X64EmitCtx<'b, 'a> {
    view: View<'b>,
    names: &'b dyn Names,
    call_mode: CallMode,
    has_bmi2: bool,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
    has_ymm: bool,
    needs_frame: bool,
    /// The function has a landing block: every call gets an unwind row.
    has_landing: bool,
    frame_bytes: i32,
    spill_base: i32,
    saved_cs: &'b [XReg],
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
            if self.frame_bytes > 0 {
                x64::alu_ri(buf, true, 0, RSP, self.frame_bytes); // add rsp, frame_bytes
            }
            for &r in self.saved_cs.iter().rev() {
                x64::pop_r64(buf, r);
            }
            x64::pop_r64(buf, RBP);
        }
    }

    fn load_gpr(&self, buf: &mut Vec<u8, Alloc<'a>>, v: u32, scratch: XReg) -> Result<XReg, TierError> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::Gpr(r) => Ok(r),
            X64Loc::GprSpill(s) => {
                x64::load_disp(buf, 8, scratch, RSP, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::None => {
                let cval = at_opt(self.const_u64, to_idx(v)).ok_or(TierError::Refused {
                    tier: TIER,
                    inst: Some(v),
                    what: "unallocated x64 GPR",
                })?;
                x64::mov_imm64(buf, scratch, cval);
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
            x64::lea_base_disp(buf, true, dst, RSP, at_i32(self.slot_at, to_idx(at_u32(self.view.data, vi))));
            return Ok(());
        }
        Err(TierError::Refused { tier: TIER, inst: Some(v), what: "x86-64 argument with no location that is neither a constant nor a slot address" })
    }

    fn load_xmm(&self, buf: &mut Vec<u8, Alloc<'a>>, v: u32, double: bool, scratch: XReg) -> Result<XReg, TierError> {
        match at_loc(self.loc_of, to_idx(v)) {
            X64Loc::Xmm(r) => Ok(r),
            X64Loc::XmmSpill(s) => {
                x64::load_fp_disp(buf, double, scratch, RSP, spill_off(self.spill_base, s));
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
                x64::movdqu_load(buf, scratch, RSP, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::Vec256Spill(s) => {
                x64::vmovdqu_load(buf, true, scratch, RSP, spill_off(self.spill_base, s));
                Ok(scratch)
            }
            X64Loc::Vec512Spill(s) => {
                x64::avx512_vmovdqu64_load(buf, scratch, RSP, spill_off(self.spill_base, s));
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
                VecW::W512 => x64::avx512_vmovdqu64_store(buf, r, RSP, spill_off(self.spill_base, s)),
                VecW::W256 => x64::vmovdqu_store(buf, true, r, RSP, spill_off(self.spill_base, s)),
                VecW::W128 => x64::movdqu_store(buf, r, RSP, spill_off(self.spill_base, s)),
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
                X64Loc::PairSpill(_) => {
                    return Err(TierError::Refused { tier: TIER, inst: Some(sv), what: "x86-64 block parameter of a compound type" });
                }
                X64Loc::None => {}
            }
        }
        emit_parallel_x64_gpr(buf, gpr_m, self.spill_base);
        emit_parallel_x64_xmm(buf, xmm_m, self.spill_base, self.has_ymm);
        for &(dst, val) in cw.iter() {
            match dst {
                X64Loc::Gpr(r) => x64::mov_imm64(buf, r, val),
                X64Loc::GprSpill(s) => {
                    x64::mov_imm64(buf, R10, val);
                    x64::store_disp(buf, 8, R10, RSP, spill_off(self.spill_base, s));
                }
                _ => {}
            }
        }
        Ok(())
    }
}

/// Emits native System V AMD64 machine code for verified, optimized `view`.
pub(crate) fn emit_opt_x64<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    features: u64,
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    let has_bmi2 = features & blaze_tier::Machine::BMI2 != 0;
    let has_fma = features & blaze_tier::Machine::FMA != 0;
    let has_avx2 = features & blaze_tier::Machine::AVX2 != 0;
    let has_avx512 = features & blaze_tier::Machine::AVX512 != 0;
    check_x64_subset(&view, has_fma, has_avx2, has_avx512)?;

    // Canonicalize into dominator-respecting RPO order before linear-interval register allocation.
    let rpo_owned = blaze_lir::coldsplit::reorder_blocks_rpo(view, alloc).ok().flatten();
    let view = rpo_owned.as_ref().map_or(view, |r| r.func.view());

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
    let tail_calls = detect_tail_calls(&view, call_mode == CallMode::DirectBl, crate::Os::Linux, alloc);
    let block_order = compute_block_layout(&view, alloc).order;

    // 0. Layout: the outgoing stack arguments at `[rsp + 0..)` (the most any call passes past
    //    the registers, stored there so rsp never moves around a call), then the local stack
    //    slots, up to `spill_base`.
    let out_args = (0..view.len())
        .filter(|&i| matches!(view.op(i), Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect))
        .map(|i| x64_stack_args(&view, i))
        .max()
        .unwrap_or(0);
    let mut slot_cursor = (8 * u64_of_usize(out_args)).next_multiple_of(16);
    let mut slot_at: Vec<i32, Alloc<'a>> = Vec::with_capacity_in(view.slots.len(), alloc);
    for slot in view.slots {
        let align = 1u64 << slot.align.min(12);
        slot_cursor = slot_cursor.next_multiple_of(align);
        let Ok(off) = i32::try_from(slot_cursor) else {
            return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
        };
        slot_at.push(off);
        slot_cursor += u64::from(slot.size);
    }
    let Ok(spill_base) = i32::try_from(slot_cursor.next_multiple_of(8)) else {
        return Err(TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame overflow" });
    };

    // 1. Precompute block ownership, use counts, constants, and loop depths (single-slab SoAs).
    with_brand(|brand| -> Result<Emitted<'a>, TierError> {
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
    let mut call_pos: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);
    let mut used_callee = [false; 16];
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
        for b in 0..blocks {
            let b_u32 = u32_of(b);
            for inst in view.block(Block(b_u32)) {
                set_at(inst_block, inst, b_u32);
                regalloc::for_each_use(&view, inst, |v| {
                    let vi = to_idx(v);
                    if vi < len {
                        inc_sat_u32(use_count, vi);
                    }
                });
            }
            let term = view.terminator(Block(b_u32));
            regalloc::for_each_edge(&view, term, |tb, _, _| {
                let tbi = to_idx(tb);
                if tbi <= b {
                    set_at(is_loop_header, tbi, true);
                    for lb in tbi..=b {
                        inc_sat_u32(block_depth, lb);
                    }
                }
            });
        }

        // 2. ISLE-style x86-64 pattern fusion (`lea [a + b*scale]`, SIB `[base + idx*scale]`, `cmp+jcc`, `cmp+cmovcc`).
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
                    let bytes = if is_vec64_ty(access_ty).is_some() {
                        8u8
                    } else if let Some((_, _, vw)) = is_x64_vec_ty(access_ty, has_avx2, has_avx512) {
                        match vw {
                            VecW::W128 => 16u8,
                            VecW::W256 => 32u8,
                            VecW::W512 => 64u8,
                        }
                    } else {
                        mem_bytes_of(access_ty)
                            .ok_or(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x86-64 mem type" })?
                            .0
                    };
                    let pi = to_idx(ptr);
                    let pop = view.op(pi);
                    if pop == Op::SlotAddr {
                        if let Some(total) = at_i32(&slot_at, to_idx(at_u32(view.data, pi))).checked_add(off) {
                            set_at(fusion, inst, X64Fusion::MemRspOff { off: total });
                            inc_u32(slot_folded, pi);
                            continue;
                        }
                    }
                    if at_u32(use_count, pi) == 1 && at_u32(inst_block, pi) == b && !has_flag(inst_flags, pi, X64_SKIP_EMIT) {
                        if pop == Op::PtrAdd || (pop == Op::Add && ty_at(view.tys, pi).bits(64) == 64) {
                            if let X64Fusion::LeaAddScale { a: base, b: idx, scale_log2, imm_inst } = at_fusion(fusion, pi) {
                                if off == 0 && (1u8 << scale_log2) == bytes {
                                    set_at(fusion, inst, X64Fusion::MemSib { base, idx, scale_log2, shift_imm: imm_inst });
                                    set_flag(inst_flags, pi, X64_SKIP_EMIT, true);
                                    continue;
                                }
                            } else if at_fusion(fusion, pi) == X64Fusion::None {
                                let pat = to_idx(at_u32(view.data, pi));
                                let (l, r) = (at_u32(view.extra, pat), at_u32(view.extra, pat + 1));
                                if let Some(cv) = at_opt(const_u64, to_idx(r)).and_then(|v| i32::try_from(v.cast_signed()).ok()) {
                                    if let Some(total) = cv.checked_add(off) {
                                        set_at(fusion, inst, X64Fusion::MemBaseOff { base: l, off: total, imm_inst: r });
                                        set_flag(inst_flags, pi, X64_SKIP_EMIT, true);
                                        continue;
                                    }
                                } else if off == 0 && pop == Op::PtrAdd {
                                    let ri = to_idx(r);
                                    let want_sc = u8_of(bytes.trailing_zeros());
                                    if want_sc > 0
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
                Op::Select if is_x64_vec_ty(ty, has_avx2, has_avx512).is_none() => {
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
                            set_at(fusion, inst, X64Fusion::CmpSelect { cond, a, b: bv, op_ty: ty_at(view.tys, to_idx(a)) });
                            set_flag(inst_flags, cv, X64_SKIP_EMIT, true);
                        }
                    }
                }
                _ => {}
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
                        Op::Memmove => {
                            let at = to_idx(at_u32(view.data, inst));
                            let len_v = to_idx(at_u32(view.extra, at + 2));
                            if at_opt(const_u64, len_v).is_some_and(|n| n <= OPT_X64_MEMMOVE_INLINE_MOST) {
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
            // An overflow op's pair has no location: each `project` of it computes its member
            // from the operands, which live until the last `project` (the skip rule below).
            if is_x64_overflow(view.op(inst)) {
                set_flag(inst_flags, inst, X64_SKIP_EMIT, true);
            }
        }

        // 3. Loop-Weighted, Coalescing Chordal-SSA Register Allocation for System V AMD64!
        for b in 0..blocks {
            let bw = 1u32 << (at_u32(block_depth, b).min(4) * 3);
            for inst in view.block(Block(u32_of(b))) {
                let op = view.op(inst);
                // `tls_addr` calls the thread-local getter: it clobbers what a call does.
                if (matches!(op, Op::Call | Op::CallIndirect) && !at_bool(&tail_calls, inst))
                    || matches!(op, Op::Invoke | Op::InvokeIndirect | Op::Resume | Op::TlsAddr | Op::Asm)
                    || x64_bulk_calls(&view, inst)
                {
                    call_pos.push(inst);
                }
                if let Some(slot) = use_weight.get_mut(inst) {
                    *slot = slot.saturating_add(bw);
                }
                // A `project` of a cmpxchg's flag reads the expected value again.
                if op == Op::Project {
                    let src = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst))));
                    if view.op(src) == Op::Cmpxchg {
                        let e = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, src)) + 1));
                        if inst > at_usize(last_use, e) {
                            set_at(last_use, e, inst);
                        }
                    }
                }
                regalloc::for_each_use(&view, inst, |v| {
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
        for inst in (0..len).rev() {
            if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                let end = at_usize(last_use, inst);
                regalloc::for_each_use(&view, inst, |v| {
                    let vi = to_idx(v);
                    if vi < len && end > at_usize(last_use, vi) {
                        set_at(last_use, vi, end);
                    }
                });
            }
        }
        loop {
            let mut changed = false;
            for b in 0..blocks {
                let term = view.terminator(Block(u32_of(b)));
                regalloc::for_each_edge(&view, term, |tb, _, _| {
                    let tstart = view.block(Block(tb)).start;
                    if tstart <= term {
                        for v in 0..tstart {
                            let lu = at_usize(last_use, v);
                            if has_flag(inst_flags, v, X64_HAS_ANY_USE) && lu >= tstart && lu < term {
                                set_at(last_use, v, term);
                                changed = true;
                            }
                        }
                    }
                });
            }
            if !changed {
                break;
            }
            for inst in (0..len).rev() {
                if has_flag(inst_flags, inst, X64_SKIP_EMIT) {
                    let end = at_usize(last_use, inst);
                    regalloc::for_each_use(&view, inst, |v| {
                        let vi = to_idx(v);
                        if vi < len && end > at_usize(last_use, vi) {
                            set_at(last_use, vi, end);
                        }
                    });
                }
            }
        }

        let (mut g_arg, mut f_arg) = (0usize, 0usize);
        for p in entry_params.start..entry_params.end {
            if is_fp_ty(ty_at(view.tys, p)).is_some() {
                if let Some(&reg) = SYSV_ARG_FP.get(f_arg) {
                    set_at(hint, p, reg);
                    f_arg += 1;
                }
            } else if let Some(&reg) = SYSV_ARG_GPR.get(g_arg) {
                set_at(hint, p, reg);
                g_arg += 1;
            }
        }
        for b in 0..blocks {
            let term = view.terminator(Block(u32_of(b)));
            if matches!(view.op(term), Op::Return | Op::TailCall | Op::TailCallIndirect) {
                let at = to_idx(at_u32(view.data, term));
                let retc = to_idx(at_u32(view.extra, at));
                if retc >= 1 {
                    let rv0 = to_idx(at_u32(view.extra, at + 1));
                    if rv0 < len && at_u8(hint, rv0) == u8::MAX {
                        set_at(hint, rv0, if is_fp_ty(ty_at(view.tys, rv0)).is_some() { 0 } else { RAX });
                    }
                }
                if retc == 2 {
                    let rv1 = to_idx(at_u32(view.extra, at + 2));
                    if rv1 < len && at_u8(hint, rv1) == u8::MAX {
                        set_at(hint, rv1, if is_fp_ty(ty_at(view.tys, rv1)).is_some() { 1 } else { RDX });
                    }
                }
            } else {
                regalloc::for_each_edge(&view, term, |tb, astart, alen| {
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

        let mut active_gpr: Vec<ActiveX64, Alloc<'a>> = Vec::new_in(alloc);
        let mut active_xmm: Vec<ActiveX64, Alloc<'a>> = Vec::new_in(alloc);
        let mut gpr_used = [false; 16];
        let mut xmm_used = [false; 16];
        let mut spill_busy: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);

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
            // A call's two results: two new slots, busy (the busy list is indexed by slot) until
            // the pair's last use.
            if x64_pair_call(&view, inst).is_some() {
                let end = at_usize(last_use, inst);
                set_at(loc_of, inst, X64Loc::PairSpill(num_spills));
                num_spills += 2;
                spill_busy.push(end);
                spill_busy.push(end);
                continue;
            }
            // An `asm!` block's two or more outputs: a slot each.
            if let Some(at) = asm::member_slots(&view, inst, at_usize(last_use, inst), &mut num_spills, &mut spill_busy) {
                set_at(loc_of, inst, at);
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
            let crosses_call = call_pos.iter().any(|&c| c > inst && c < end);
            let weight = at_u32(use_weight, inst);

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
                if crosses_call {
                    // SysV ABI has no callee-saved XMM/YMM/ZMM registers: spill cleanly across calls.
                    set_at(loc_of, inst, spill_loc(&mut spill_busy, &mut num_spills));
                } else {
                    let h = at_u8(hint, inst);
                    let chosen = if h != u8::MAX && !at_bool(&xmm_used, to_idx(h)) && h < 14 {
                        Some(h)
                    } else {
                        CALLER_SAVED_XMM.iter().copied().find(|&r| !at_bool(&xmm_used, to_idx(r)))
                    };
                    if let Some(r) = chosen {
                        set_at(loc_of, inst, X64Loc::Xmm(r));
                        set_at(&mut xmm_used, to_idx(r), true);
                        active_xmm.push(ActiveX64 { end, reg: r, inst, weight });
                    } else {
                        set_at(loc_of, inst, spill_loc(&mut spill_busy, &mut num_spills));
                    }
                }
            } else {
                let is_cs = |r: XReg| matches!(r, RBX | R12 | R13 | R14 | R15);
                let h = at_u8(hint, inst);
                let chosen = if crosses_call {
                    if h != u8::MAX && is_cs(h) && !at_bool(&gpr_used, to_idx(h)) {
                        Some(h)
                    } else {
                        CALLEE_SAVED_X64.iter().copied().find(|&r| !at_bool(&gpr_used, to_idx(r)))
                    }
                } else if h != u8::MAX && !at_bool(&gpr_used, to_idx(h)) && h != RSP && h != RBP && h != R10 && h != R11 {
                    Some(h)
                } else {
                    CALLER_SAVED_X64
                        .iter()
                        .copied()
                        .chain(CALLEE_SAVED_X64.iter().copied())
                        .find(|&r| !at_bool(&gpr_used, to_idx(r)))
                };
                if let Some(r) = chosen {
                    set_at(loc_of, inst, X64Loc::Gpr(r));
                    set_at(&mut gpr_used, to_idx(r), true);
                    if is_cs(r) {
                        set_at(&mut used_callee, to_idx(r), true);
                    }
                    active_gpr.push(ActiveX64 { end, reg: r, inst, weight });
                } else {
                    // Loop-weighted Belady eviction: evict a strictly colder active register!
                    let mut victim_best: Option<(usize, u32, usize)> = None;
                    for (idx, a) in active_gpr.iter().enumerate() {
                        if a.weight >= weight || (crosses_call && !is_cs(a.reg)) {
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
                        if is_cs(victim.reg) {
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

    // 4. Emit System V AMD64 machine bytes!
    let const_u64 = inst_soa.const_u64();
    let fusion = inst_soa.fusion();
    let inst_flags = inst_soa.flags();
    let loc_of = inst_soa.loc_of();
    let (_block_depth, is_loop_header, block_byte_off) = blk_soa.columns_mut();
    let is_loop_header: &[bool] = is_loop_header;
    emit_x64_body(
        view,
        names,
        call_mode,
        has_bmi2,
        has_fma,
        has_avx2,
        has_avx512,
        has_ymm,
        len,
        spill_base,
        num_spills,
        !call_pos.is_empty(),
        &used_callee,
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
        alloc,
    )
    })
}

#[expect(clippy::too_many_arguments, reason = "Phase 4 x86-64 machine-code emission state from Phases 0-3")]
fn emit_x64_body<'a>(
    view: View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    has_bmi2: bool,
    has_fma: bool,
    has_avx2: bool,
    has_avx512: bool,
    has_ymm: bool,
    len: usize,
    spill_base: i32,
    num_spills: u32,
    has_calls: bool,
    used_callee: &[bool],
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
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    let mut code: Vec<u8, Alloc<'a>> = Vec::with_capacity_in(len * 6 + 32, alloc);
    let mut patches: Vec<Rel32Patch, Alloc<'a>> = Vec::new_in(alloc);
    let mut out = Emitted::new_in(alloc);

    let mut saved_cs: Vec<XReg, Alloc<'a>> = Vec::with_capacity_in(5, alloc);
    for &r in CALLEE_SAVED_X64 {
        if at_bool(used_callee, to_idx(r)) {
            saved_cs.push(r);
        }
    }
    let raw_frame = u64::try_from(spill_base).unwrap_or(0) + u64::from(num_spills) * 8;
    // A function with stack parameters reads them by rbp: it has the frame.
    let (mut g, mut f) = (0usize, 0usize);
    for p in entry_params.start..entry_params.end {
        if is_fp_ty(ty_at(view.tys, p)).is_some() { f += 1 } else { g += 1 }
    }
    let stack_params = g > SYSV_ARG_GPR.len() || f > SYSV_ARG_FP.len();
    let needs_frame = has_calls || !saved_cs.is_empty() || raw_frame > 0 || stack_params;
    // SysV ABI: on entry `rsp % 16 == 8`; `push rbp` makes `rsp % 16 == 0`; ensure total pushes + frame_bytes % 16 == 0!
    let cs_odd = saved_cs.len() % 2 == 1;
    let frame_bytes: i32 = if raw_frame == 0 && !cs_odd {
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

    if needs_frame {
        x64::push_r64(&mut code, RBP);
        x64::mov_rr(&mut code, true, RBP, RSP);
        for &r in saved_cs.iter() {
            x64::push_r64(&mut code, r);
        }
        if frame_bytes > 0 {
            x64::alu_ri(&mut code, true, 5, RSP, frame_bytes); // sub rsp, frame_bytes
        }
    }

    let ctx = X64EmitCtx {
        view,
        names,
        call_mode,
        has_bmi2,
        has_fma,
        has_avx2,
        has_avx512,
        has_ymm,
        needs_frame,
        has_landing: (0..view.blocks()).any(|b| view.block_kind(Block(u32_of(b))).is_landing()),
        frame_bytes,
        spill_base,
        saved_cs: &saved_cs,
        slot_at,
        tail_calls,
        const_u64,
        fusion,
        loc_of,
        alloc,
    };

    // Marshal SysV entry arguments into allocated regs/spills.
    let mut gpr_moves: Vec<(X64Loc, X64Loc), Alloc<'a>> = Vec::with_capacity_in(16, alloc);
    let mut xmm_moves: Vec<(X64Loc, X64Loc), Alloc<'a>> = Vec::with_capacity_in(16, alloc);
    let mut const_writes: Vec<(X64Loc, u64), Alloc<'a>> = Vec::with_capacity_in(8, alloc);
    {
        let (mut gi, mut fi) = (0usize, 0usize);
        for p in entry_params.start..entry_params.end {
            let ty = ty_at(view.tys, p);
            let dst = at_loc(loc_of, p);
            if is_fp_ty(ty).is_some() {
                if let Some(&reg) = SYSV_ARG_FP.get(fi) {
                    let src = X64Loc::Xmm(reg);
                    fi += 1;
                    if dst != X64Loc::None {
                        xmm_moves.push((dst, src));
                    }
                }
            } else if let Some(&reg) = SYSV_ARG_GPR.get(gi) {
                let src = X64Loc::Gpr(reg);
                gi += 1;
                if dst != X64Loc::None {
                    gpr_moves.push((dst, src));
                }
            }
        }
        emit_parallel_x64_gpr(&mut code, &mut gpr_moves, spill_base);
        emit_parallel_x64_xmm(&mut code, &mut xmm_moves, spill_base, has_ymm);
        // Past the registers, a parameter is in the caller's 8-byte slot at `[rbp + 16 + 8k]`
        // (above the return address and the saved rbp; such a function always has the frame).
        let (mut gi, mut fi, mut sk) = (0usize, 0usize, 0i32);
        for p in entry_params.start..entry_params.end {
            let fp = is_fp_ty(ty_at(view.tys, p));
            let in_reg = match fp {
                Some(_) => {
                    fi += 1;
                    fi <= SYSV_ARG_FP.len()
                }
                None => {
                    gi += 1;
                    gi <= SYSV_ARG_GPR.len()
                }
            };
            if in_reg {
                continue;
            }
            let from = 16 + 8 * sk;
            sk += 1;
            match (at_loc(loc_of, p), fp) {
                (X64Loc::Gpr(r), None) => x64::load_disp(&mut code, 8, r, RBP, from),
                (X64Loc::GprSpill(s), None) => {
                    x64::load_disp(&mut code, 8, R10, RBP, from);
                    x64::store_disp(&mut code, 8, R10, RSP, spill_off(spill_base, s));
                }
                (X64Loc::Xmm(r), Some(double)) => x64::load_fp_disp(&mut code, double, r, RBP, from),
                (X64Loc::XmmSpill(s), Some(double)) => {
                    x64::load_fp_disp(&mut code, double, XMM14, RBP, from);
                    x64::store_fp_disp(&mut code, double, XMM14, RSP, spill_off(spill_base, s));
                }
                (X64Loc::None, _) => {}
                _ => return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(p)), what: "x86-64 stack parameter location" }),
            }
        }
        for p in entry_params {
            let ty = ty_at(view.tys, p);
            if is_fp_ty(ty).is_some() || ty.bits(64) >= 64 {
                continue;
            }
            match at_loc(loc_of, p) {
                X64Loc::Gpr(r) => X64EmitCtx::narrow_x64(&mut code, r, ty.bits(64)),
                X64Loc::GprSpill(s) => {
                    x64::load_disp(&mut code, 8, R10, RSP, spill_off(spill_base, s));
                    X64EmitCtx::narrow_x64(&mut code, R10, ty.bits(64));
                    x64::store_disp(&mut code, 8, R10, RSP, spill_off(spill_base, s));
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
                    X64Loc::GprSpill(s) => x64::store_disp(&mut code, 8, RAX, RSP, spill_off(spill_base, s)),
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
            if asm::emit(&ctx, &mut code, inst)? {
                inst += 1;
                continue;
            }
            let op = view.op(inst);
            let ty = ty_at(view.tys, inst);
            let fp_ty = is_fp_ty(ty);
            let vec_ty = is_x64_vec_ty(ty, has_avx2, has_avx512);
            let mask_ty = is_vec_mask_ty(ty);
            let bits = if ty == Ty::NONE || fp_ty.is_some() || vec_ty.is_some() || mask_ty.is_some() { 0 } else { ty.bits(64) };
            let loc = at_loc(loc_of, inst);
            let has_side_effect = op.is_terminator()
                || matches!(
                    op,
                    Op::Call
                        | Op::CallIndirect
                        | Op::TargetIntrinsic
                        | Op::Load
                        | Op::Store
                        | Op::Memmove
                        | Op::Memcpy
                        | Op::Memset
                        | Op::AtomicLoad
                        | Op::AtomicStore
                        | Op::AtomicRmw
                        | Op::Cmpxchg
                        | Op::Fence
                        | Op::Trap
                        | Op::Udiv
                        | Op::Sdiv
                        | Op::Urem
                        | Op::Srem
                );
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
            let (next_code, alu_handled) = emit_x64_alu_mem_inst(&ctx, code, &mut out, inst, op, fp_ty, bits)?;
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

    // 5. Patch all intra-function rel32 jump displacements.
    for p in &patches {
        let target_off = at_usize(block_byte_off, to_idx(p.target_block));
        patch_rel32(&mut code, p.disp_at, target_off);
    }

    // 6. The frame word (blaze-code unwind.rs `X64Frame`): every framed function can be
    //    unwound through. A frameless one makes no call, so no unwind passes through it.
    if needs_frame {
        let saved = CALLEE_SAVED_X64
            .iter()
            .enumerate()
            .filter(|(_, r)| saved_cs.contains(r))
            .fold(0u8, |m, (k, _)| m | (1 << k));
        out.frame = blaze_code::unwind::X64Frame { saved }.word().map_err(|_| TierError::Refused { tier: TIER, inst: None, what: "x86-64 frame word" })?;
    }
    // 7. Each landing row's block number becomes its block's offset; the rows are the pads.
    for row in out.unwind.iter_mut() {
        if row.action != blaze_code::unwind::Action::Continue {
            row.landing = u32_of(at_usize(block_byte_off, to_idx(row.landing)));
        }
    }
    for i in 0..out.unwind.len() {
        let pad = out.unwind[i].pad();
        out.pads.push(pad);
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
                let (bits, vw) = x64_mask_lanes(&view, to_idx(src), has_avx2, has_avx512)
                    .ok_or(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "an x86-64 bitmask of other than a compare's mask" })?;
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
                    x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                let n = (in_bytes / lane) as u32;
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
                        true => a_off + k as i32 * lane,
                        false if k < 2 * n => b_off + (k - n) as i32 * lane,
                        false => return Err(refuse("an x86-64 shuffle lane past both operands")),
                    };
                    x64::load_disp(&mut code, lane as u8, R11, RSP, src);
                    x64::store_disp(&mut code, lane as u8, R11, RSP, out_off + i * lane);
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
                    // `sext` of a compare's mask, `bitcast` of a vector as wide: the same bits
                    // (`check_x64_subset`).
                    Op::Freeze | Op::Sext | Op::Bitcast => {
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
                    Op::Fadd | Op::Fsub | Op::Fmul | Op::Fma | Op::Fmuladd => {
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
                                x64::fma3_vfmadd231_mem_w(&mut code, l256, double, true, vd, va, RSP, spill_off(spill_base, sb));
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
                        x64::store_fp_disp(&mut code, double, vd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                return Ok((code, true));
            }
            if matches!(op, Op::ReduceAdd | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmax | Op::ReduceFadd) {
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
                        x64::store_fp_disp(&mut code, double, vd, RSP, spill_off(spill_base, s));
                    }
                } else {
                    let vec_v = at_u32(view.data, inst);
                    let (vsize, _, vw) = is_x64_vec_ty(ty_at(view.tys, to_idx(vec_v)), has_avx2, has_avx512).ok_or(
                        TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "non-vector x86-64 reduce" },
                    )?;
                    let (rd, sp) = dst_gpr(inst)?;
                    let vs = load_vec(&mut code, vec_v, XMM14)?;
                    let opc = match op {
                        Op::ReduceAdd => match vsize {
                            0 => 0xfc,
                            1 => 0xfd,
                            2 => 0xfe,
                            _ => 0xd4,
                        },
                        Op::ReduceXor => 0xef,
                        Op::ReduceOr => 0xeb,
                        Op::ReduceAnd => 0xdb,
                        Op::ReduceUmax => 0xde,
                        _ => {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x86-64 reduce op",
                            });
                        }
                    };
                    match vw {
                        VecW::W512 => {
                            // 512b -> 256b -> 128b horizontal AVX-512 reduction!
                            x64::avx512_vextracti64x4(&mut code, XMM15, vs, 1);
                            x64::avx_vec_int_bin_w(&mut code, true, opc, XMM14, vs, XMM15);
                            x64::avx2_vextracti128(&mut code, XMM15, XMM14, 1);
                            x64::avx_vec_int_bin_w(&mut code, false, opc, XMM14, XMM14, XMM15);
                        }
                        VecW::W256 => {
                            x64::avx2_vextracti128(&mut code, XMM15, vs, 1);
                            x64::avx_vec_int_bin_w(&mut code, false, opc, XMM14, vs, XMM15);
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
                        x64::vec_int_bin(&mut code, opc, XMM14, XMM15);
                        step >>= 1;
                    }
                    x64::mov_xmm_to_gpr(&mut code, vsize == 3, rd, XMM14);
                    if vsize < 2 {
                        narrow_x64(&mut code, rd, 8 << vsize);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                return Ok((code, true));
            }
        }
    }
    Ok((code, false))
}

#[expect(clippy::too_many_arguments, reason = "ALU/memory opcode emission in Phase 4")]
fn emit_x64_alu_mem_inst<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    mut code: Vec<u8, Alloc<'a>>,
    out: &mut Emitted<'a>,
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
                            x64::store_fp_disp(&mut code, true, vd, RSP, spill_off(spill_base, s));
                        }
                    } else {
                        let (rd, sp) = dst_gpr(inst)?;
                        x64::mov_imm64(&mut code, rd, 0);
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                        }
                    }
                }
                Op::Iconst | Op::IconstWide => {
                    let (rd, sp) = dst_gpr(inst)?;
                    x64::mov_imm64(&mut code, rd, at_opt(const_u64, inst).unwrap_or(0));
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Fconst => {
                    let (vd, sp) = dst_xmm(inst)?;
                    x64::mov_imm64(&mut code, R10, u64::from(at_u32(view.data, inst)));
                    x64::mov_gpr_to_xmm(&mut code, false, vd, R10);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, false, vd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::FconstWide => {
                    let (vd, sp) = dst_xmm(inst)?;
                    let at = to_idx(at_u32(view.data, inst));
                    let fb = u64::from(at_u32(view.extra, at)) | (u64::from(at_u32(view.extra, at + 1)) << 32);
                    x64::mov_imm64(&mut code, R10, fb);
                    x64::mov_gpr_to_xmm(&mut code, true, vd, R10);
                    if let Some(s) = sp {
                        x64::store_fp_disp(&mut code, true, vd, RSP, spill_off(spill_base, s));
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
                            x64::store_fp_disp(&mut code, double, vd, RSP, spill_off(spill_base, s));
                        }
                    } else {
                        let (rd, sp) = dst_gpr(inst)?;
                        let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                        if rd != rs {
                            x64::mov_rr(&mut code, true, rd, rs);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::SlotAddr => {
                    let (rd, sp) = dst_gpr(inst)?;
                    x64::lea_base_disp(&mut code, true, rd, RSP, at_i32(&slot_at, to_idx(at_u32(view.data, inst))));
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                            x64::store_fp_disp(&mut code, double, dst, RSP, spill_off(spill_base, s));
                        } else {
                            x64::store_disp(&mut code, 8, dst, RSP, spill_off(spill_base, s));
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
                Op::Memmove if !x64_bulk_calls(&view, inst) => {
                    // Overlap-safe inline `memmove` for constant `len <= 32 B`: load ALL source bytes
                    // first (into `XMM14`/`XMM15` or `R11`), then store ALL bytes to `dst` second!
                    let at = to_idx(at_u32(view.data, inst));
                    let dst_v = at_u32(view.extra, at);
                    let src_v = at_u32(view.extra, at + 1);
                    let len_v = at_u32(view.extra, at + 2);
                    let orig_len = to_idx(
                        at_opt(const_u64, to_idx(len_v))
                            .filter(|&n| n <= OPT_X64_MEMMOVE_INLINE_MOST)
                            .ok_or(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "non-inline x86-64 memmove",
                            })?,
                    );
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                    let (bytes, _) = mem_bytes_of(ty).ok_or(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 atomic_rmw width" })?;
                    let bits = u32::from(bytes) * 8;
                    // The pointer in r11 and the operand in r10 before anything moves rsp.
                    let rp = load_gpr(&mut code, at_u32(view.extra, at + 1), R11)?;
                    if rp != R11 {
                        x64::mov_rr(&mut code, true, R11, rp);
                    }
                    let rv = load_gpr(&mut code, at_u32(view.extra, at + 2), R10)?;
                    if rv != R10 {
                        x64::mov_rr(&mut code, true, R10, rv);
                    }
                    let (rd, sp) = dst_gpr(inst)?;
                    match kind {
                        AtomicRmw::Add | AtomicRmw::Sub | AtomicRmw::Xchg => {
                            if kind == AtomicRmw::Sub {
                                x64::neg_r(&mut code, true, R10);
                            }
                            if kind == AtomicRmw::Xchg {
                                x64::xchg(&mut code, bytes, R11, R10);
                            } else {
                                x64::lock_xadd(&mut code, bytes, R11, R10);
                            }
                        }
                        _ => {
                            // A `lock cmpxchg` loop: rax holds the value seen, rcx the one made
                            // from it; both kept around the loop.
                            let signed = matches!(kind, AtomicRmw::Max | AtomicRmw::Min);
                            x64::push_r64(&mut code, RAX);
                            x64::push_r64(&mut code, RCX);
                            if signed && bits < 64 {
                                X64EmitCtx::extend_x64(&mut code, R10, R10, bits, true);
                            }
                            x64::load_disp(&mut code, bytes, RAX, R11, 0);
                            let top = code.len();
                            x64::mov_rr(&mut code, true, RCX, RAX);
                            if signed && bits < 64 {
                                X64EmitCtx::extend_x64(&mut code, RCX, RCX, bits, true);
                            }
                            match kind {
                                AtomicRmw::And => x64::alu_rr(&mut code, true, 0x21, RCX, R10),
                                AtomicRmw::Or => x64::alu_rr(&mut code, true, 0x09, RCX, R10),
                                AtomicRmw::Xor => x64::alu_rr(&mut code, true, 0x31, RCX, R10),
                                AtomicRmw::Nand => {
                                    x64::alu_rr(&mut code, true, 0x21, RCX, R10);
                                    x64::not_r(&mut code, true, RCX);
                                }
                                _ => {
                                    // rcx = the operand when it wins the comparison.
                                    let cc = match kind {
                                        AtomicRmw::Max => Cc::L,
                                        AtomicRmw::Min => Cc::G,
                                        AtomicRmw::Umax => Cc::B,
                                        _ => Cc::A,
                                    };
                                    x64::alu_rr(&mut code, true, 0x39, RCX, R10);
                                    x64::cmovcc(&mut code, true, cc, RCX, R10);
                                }
                            }
                            x64::lock_cmpxchg(&mut code, bytes, R11, RCX);
                            let back = x64::jcc_rel32(&mut code, Cc::Ne);
                            patch_rel32(&mut code, back, top);
                            x64::mov_rr(&mut code, true, R10, RAX);
                            x64::pop_r64(&mut code, RCX);
                            x64::pop_r64(&mut code, RAX);
                        }
                    }
                    narrow_x64(&mut code, R10, bits);
                    if rd != R10 {
                        x64::mov_rr(&mut code, true, rd, R10);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Cmpxchg => {
                    // The pair's location holds the old value; `project` 1 compares it with the
                    // expected one (kept live until then: `emit_x64_body`'s liveness).
                    let at = to_idx(at_u32(view.data, inst));
                    let (ptr, expected, new) = (at_u32(view.extra, at), at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
                    let (bytes, _) = mem_bytes_of(ty_at(view.tys, to_idx(expected)))
                        .ok_or(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 cmpxchg width" })?;
                    let rp = load_gpr(&mut code, ptr, R11)?;
                    if rp != R11 {
                        x64::mov_rr(&mut code, true, R11, rp);
                    }
                    let rn = load_gpr(&mut code, new, R10)?;
                    if rn != R10 {
                        x64::mov_rr(&mut code, true, R10, rn);
                    }
                    x64::push_r64(&mut code, RAX);
                    // `expected` into rax; a spilled one is 8 bytes further from rsp now.
                    match at_loc(loc_of, to_idx(expected)) {
                        X64Loc::Gpr(r) => {
                            if r != RAX {
                                x64::mov_rr(&mut code, true, RAX, r);
                            }
                        }
                        X64Loc::GprSpill(s) => x64::load_disp(&mut code, 8, RAX, RSP, spill_off(spill_base, s) + 8),
                        X64Loc::None => ctx.remat_gpr(&mut code, expected, RAX)?,
                        _ => return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 cmpxchg expected value location" }),
                    }
                    x64::lock_cmpxchg(&mut code, bytes, R11, R10);
                    x64::mov_rr(&mut code, true, R10, RAX);
                    x64::pop_r64(&mut code, RAX);
                    narrow_x64(&mut code, R10, u32::from(bytes) * 8);
                    let (rd, sp) = dst_gpr(inst)?;
                    if rd != R10 {
                        x64::mov_rr(&mut code, true, rd, R10);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Fence => {
                    if !Flags(at_u8(view.flags, inst)).contains(Flags::SINGLE_THREAD)
                        && Flags(at_u8(view.flags, inst)).ordering() == Some(Ordering::SeqCst)
                    {
                        x64::mfence(&mut code);
                    }
                }
                Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (a, b) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
                    let signed = matches!(op, Op::SaddSat | Op::SsubSat);
                    let is_add = matches!(op, Op::UaddSat | Op::SaddSat);
                    let (rd, sp) = dst_gpr(inst)?;
                    let ra = load_gpr(&mut code, a, R10)?;
                    X64EmitCtx::extend_x64(&mut code, R10, ra, bits, signed);
                    let rb = load_gpr(&mut code, b, R11)?;
                    X64EmitCtx::extend_x64(&mut code, R11, rb, bits, signed);
                    if bits < 64 {
                        // Exact in 64 bits, then clamped to the type's range.
                        x64::alu_rr(&mut code, true, if is_add { 0x01 } else { 0x29 }, R10, R11);
                        // The exact result is a signed 64-bit value either way (an unsigned
                        // difference below 0 is negative), so both bounds compare signed.
                        let m = (1u64 << bits) - 1;
                        let (lo, hi) = if signed { ((!(m >> 1)), m >> 1) } else { (0, m) };
                        x64::mov_imm64(&mut code, R11, hi);
                        x64::alu_rr(&mut code, true, 0x39, R10, R11);
                        x64::cmovcc(&mut code, true, Cc::G, R10, R11);
                        x64::mov_imm64(&mut code, R11, lo);
                        x64::alu_rr(&mut code, true, 0x39, R10, R11);
                        x64::cmovcc(&mut code, true, Cc::L, R10, R11);
                        narrow_x64(&mut code, R10, bits);
                    } else if !signed {
                        // `sbb r11, r11`: all ones on a carry (add) or a borrow (sub), else 0.
                        x64::alu_rr(&mut code, true, if is_add { 0x01 } else { 0x29 }, R10, R11);
                        x64::alu_rr(&mut code, true, 0x19, R11, R11);
                        if is_add {
                            x64::alu_rr(&mut code, true, 0x09, R10, R11);
                        } else {
                            x64::not_r(&mut code, true, R11);
                            x64::alu_rr(&mut code, true, 0x21, R10, R11);
                        }
                    } else {
                        // On overflow the result saturates toward b's sign (add) or against it
                        // (sub): `(b >> 63) ^ MAX`, or its complement's.
                        x64::alu_rr(&mut code, true, if is_add { 0x01 } else { 0x29 }, R10, R11);
                        let skip = x64::jcc_rel32(&mut code, Cc::No);
                        x64::mov_rr(&mut code, true, R10, R11);
                        x64::shift_ri(&mut code, true, 7, R10, 63);
                        if !is_add {
                            x64::not_r(&mut code, true, R10);
                        }
                        x64::mov_imm64(&mut code, R11, i64::MAX.cast_unsigned());
                        x64::alu_rr(&mut code, true, 0x31, R10, R11);
                        let here = code.len();
                        patch_rel32(&mut code, skip, here);
                    }
                    if rd != R10 {
                        x64::mov_rr(&mut code, true, rd, R10);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Project => {
                    // A member of an overflow op's pair, computed here from its operands
                    // (`is_x64_overflow`: the op itself is never emitted). Member 0 is the
                    // wrapped result; member 1 whether it overflowed.
                    let at = to_idx(at_u32(view.data, inst));
                    let src = to_idx(at_u32(view.extra, at));
                    let want_flag = at_u32(view.extra, at + 1) == 1;
                    let sop = view.op(src);
                    if let (X64Loc::PairSpill(s), Some(members)) = (at_loc(loc_of, src), x64_pair_call(&view, src)) {
                        // A call's result member: its slot.
                        let k = usize::from(want_flag);
                        let at = spill_off(spill_base, s + u32_of(k));
                        if let Some(double) = is_fp_ty(members[k]) {
                            let (vd, sp) = dst_xmm(inst)?;
                            x64::load_fp_disp(&mut code, double, vd, RSP, at);
                            if let Some(sl) = sp {
                                x64::store_fp_disp(&mut code, double, vd, RSP, spill_off(spill_base, sl));
                            }
                        } else {
                            let (rd, sp) = dst_gpr(inst)?;
                            x64::load_disp(&mut code, 8, rd, RSP, at);
                            // System V leaves a narrow result's upper bits unspecified.
                            narrow_x64(&mut code, rd, members[k].bits(64));
                            if let Some(sl) = sp {
                                x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, sl));
                            }
                        }
                        return Ok((code, true));
                    }
                    if sop == Op::Cmpxchg {
                        // Member 0 is the old value (the pair's location); member 1 whether it
                        // was the expected one.
                        let expected = at_u32(view.extra, to_idx(at_u32(view.data, src)) + 1);
                        let (rd, sp) = dst_gpr(inst)?;
                        let old = load_gpr(&mut code, u32_of(src), R10)?;
                        if want_flag {
                            let re = load_gpr(&mut code, expected, R11)?;
                            x64::alu_rr(&mut code, true, 0x39, old, re);
                            x64::setcc_zext(&mut code, Cc::E, rd);
                        } else if rd != old {
                            x64::mov_rr(&mut code, true, rd, old);
                        }
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                        }
                        return Ok((code, true));
                    }
                    let sat = to_idx(at_u32(view.data, src));
                    let (a, b) = (at_u32(view.extra, sat), at_u32(view.extra, sat + 1));
                    let obits = ty_at(view.tys, to_idx(a)).bits(64);
                    let signed = matches!(sop, Op::SaddOverflow | Op::SsubOverflow | Op::SmulOverflow);
                    let (rd, sp) = dst_gpr(inst)?;
                    let ra = load_gpr(&mut code, a, R10)?;
                    if obits < 64 {
                        // Both operands extended to 64 bits, the op done there (a product of two
                        // 32-bit values fits), then overflow is the result differing from itself
                        // narrowed and extended back.
                        X64EmitCtx::extend_x64(&mut code, R10, ra, obits, signed);
                        let rb = load_gpr(&mut code, b, R11)?;
                        X64EmitCtx::extend_x64(&mut code, R11, rb, obits, signed);
                        match sop {
                            Op::UaddOverflow | Op::SaddOverflow => x64::alu_rr(&mut code, true, 0x01, R10, R11),
                            Op::UsubOverflow | Op::SsubOverflow => x64::alu_rr(&mut code, true, 0x29, R10, R11),
                            _ => x64::imul_rr(&mut code, true, R10, R11),
                        }
                        if want_flag {
                            X64EmitCtx::extend_x64(&mut code, R11, R10, obits, signed);
                            x64::alu_rr(&mut code, true, 0x39, R10, R11);
                            x64::setcc_zext(&mut code, Cc::Ne, R10);
                        } else {
                            narrow_x64(&mut code, R10, obits);
                        }
                    } else {
                        if ra != R10 {
                            x64::mov_rr(&mut code, true, R10, ra);
                        }
                        let rb = load_gpr(&mut code, b, R11)?;
                        if rb != R11 {
                            x64::mov_rr(&mut code, true, R11, rb);
                        }
                        let cc = match sop {
                            Op::UaddOverflow => {
                                x64::alu_rr(&mut code, true, 0x01, R10, R11);
                                Cc::B
                            }
                            Op::UsubOverflow => {
                                x64::alu_rr(&mut code, true, 0x29, R10, R11);
                                Cc::B
                            }
                            Op::SaddOverflow => {
                                x64::alu_rr(&mut code, true, 0x01, R10, R11);
                                Cc::O
                            }
                            Op::SsubOverflow => {
                                x64::alu_rr(&mut code, true, 0x29, R10, R11);
                                Cc::O
                            }
                            Op::SmulOverflow => {
                                x64::imul_rr(&mut code, true, R10, R11);
                                Cc::O
                            }
                            _ => {
                                // `mul` takes rax and writes rdx:rax: both kept around it. The
                                // operands are in r10/r11 before the pushes move rsp.
                                x64::push_r64(&mut code, RAX);
                                x64::push_r64(&mut code, RDX);
                                x64::mov_rr(&mut code, true, RAX, R10);
                                x64::mul_r64(&mut code, R11);
                                x64::mov_rr(&mut code, true, R10, RAX);
                                if want_flag {
                                    x64::setcc_zext(&mut code, Cc::B, R10);
                                }
                                x64::pop_r64(&mut code, RDX);
                                x64::pop_r64(&mut code, RAX);
                                Cc::B
                            }
                        };
                        if want_flag && sop != Op::UmulOverflow {
                            x64::setcc_zext(&mut code, cc, R10);
                        }
                    }
                    if rd != R10 {
                        x64::mov_rr(&mut code, true, rd, R10);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Memcpy | Op::Memset | Op::Memcmp | Op::Memmove if x64_bulk_calls(&view, inst) => {
                    // The C routine: `memcpy`/`memmove(dst, src, len)`, `memset(dst, byte, len)`,
                    // `memcmp(a, b, len) -> int`. A call position (`x64_bulk_calls`).
                    let at = to_idx(at_u32(view.data, inst));
                    let mut gpr_moves: Vec<(X64Loc, X64Loc), Alloc<'a>> = Vec::new_in(alloc);
                    let mut remat: Vec<(XReg, u32), Alloc<'a>> = Vec::new_in(alloc);
                    for (k, reg) in [RDI, RSI, RDX].into_iter().enumerate() {
                        let v = at_u32(view.extra, at + k);
                        let src = at_loc(loc_of, to_idx(v));
                        if src == X64Loc::None {
                            remat.push((reg, v));
                        } else {
                            gpr_moves.push((X64Loc::Gpr(reg), src));
                        }
                    }
                    emit_parallel_x64_gpr(&mut code, &mut gpr_moves, spill_base);
                    for &(reg, v) in remat.iter() {
                        ctx.remat_gpr(&mut code, v, reg)?;
                    }
                    let name = match op {
                        Op::Memcpy => "memcpy",
                        Op::Memmove => "memmove",
                        Op::Memset => "memset",
                        _ => "memcmp",
                    };
                    let target = super::isel::resolve_c_routine(name, out);
                    let disp_at = u32_of(x64::call_rip_got(&mut code));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                    if op == Op::Memcmp {
                        let (rd, sp) = dst_gpr(inst)?;
                        x64::mov_rr(&mut code, false, rd, RAX);
                        if let Some(s) = sp {
                            x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                        }
                    }
                }
                Op::TlsAddr => {
                    // The thread-local getter (blaze-build `tls::index::getter`) called with the
                    // descriptor, the index and the root's address (`fs:[0]`, the thread pointer,
                    // plus the descriptor's root: its offset, negative below the thread pointer,
                    // sign-extended from bit 62 over the flag bit 63); it returns this thread's
                    // copy. A call position: nothing caller-saved is live across it.
                    let rec = view.reference(RefId(at_u32(view.data, inst)));
                    if RefKind::from_word(rec.kind) != Some(RefKind::Tls) {
                        return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 tls_addr of other than a thread-local" });
                    }
                    let (rd, sp) = dst_gpr(inst)?;
                    let desc_t = resolve_x64_outside(names, Outside::TlsDesc, Space::Static, false, out, inst)?;
                    let idx_t = resolve_x64_outside(names, Outside::Tls(rec.place), Space::Tls, false, out, inst)?;
                    let getter_t = resolve_x64_outside(names, Outside::TlsGetter, Space::Func, false, out, inst)?;
                    let disp_at = u32_of(x64::mov_rip_got(&mut code, RDI));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target: desc_t, addend: -4 });
                    x64::load_disp(&mut code, 8, RDX, RDI, blaze_code::tls::DESC_ROOT);
                    x64::shift_ri(&mut code, true, 4, RDX, 1);
                    x64::shift_ri(&mut code, true, 7, RDX, 1);
                    // mov rax, qword ptr fs:[0]
                    code.extend_from_slice(&[0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0]);
                    x64::alu_rr(&mut code, true, 0x01, RDX, RAX);
                    let disp_at = u32_of(x64::mov_rip_got(&mut code, RSI));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target: idx_t, addend: -4 });
                    let disp_at = u32_of(x64::call_rip_got(&mut code));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target: getter_t, addend: -4 });
                    if rd != RAX {
                        x64::mov_rr(&mut code, true, rd, RAX);
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                            // slots (isel.rs `place_data_row`, the one placement of data rows).
                            let mut rows: Vec<Option<u32>, Alloc<'a>> = Vec::new_in(alloc);
                            rows.resize(view.datas.len(), None);
                            let off = i64::from(super::isel::place_data_row(rec.place, &view, names, &mut rows, out, inst, alloc)?);
                            let disp_at = u32_of(x64::lea_rip_rel(&mut code, rd));
                            out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::Pc32, target: OWN_RELRO, addend: off - 4 });
                        }
                        _ => return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "unsupported x64 data_addr" }),
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::FuncAddr => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rec = view.reference(RefId(at_u32(view.data, inst)));
                    let target = resolve_x64_outside(names, Outside::Func(rec.place), Space::Func, true, out, inst)?;
                    let disp_at = u32_of(x64::mov_rip_got(&mut code, rd));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                                    x64::load_disp(buf, 8, scratch, RSP, spill_off(spill_base.wrapping_add(sp_adj), s));
                                    Ok(scratch)
                                }
                                X64Loc::None => {
                                    x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).ok_or(TierError::Refused { tier: TIER, inst: Some(v), what: "x86-64 operand with no location that is not a constant" })?);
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
                            x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                                x64::load_disp(buf, 8, scratch, RSP, spill_off(spill_base.wrapping_add(sp_adj), s));
                                Ok(scratch)
                            }
                            X64Loc::None => {
                                x64::mov_imm64(buf, scratch, at_opt(const_u64, to_idx(v)).ok_or(TierError::Refused { tier: TIER, inst: Some(v), what: "x86-64 operand with no location that is not a constant" })?);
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
                                x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                // No instruction reverses bits: the bytes reversed (`bswap`), then the nibbles, the
                // bit pairs and the bits of each byte swapped through masks, then the value
                // shifted down from the top of the 64-bit register.
                Op::Bitrev => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                    if rd != rs {
                        x64::mov_rr(&mut code, true, rd, rs);
                    }
                    x64::bswap(&mut code, true, rd);
                    // The mask's register: `r10` unless it is `rd`, else `rax` kept on the stack.
                    let m = if rd == R10 { x64::RAX } else { R10 };
                    if m == x64::RAX {
                        x64::push_r64(&mut code, x64::RAX);
                    }
                    for (shift, mask) in [(4u8, 0x0f0f_0f0f_0f0f_0f0fu64), (2, 0x3333_3333_3333_3333), (1, 0x5555_5555_5555_5555)] {
                        x64::mov_imm64(&mut code, m, mask);
                        x64::mov_rr(&mut code, true, R11, rd);
                        x64::shift_ri(&mut code, true, 5, R11, shift);
                        x64::alu_rr(&mut code, true, 0x21, R11, m);
                        x64::alu_rr(&mut code, true, 0x21, rd, m);
                        x64::shift_ri(&mut code, true, 4, rd, shift);
                        x64::alu_rr(&mut code, true, 0x09, rd, R11);
                    }
                    if m == x64::RAX {
                        x64::pop_r64(&mut code, x64::RAX);
                    }
                    if bits < 64 {
                        x64::shift_ri(&mut code, true, 5, rd, u8_of(64 - bits));
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap => {
                    let (rd, sp) = dst_gpr(inst)?;
                    let rs = load_gpr(&mut code, at_u32(view.data, inst), R10)?;
                    let w64 = bits != 32;
                    match op {
                        Op::Clz => {
                            x64::lzcnt(&mut code, w64, rd, rs);
                            if bits < 32 {
                                x64::alu_ri(&mut code, true, 5, rd, i32_of(64 - bits));
                            }
                        }
                        Op::Ctz => x64::tzcnt(&mut code, w64, rd, rs),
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
                        _ => {
                            return Err(TierError::Refused {
                                tier: TIER,
                                inst: Some(u32_of(inst)),
                                what: "unsupported x64 bitop",
                            });
                        }
                    }
                    if let Some(s) = sp {
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
    let has_ymm = ctx.has_ymm;
    let spill_base = ctx.spill_base;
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                    }
                }
                Op::Select => {
                    let at = to_idx(at_u32(view.data, inst));
                    let (t, f) = (at_u32(view.extra, at + 1), at_u32(view.extra, at + 2));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                        x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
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
                            x64::fma3_vfmadd231_mem(&mut code, double, false, vd, va, RSP, spill_off(spill_base, sb));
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
                        x64::store_fp_disp(&mut code, double, vd, RSP, spill_off(spill_base, s));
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
                                x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                            }
                        }
                        (None, Some(d)) => {
                            let (vd, sp) = dst_xmm(inst)?;
                            let rs = load_gpr(&mut code, src_v, R10)?;
                            x64::mov_gpr_to_xmm(&mut code, d, vd, rs);
                            if let Some(s) = sp {
                                x64::store_fp_disp(&mut code, d, vd, RSP, spill_off(spill_base, s));
                            }
                        }
                        _ => {
                            let (rd, sp) = dst_gpr(inst)?;
                            let rs = load_gpr(&mut code, src_v, R10)?;
                            if rd != rs {
                                x64::mov_rr(&mut code, true, rd, rs);
                            }
                            if let Some(s) = sp {
                                x64::store_disp(&mut code, 8, rd, RSP, spill_off(spill_base, s));
                            }
                        }
                    }
                }
                Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect | Op::Invoke | Op::InvokeIndirect => {
                    let at = to_idx(at_u32(view.data, inst));
                    let sig_id = SigId(at_u32(view.extra, at + 1));
                    let is_invoke = matches!(op, Op::Invoke | Op::InvokeIndirect);
                    // An invoke's normal and unwind blocks come before its arguments.
                    let args_at = if is_invoke { at + 5 } else { at + 3 };
                    let argc = to_idx(at_u32(view.extra, args_at - 1));
                    let is_direct = matches!(op, Op::Call | Op::TailCall | Op::Invoke);
                    let is_explicit_tail = matches!(op, Op::TailCall | Op::TailCallIndirect);
                    let is_tail = is_explicit_tail || at_bool(&tail_calls, inst);
                    let direct_target = if is_direct {
                        let rec = view.reference(RefId(at_u32(view.extra, at)));
                        Some(resolve_x64_outside(names, Outside::Func(rec.place), Space::Func, true, out, inst)?)
                    } else {
                        None
                    };
                    gpr_moves.clear();
                    xmm_moves.clear();
                    const_writes.clear();
                    // Arguments with no location (constants, folded slot addresses), written
                    // after the moves into their registers.
                    let mut remat: Vec<(XReg, u32), Alloc<'a>> = Vec::new_in(alloc);
                    if !is_direct {
                        let cv = at_u32(view.extra, at);
                        gpr_moves.push((X64Loc::Gpr(R11), at_loc(loc_of, to_idx(cv))));
                    }
                    // Past the registers, an argument goes to its 8-byte slot of the outgoing
                    // area at `[rsp + 8k]`, stored now, before the moves into the registers can
                    // overwrite what it is read from.
                    if is_tail && x64_stack_args(&view, inst) > 0 {
                        return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 tail call passing arguments on the stack" });
                    }
                    let (mut gk, mut fk, mut sk) = (0usize, 0usize, 0i32);
                    for k in 0..argc {
                        let av = at_u32(view.extra, args_at + k);
                        let avi = to_idx(av);
                        if let Some(double) = is_fp_ty(ty_at(view.tys, avi)) {
                            if let Some(&reg) = SYSV_ARG_FP.get(fk) {
                                xmm_moves.push((X64Loc::Xmm(reg), at_loc(loc_of, avi)));
                                fk += 1;
                            } else {
                                let rv = load_xmm(&mut code, av, double, XMM14)?;
                                x64::store_fp_disp(&mut code, double, rv, RSP, 8 * sk);
                                sk += 1;
                            }
                        } else if let Some(&reg) = SYSV_ARG_GPR.get(gk) {
                            gk += 1;
                            let src = at_loc(loc_of, avi);
                            if src == X64Loc::None {
                                remat.push((reg, av));
                            } else {
                                gpr_moves.push((X64Loc::Gpr(reg), src));
                            }
                        } else {
                            let rv = match at_loc(loc_of, avi) {
                                X64Loc::None => {
                                    ctx.remat_gpr(&mut code, av, R10)?;
                                    R10
                                }
                                _ => load_gpr(&mut code, av, R10)?,
                            };
                            x64::store_disp(&mut code, 8, rv, RSP, 8 * sk);
                            sk += 1;
                        }
                    }
                    emit_parallel_x64_gpr(&mut code, gpr_moves, spill_base);
                    emit_parallel_x64_xmm(&mut code, xmm_moves, spill_base, has_ymm);
                    for &(reg, v) in remat.iter() {
                        ctx.remat_gpr(&mut code, v, reg)?;
                    }
                    if view.sigs.get(sig_id.index()).is_some_and(|s| s.bits & blaze_lir::func::SigRec::VARIADIC != 0) {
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
                        out.unwind.push(blaze_code::unwind::Row { start: call_start, len: call_len, landing: 0, action: blaze_code::unwind::Action::Continue });
                    }
                    if let (X64Loc::PairSpill(s), Some(members)) = (loc, x64_pair_call(&view, inst)) {
                        let (mut gk, mut fk) = (0usize, 0usize);
                        for (k, m) in members.into_iter().enumerate() {
                            let at = spill_off(spill_base, s + u32_of(k));
                            if let Some(double) = is_fp_ty(m) {
                                // xmm0, then xmm1.
                                x64::store_fp_disp(&mut code, double, [0, 1][fk], RSP, at);
                                fk += 1;
                            } else {
                                x64::store_disp(&mut code, 8, [RAX, RDX][gk], RSP, at);
                                gk += 1;
                            }
                        }
                    } else if loc != X64Loc::None && ty != Ty::NONE {
                        if let Some(double) = fp_ty {
                            match loc {
                                X64Loc::Xmm(d) if d != 0 => x64::movfp_rr(&mut code, double, d, 0),
                                X64Loc::XmmSpill(s) => x64::store_fp_disp(&mut code, double, 0, RSP, spill_off(spill_base, s)),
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
                                    x64::store_disp(&mut code, 8, RAX, RSP, spill_off(spill_base, s));
                                }
                                _ => {}
                            }
                        }
                    }
                    let _ = sig_id;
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
                    let target = super::isel::resolve_c_routine("_Unwind_Resume", out);
                    let call_start = u32_of(code.len());
                    let disp_at = u32_of(x64::call_rip_got(&mut code));
                    out.relocs.push(Reloc { at: disp_at, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
                    out.unwind.push(blaze_code::unwind::Row {
                        start: call_start,
                        len: u32_of(code.len()) - call_start,
                        landing: 0,
                        action: blaze_code::unwind::Action::Continue,
                    });
                    code.extend_from_slice(&[0x0f, 0x0b]); // ud2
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
                Op::Switch => {
                    // A compare and a jump a case, in order, then the default. The scrutinee is
                    // read again for each case: a case's edge moves run only on its own path.
                    let at = to_idx(at_u32(view.data, inst));
                    let sv = at_u32(view.extra, at);
                    let sty = ty_at(view.tys, to_idx(sv));
                    let sbits = sty.bits(64);
                    let words = to_idx(sty.const_words());
                    if words == 0 || words > 2 {
                        return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 switch on other than an integer of at most 64 bits" });
                    }
                    let def_b = at_u32(view.extra, at + 1);
                    let def_argc = to_idx(at_u32(view.extra, at + 2));
                    let def_args = at + 3;
                    let cases = to_idx(at_u32(view.extra, def_args + def_argc));
                    let mut k = def_args + def_argc + 1;
                    for _ in 0..cases {
                        let lo = u64::from(at_u32(view.extra, k));
                        let hi = if words == 2 { u64::from(at_u32(view.extra, k + 1)) } else { 0 };
                        let value = lo | (hi << 32);
                        k += words;
                        let tb = at_u32(view.extra, k);
                        let argc = to_idx(at_u32(view.extra, k + 1));
                        let args = k + 2;
                        k = args + argc;
                        let rs = load_gpr(&mut code, sv, R10)?;
                        if sbits > 32 {
                            match i32::try_from(value.cast_signed()) {
                                Ok(imm) => x64::alu_ri(&mut code, true, 7, rs, imm),
                                Err(_) => {
                                    x64::mov_imm64(&mut code, R11, value);
                                    x64::alu_rr(&mut code, true, 0x39, rs, R11);
                                }
                            }
                        } else {
                            let r = if sbits < 32 {
                                X64EmitCtx::extend_x64(&mut code, R10, rs, sbits, false);
                                R10
                            } else {
                                rs
                            };
                            x64::alu_ri(&mut code, false, 7, r, (value as u32).cast_signed());
                        }
                        if argc == 0 {
                            let disp_at = x64::jcc_rel32(&mut code, Cc::E);
                            patches.push(Rel32Patch { disp_at, target_block: tb });
                        } else {
                            let skip = x64::jcc_rel32(&mut code, Cc::Ne);
                            emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, tb, args, argc)?;
                            let disp_at = x64::jmp_rel32(&mut code);
                            patches.push(Rel32Patch { disp_at, target_block: tb });
                            let here = code.len();
                            patch_rel32(&mut code, skip, here);
                        }
                    }
                    emit_edge_x64(&mut code, gpr_moves, xmm_moves, const_writes, def_b, def_args, def_argc)?;
                    if next_block != Some(to_idx(def_b)) {
                        let disp_at = x64::jmp_rel32(&mut code);
                        patches.push(Rel32Patch { disp_at, target_block: def_b });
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
                Op::Return => {
                    let at = to_idx(at_u32(view.data, inst));
                    let retc = to_idx(at_u32(view.extra, at));
                    if retc == 2 {
                        gpr_moves.clear();
                        let mut remat: Vec<(XReg, u32), Alloc<'a>> = Vec::new_in(alloc);
                        for ridx in 0..2usize {
                            let rv = at_u32(view.extra, at + 1 + ridx);
                            let rvi = to_idx(rv);
                            let reg = if ridx == 0 { RAX } else { RDX };
                            let src = at_loc(loc_of, rvi);
                            if src == X64Loc::None {
                                remat.push((reg, rv));
                            } else {
                                gpr_moves.push((X64Loc::Gpr(reg), src));
                            }
                        }
                        emit_parallel_x64_gpr(&mut code, gpr_moves, spill_base);
                        for &(reg, v) in remat.iter() {
                            ctx.remat_gpr(&mut code, v, reg)?;
                        }
                    } else if retc == 1 {
                        let rv = at_u32(view.extra, at + 1);
                        let rvi = to_idx(rv);
                        if let (X64Loc::PairSpill(s), Some(members)) = (at_loc(loc_of, rvi), x64_pair_call(&view, rvi)) {
                            // A call's two results returned as they came: rax/rdx, xmm0/xmm1.
                            let (mut gk, mut fk) = (0usize, 0usize);
                            for (k, m) in members.into_iter().enumerate() {
                                let from = spill_off(spill_base, s + u32_of(k));
                                if let Some(double) = is_fp_ty(m) {
                                    x64::load_fp_disp(&mut code, double, [0, 1][fk], RSP, from);
                                    fk += 1;
                                } else {
                                    x64::load_disp(&mut code, 8, [RAX, RDX][gk], RSP, from);
                                    gk += 1;
                                }
                            }
                        } else if at_loc(loc_of, rvi) == X64Loc::None && x64_pair_call(&view, rvi).is_some() {
                            return Err(TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what: "x86-64 return of a call's pair with no location" });
                        } else if let Some(double) = is_fp_ty(ty_at(view.tys, rvi)) {
                            match at_loc(loc_of, rvi) {
                                X64Loc::Xmm(s) if s != 0 => x64::movfp_rr(&mut code, double, 0, s),
                                X64Loc::XmmSpill(s) => x64::load_fp_disp(&mut code, double, 0, RSP, spill_off(spill_base, s)),
                                _ => {}
                            }
                        } else {
                            match at_loc(loc_of, rvi) {
                                X64Loc::Gpr(s) if s != RAX => x64::mov_rr(&mut code, true, RAX, s),
                                X64Loc::GprSpill(s) => x64::load_disp(&mut code, 8, RAX, RSP, spill_off(spill_base, s)),
                                X64Loc::None => ctx.remat_gpr(&mut code, rv, RAX)?,
                                _ => {}
                            }
                        }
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
                    } else if name == b"llvm.x86.sse2.pause" {
                        code.extend_from_slice(&[0xF3, 0x90]);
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
    use blaze_lir::{
        Flags, Op, Scalar, Ty,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv},
    };
    use blaze_own::Alloc;
    use blaze_tier::{Machine, Named, Names, Outside, RoutinePlaces};

    use super::{CallMode, emit_opt_x64};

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

        // Non-inline size (`64 > 32`): a call of the C `memmove`, through its relocation.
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
        let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::DirectBl, 0, alloc).expect("x64 memmove > 32B calls memmove");
        assert!(!emitted.relocs.is_empty(), "x64 memmove > 32B calls the C routine through a relocation");
    }
}
